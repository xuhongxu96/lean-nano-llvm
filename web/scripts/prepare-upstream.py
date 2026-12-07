#!/usr/bin/env python3
"""Patch the upstream Lean sources for the browser build (see build-wasm.sh)."""

from pathlib import Path
import re
import shutil
import sys


root = Path(sys.argv[1]) / "src"
cmake = root / "CMakeLists.txt"
text = cmake.read_text()
# The browser runtime is linked by build-server.sh. Per-module optimization keeps the
# upstream command-line link, which the build still runs, quick.
text = re.sub(r'(set\(EMSCRIPTEN_SETTINGS "[^"\n]*) -flto"\)', r'\1")', text)
text = re.sub(r'(string\(APPEND LEAN_EXTRA_LINKER_FLAGS " \$\{EMSCRIPTEN_SETTINGS\})"\)', r'\1 -O1")', text)
# Silence the warnings of that link only; the browser runtime does not use its output.
# - It keeps every archive member, so it also reaches libuv internals that Lean's WASM build
#   leaves out. Lean never calls them (WARN_ON_UNDEFINED_SYMBOLS).
# - It is a dynamically linked (MAIN_MODULE, LINKABLE) threaded program, which Emscripten flags
#   as experimental and deprecated.
quiet = ("-s ERROR_ON_UNDEFINED_SYMBOLS=0 -s WARN_ON_UNDEFINED_SYMBOLS=0 -Wno-experimental "
         "-Wno-deprecated -Wno-pthreads-mem-growth -Wno-js-compiler\")")
for old in ("-s ERROR_ON_UNDEFINED_SYMBOLS=0 -Wno-undefined\")", "-s ERROR_ON_UNDEFINED_SYMBOLS=0\")"):
    if old in text and quiet not in text:
        text = text.replace(old, quiet)

# Upstream passes its Emscripten settings to compiles too, but ALLOW_MEMORY_GROWTH is a link
# setting: every compile warned "linker setting ignored during compilation". Compile Lean's C++
# and libuv with the compile flags only; links keep all settings.
settings = 'set(EMSCRIPTEN_SETTINGS "-s ALLOW_MEMORY_GROWTH=1 -fwasm-exceptions -pthread")'
compile_flags = 'set(EMSCRIPTEN_COMPILE_FLAGS "-fwasm-exceptions -pthread")'
if settings in text and compile_flags not in text:
    text = text.replace(settings, settings + "\n    " + compile_flags)
    text = text.replace('" -D LEAN_EMSCRIPTEN ${EMSCRIPTEN_SETTINGS}"', '" -D LEAN_EMSCRIPTEN ${EMSCRIPTEN_COMPILE_FLAGS}"')
    text = text.replace('set(LIBUV_EMSCRIPTEN_FLAGS "${EMSCRIPTEN_SETTINGS}")', 'set(LIBUV_EMSCRIPTEN_FLAGS "${EMSCRIPTEN_COMPILE_FLAGS}")')

# Lean 4.28's Lake build expects the Leanc source even on targets that skip its executable.
leanc = '  configure_file("${LEAN_SOURCE_DIR}/Leanc.lean" "${CMAKE_BINARY_DIR}/leanc/Leanc.lean" @ONLY)'
native_condition = ' AND NOT ${CMAKE_SYSTEM_NAME} MATCHES "Emscripten")'
old = native_condition + "\n" + leanc
if old in text:
    text = text.replace(old, ")\n" + leanc + "\nendif()\n" +
                        'if(${STAGE} GREATER 0 AND EXISTS ${LEAN_SOURCE_DIR}/Leanc.lean' + native_condition)
if cmake.read_text() != text:
    cmake.write_text(text)

# Compile fixes for the 4.28 Emscripten build.
shell = root / "util/shell.cpp"
text = shell.read_text()
old = "rc = unbox(io_result_get_error(r));"
if old in text:
    shell.write_text(text.replace(old, "rc = lean_unbox_uint32(io_result_get_error(r));"))

io_header = root / "util/io.h"
text = io_header.read_text()
old = "T r = unbox(io_result_get_value(o));"
if old in text:
    io_header.write_text(text.replace(old, "T r = lean_unbox_uint32(io_result_get_value(o));"))

# Correct the 4.28 Emscripten libuv stubs to match the native declarations.
stubs = {
    "event_loop.cpp": (
        'lean_obj_res lean_uv_event_loop_alive() {\n    return io_result_mk_error("lean_uv_event_loop_alive is not supported");',
        'uint8_t lean_uv_event_loop_alive() {\n    return 0;',
    ),
    "dns.cpp": (
        'lean_uv_dns_get_info(b_obj_arg name, b_obj_arg service, uint8_t family, int8_t protocol)',
        'lean_uv_dns_get_info(b_obj_arg name, b_obj_arg service, uint8_t family)',
    ),
    "system.cpp": (
        'lean_uv_os_get_group() {',
        'lean_uv_os_get_group(uint64_t) {',
    ),
}
for filename, (old, new) in stubs.items():
    path = root / "runtime/uv" / filename
    text = path.read_text()
    if old in text:
        path.write_text(text.replace(old, new))

# Align the 4.28 runtime entry points with the C declarations emitted by stage0.
# Native calling conventions ignore the extra world arguments, but WASM checks arity.
entry_points = {
    "runtime/interrupt.cpp": [
        ("lean_internal_get_default_max_heartbeat()", "lean_internal_get_default_max_heartbeat(lean_object *)"),
    ],
    "runtime/memory.cpp": [
        ("lean_internal_get_default_max_memory()", "lean_internal_get_default_max_memory(lean_object *)"),
    ],
    "runtime/io.cpp": [
        ("lean_io_create_tempfile(lean_object * /* w */)", "lean_io_create_tempfile()"),
        ("lean_io_create_tempdir(lean_object * /* w */)", "lean_io_create_tempdir()"),
    ],
    "runtime/compact.cpp": [
        ("lean_compacted_region_free(usize region, object *)", "lean_compacted_region_free(usize region)"),
    ],
    "library/ir_interpreter.cpp": [
        ("object * decl, object * init_decl, object *)", "object * decl, object * init_decl)"),
    ],
    "library/module.cpp": [
        ("lean_save_module_data_parts(b_obj_arg mod, b_obj_arg oparts, object *)",
         "lean_save_module_data_parts(b_obj_arg mod, b_obj_arg oparts)"),
        ("lean_read_module_data_parts(b_obj_arg ofnames, object *)",
         "lean_read_module_data_parts(b_obj_arg ofnames)"),
    ],
}
version = (root / "CMakeLists.txt").read_text()
if re.search(r'set\(LEAN_VERSION_MINOR 28\)', version):
    for filename, replacements in entry_points.items():
        path = root / filename
        text = path.read_text()
        updated = text
        for old, new in replacements:
            updated = updated.replace(old, new)
        if updated != text:
            path.write_text(updated)

# The bootstrap Lake is native, but the libraries it archives for stage1 are WASM.
makefile = root / "stdlib.make.in"
text = makefile.read_text()
old = '\t${PREV_STAGE}/bin/lake build -f ${CMAKE_BINARY_DIR}/lakefile.toml'
if old in text:
    makefile.write_text(text.replace(old, '\tLEAN_AR="${CMAKE_AR}"' + " " + old.removeprefix("\t")))


def patch(filename, marker, edits):
    """Apply `(old, new)` edits once; `marker` shows the file was already patched."""
    path = root / filename
    text = path.read_text()
    if marker in text:
        return
    for old, new in edits:
        if text.count(old) != 1:
            sys.exit(f"The upstream {filename} changed; review its patch in prepare-upstream.py.")
        text = text.replace(old, new)
    path.write_text(text)


# The browser worker places library files in WASM memory and registers them with the module
# reader, which relocates them on background threads (see upstream/web_module.inc).
# Copy only a changed file: a new modification time would rebuild module.cpp and relink stage1.
web_module = Path(__file__).parent / "upstream/web_module.inc"
if not (root / "library/web_module.inc").is_file() or \
        (root / "library/web_module.inc").read_bytes() != web_module.read_bytes():
    shutil.copyfile(web_module, root / "library/web_module.inc")
patch("library/module.cpp", "web_module.inc", [
    ("#include <unordered_map>\n",
     "#include <unordered_map>\n#include <unordered_set>\n#include <condition_variable>\n#include <deque>\n"
     "#include <mutex>\n#include <thread>\n"),
    ('extern "C" LEAN_EXPORT object * lean_read_module_data_parts(b_obj_arg ofnames) {\n'
     '    array_ref<string_ref> fnames(ofnames, true);\n',
     '#ifdef LEAN_EMSCRIPTEN\n#include "library/web_module.inc"\n#endif\n\n'
     'extern "C" LEAN_EXPORT object * lean_read_module_data_parts(b_obj_arg ofnames) {\n'
     '    array_ref<string_ref> fnames(ofnames, true);\n'
     '#ifdef LEAN_EMSCRIPTEN\n'
     '    if (optional<object *> result = read_web_module_data_parts(fnames))\n'
     '        return *result;\n'
     '#endif\n'),
])

# Import looks up every library directory and file; answer those from the registry rather than
# with filesystem calls, which Emscripten proxies to the browser thread.
patch("runtime/io.cpp", "lean_web_stat", [
    ('extern "C" LEAN_EXPORT obj_res lean_io_metadata(b_obj_arg filename) {',
     '#ifdef LEAN_EMSCRIPTEN\nextern "C" int lean_web_stat(char const * path, struct stat * st);\n#endif\n\n'
     'extern "C" LEAN_EXPORT obj_res lean_io_metadata(b_obj_arg filename) {'),
    ("""    struct stat st;
    if (stat(fname, &st) != 0) {
        return io_result_mk_error(decode_io_error(errno, filename));
    }
    return metadata_core(st);
}""", """    struct stat st;
#ifdef LEAN_EMSCRIPTEN
    switch (lean_web_stat(fname, &st)) {
    case 1: return metadata_core(st);
    case 0: return io_result_mk_error(decode_io_error(ENOENT, filename));
    default: break;
    }
#endif
    if (stat(fname, &st) != 0) {
        return io_result_mk_error(decode_io_error(errno, filename));
    }
    return metadata_core(st);
}"""),
])

# The interpreter calls compiled code through symbol lookups. The browser runtime is one static
# module, so build-server.sh generates the lookup table (symbol-table.py) instead of dlsym.
# The weak default serves the upstream command-line link, which has no table.
lookup_default = ('#ifdef LEAN_EMSCRIPTEN\n'
                  'extern "C" __attribute__((weak)) void * lean_wasm_lookup_symbol(char const *) { return nullptr; }\n'
                  '#endif\n')
# Source trees patched before the weak default existed.
patch("library/ir_interpreter.cpp", "__attribute__((weak)) void * lean_wasm_lookup_symbol", [
    ('#ifdef LEAN_EMSCRIPTEN\nextern "C" void * lean_wasm_lookup_symbol(char const * sym);\n#endif\n', lookup_default),
] if "lean_wasm_lookup_symbol" in (root / "library/ir_interpreter.cpp").read_text() else [
    ("void * lookup_symbol_in_cur_exe(char const * sym) {\n#ifdef LEAN_WINDOWS\n",
     lookup_default + "\n"
     "void * lookup_symbol_in_cur_exe(char const * sym) {\n#if defined(LEAN_EMSCRIPTEN)\n"
     "    return lean_wasm_lookup_symbol(sym);\n#elif defined(LEAN_WINDOWS)\n"),
])

# A browser fixes the stack of each thread, and it is small. Closure applications that are
# nested deep continue on a new thread (see upstream/web_stack.inc), which needs what three
# other files keep for each thread.
web_stack = Path(__file__).parent / "upstream/web_stack.inc"
if not (root / "runtime/web_stack.inc").is_file() or \
        (root / "runtime/web_stack.inc").read_bytes() != web_stack.read_bytes():
    shutil.copyfile(web_stack, root / "runtime/web_stack.inc")
apply = root / "runtime/apply.cpp"
text = apply.read_text()
if "web_stack.inc" not in text:
    head = '#define fx(i) lean_closure_arg_cptr(f)[i]\n'
    entry = re.compile(r'^extern "C" LEAN_EXPORT obj\* lean_apply_(\d+)\(obj\* f((?:, obj\* a\d+)+)\) \{\n', re.M)
    if text.count(head) != 1 or len(entry.findall(text)) != 16:
        sys.exit("The upstream runtime/apply.cpp changed; review its patch in prepare-upstream.py.")
    include = '#include "runtime/apply.h"\n'
    if text.count(include) != 1:
        sys.exit("The upstream runtime/apply.cpp changed; review its patch in prepare-upstream.py.")
    text = text.replace(include, include + '#include <atomic>\n#include <condition_variable>\n#include <exception>\n#include <memory>\n'
                        '#include <mutex>\n#include "runtime/alloc.h"\n'
                        '#include <climits>\n#include <vector>\n'
                        '#include "runtime/interrupt.h"\n#include "runtime/thread.h"\n')
    text = text.replace(head, head + '#ifdef LEAN_EMSCRIPTEN\n#include "runtime/web_stack.inc"\n#else\n'
                        '#define LEAN_WEB_DEEP_APPLY(n, ...)\n#endif\n')
    apply.write_text(entry.sub(
        lambda m: m.group(0) + f"LEAN_WEB_DEEP_APPLY({m.group(1)}{m.group(2).replace('obj* ', '')})\n", text))
patch("runtime/interrupt.cpp", "web_get_heartbeat", [
    ("LEAN_EXPORT scope_cancel_tk::scope_cancel_tk(lean_object * o):flet<lean_object *>(g_cancel_tk, o) {}\n",
     "LEAN_EXPORT scope_cancel_tk::scope_cancel_tk(lean_object * o):flet<lean_object *>(g_cancel_tk, o) {}\n\n"
     "size_t web_get_heartbeat() { return g_heartbeat; }\n"
     "lean_object * web_get_cancel_tk() { return g_cancel_tk; }\n"),
])
patch("runtime/object.cpp", "web_get_current_task", [
    ("LEAN_THREAD_PTR(lean_task_object, g_current_task_object);\n",
     "LEAN_THREAD_PTR(lean_task_object, g_current_task_object);\n\n"
     "void * web_get_current_task() { return g_current_task_object; }\n"
     "void web_set_current_task(void * task) { g_current_task_object = static_cast<lean_task_object *>(task); }\n"),
])
# A helper thread has a small stack in linear memory, not the stack size of Lean's other threads.
patch("runtime/thread.cpp", "web_set_next_thread_stack_size", [
    ("size_t lthread::m_thread_stack_size = LEAN_DEFAULT_THREAD_STACK_SIZE;\n",
     "size_t lthread::m_thread_stack_size = LEAN_DEFAULT_THREAD_STACK_SIZE;\n\n"
     "LEAN_THREAD_VALUE(size_t, g_web_next_thread_stack_size, 0);\n"
     "void web_set_next_thread_stack_size(size_t size) { g_web_next_thread_stack_size = size; }\n"),
    ("        if (pthread_attr_setstacksize(&m_attr, m_thread_stack_size)) {\n",
     "        if (pthread_attr_setstacksize(&m_attr, g_web_next_thread_stack_size ? g_web_next_thread_stack_size\n"
     "                                               : m_thread_stack_size)) {\n"),
])
# A helper thread uses the interpreter of the thread it works for.
patch("library/ir_interpreter.cpp", "web_register_thread_value", [
    ("LEAN_THREAD_PTR(interpreter, g_interpreter);\n",
     "LEAN_THREAD_PTR(interpreter, g_interpreter);\n"
     "#ifdef LEAN_EMSCRIPTEN\n"
     "static void * web_get_interpreter() { return g_interpreter; }\n"
     "static void web_set_interpreter(void * value) { g_interpreter = static_cast<interpreter *>(value); }\n"
     "#endif\n"),
    ('    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});\n',
     "#ifdef LEAN_EMSCRIPTEN\n"
     "    web_register_thread_value(ir::web_get_interpreter, ir::web_set_interpreter);\n"
     "#endif\n"
     '    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});\n'),
    ("namespace lean {\nnamespace ir {\n",
     "namespace lean {\n"
     "#ifdef LEAN_EMSCRIPTEN\n"
     "void web_register_thread_value(void * (*get)(), void (*set)(void *));\n"
     "#endif\n"
     "namespace ir {\n"),
])
