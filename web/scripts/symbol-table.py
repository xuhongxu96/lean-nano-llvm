#!/usr/bin/env python3
"""Generate a static symbol table for Lean's IR interpreter in the WASM build.

The interpreter resolves compiled code with dlsym, which forces Emscripten's dynamic-linking
mode (MAIN_MODULE). That mode makes every pthread re-link the whole module on startup.
Instead, read each WASM object's symbol table and emit C that maps names to function
addresses, declared with their exact WASM signatures so wasm-ld does not insert traps.
"""

import argparse
from pathlib import Path
import sys

VALTYPES = {0x7F: "int32_t", 0x7E: "int64_t", 0x7D: "float", 0x7C: "double"}
WEAK, LOCAL, HIDDEN, UNDEFINED = 0x1, 0x2, 0x4, 0x10


class Reader:
    def __init__(self, data, offset=0):
        self.data = data
        self.offset = offset

    def byte(self):
        value = self.data[self.offset]
        self.offset += 1
        return value

    def uleb(self):
        result = shift = 0
        while True:
            value = self.byte()
            result |= (value & 0x7F) << shift
            shift += 7
            if not value & 0x80:
                return result

    def name(self):
        size = self.uleb()
        value = self.data[self.offset:self.offset + size].decode("utf-8")
        self.offset += size
        return value

    def skip_limits(self):
        flags = self.uleb()
        self.uleb()
        if flags & 1:
            self.uleb()


def object_functions(data, imports=None):
    """Yield (name, signature, weak) for each default-visibility symbol an object defines.

    Data symbols have no signature.

    Functions the object imports (calls without defining) are added to `imports`.
    """
    if data[:4] != b"\0asm":
        return
    reader = Reader(data, 8)
    types, function_types, imported = [], [], 0
    symbols = None
    while reader.offset < len(data):
        section = reader.byte()
        size = reader.uleb()
        end = reader.offset + size
        if section == 1:
            for _ in range(reader.uleb()):
                if reader.byte() != 0x60:
                    raise ValueError("unsupported type form")
                params = [reader.byte() for _ in range(reader.uleb())]
                results = [reader.byte() for _ in range(reader.uleb())]
                types.append((params, results))
        elif section == 2:
            for _ in range(reader.uleb()):
                module = reader.name()
                field = reader.name()
                kind = reader.byte()
                if kind == 0:
                    type_index = reader.uleb()
                    imported += 1
                    if imports is not None and module == "env":
                        imports.setdefault(field, types[type_index])
                elif kind == 1:
                    reader.byte()
                    reader.skip_limits()
                elif kind == 2:
                    reader.skip_limits()
                elif kind == 3:
                    reader.byte()
                    reader.byte()
                elif kind == 4:
                    reader.byte()
                    reader.uleb()
                else:
                    raise ValueError(f"unsupported import kind {kind}")
        elif section == 3:
            function_types = [reader.uleb() for _ in range(reader.uleb())]
        elif section == 0 and reader.name() == "linking":
            reader.uleb()
            while reader.offset < end:
                kind = reader.byte()
                length = reader.uleb()
                if kind == 8:
                    symbols = Reader(data[reader.offset:reader.offset + length])
                reader.offset += length
        reader.offset = end
    if symbols is None:
        return
    for _ in range(symbols.uleb()):
        kind = symbols.byte()
        flags = symbols.uleb()
        if kind in (0, 2, 4, 5):
            index = symbols.uleb()
            name = symbols.name() if not flags & UNDEFINED or flags & 0x40 else None
            if kind == 0 and name and not flags & (LOCAL | HIDDEN | UNDEFINED) and index >= imported:
                yield name, types[function_types[index - imported]], bool(flags & WEAK)
        elif kind == 1:
            name = symbols.name()
            if not flags & UNDEFINED:
                symbols.uleb()
                symbols.uleb()
                symbols.uleb()
                if not flags & (LOCAL | HIDDEN):
                    # Compiled constants are globals that the interpreter reads directly.
                    yield name, None, bool(flags & WEAK)
        elif kind == 3:
            symbols.uleb()
        else:
            raise ValueError(f"unsupported symbol kind {kind}")


def archive_members(path):
    data = path.read_bytes()
    if data[:8] != b"!<arch>\n":
        raise ValueError(f"{path} is not an ar archive")
    offset = 8
    while offset + 60 <= len(data):
        header = data[offset:offset + 60]
        size = int(header[48:58].decode().strip())
        offset += 60
        name = header[:16].decode().strip()
        if name not in ("/", "//", "/SYM64/", "__.SYMDEF"):
            yield data[offset:offset + size]
        offset += size + (size & 1)


def signature(types):
    if types is None:
        return "data"
    params, results = types
    if len(results) > 1 or any(value not in VALTYPES for value in params + results):
        return None
    result = VALTYPES[results[0]] if results else "void"
    return result, ", ".join(VALTYPES[value] for value in params) or "void"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--all", type=Path, nargs="*", default=[], help="archives whose functions are all listed")
    parser.add_argument("--prefixed", type=Path, nargs="*", default=[],
                        help="archives whose lean_* functions are listed")
    args = parser.parse_args()
    functions = {}
    # Compiled Lean code also calls C functions it does not define, such as libm for `Float`.
    # The interpreter needs the same `@[extern]` targets.
    imports = {}

    def everything(name):
        return True

    for archives, accept in ((args.all, everything), (args.prefixed, lambda name: name.startswith("lean_"))):
        for archive in archives:
            for member in archive_members(archive):
                for name, types, weak in object_functions(member, imports if accept is everything else None):
                    if not accept(name) or not name.isidentifier():
                        continue
                    sig = signature(types)
                    if sig is None:
                        continue
                    previous = functions.get(name)
                    if previous and previous[0] != sig and not weak:
                        sys.exit(f"Conflicting signatures for {name}")
                    functions.setdefault(name, (sig, weak))
    for name, types in imports.items():
        sig = signature(types)
        if name not in functions and sig and name.isidentifier() and not name.startswith(("_", "emscripten")):
            functions[name] = (sig, False)
    # The runtime has a weak default of the lookup function this file defines.
    functions.pop("lean_wasm_lookup_symbol", None)
    names = sorted(functions, key=lambda name: name.encode("utf-8"))
    with args.output.open("w") as out:
        out.write("#include <stdint.h>\n\n")
        for name in names:
            sig, _ = functions[name]
            if sig == "data":
                out.write(f"extern char {name};\n")
            else:
                out.write(f"extern {sig[0]} {name}({sig[1]});\n")
        out.write("\nstatic const char *const names[] = {\n")
        out.writelines(f'  "{name}",\n' for name in names)
        out.write("};\n\nstatic void *const addresses[] = {\n")
        out.writelines(f"  (void *)&{name},\n" for name in names)
        out.write(f"""}};

static int compare(const char *a, const char *b) {{
  while (*a && *a == *b) {{
    ++a;
    ++b;
  }}
  return (unsigned char)*a - (unsigned char)*b;
}}

void *lean_wasm_lookup_symbol(const char *name) {{
  unsigned low = 0, high = {len(names)};
  while (low < high) {{
    unsigned middle = low + (high - low) / 2;
    int order = compare(names[middle], name);
    if (order == 0) return addresses[middle];
    if (order < 0) low = middle + 1;
    else high = middle;
  }}
  return 0;
}}
""")
    print(f"Wrote {len(names)} symbols to {args.output}")


if __name__ == "__main__":
    main()
