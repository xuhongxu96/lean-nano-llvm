#!/usr/bin/env bash
# Link the browser runtime: Lean's libraries plus the persistent server in web/host.
# Usage: build-server.sh STAGE1 RUNTIME CADICAL OUTPUT
#   STAGE1   the upstream build's stage1 directory (headers, libuv and the core library)
#   RUNTIME  archives from compile-runtime.py
#   CADICAL  CaDiCaL's source, the SAT solver `bv_decide` runs (see web-host.c)
#   OUTPUT   receives lean.js and lean.wasm
# Runs in the Emscripten builder with stage0 `lean` on PATH.
set -euo pipefail

stage=$1
runtime=$2
cadical=$3
out=$4
host="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../host" && pwd)"
scripts="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
work="$out/host"
mkdir -p "$work"
note() { printf '    %s %s\n' "$(date +%T)" "$*"; }

note "Compile the Lean server"

LEAN_PATH="$stage/lib/lean" lean --root="$host" -c "$work/LeanWebServer.c" "$host/LeanWebServer.lean"
# -mtail-call: see compile-runtime.py.
cflags=(-O2 -mtail-call -DNDEBUG -pthread -fwasm-exceptions -I"$stage/include")
emcc -c "${cflags[@]}" "$work/LeanWebServer.c" -o "$work/LeanWebServer.o"
emcc -c "${cflags[@]}" "$host/web-host.c" -o "$work/web-host.o"

note "Compile CaDiCaL"
# CaDiCaL, compiled as Lean's own build does (src/cadical.mk upstream), into a library whose
# program entry point is lean_web_cadical_main (cadical-entry.cpp). mobical is a separate tool.
solver="$work/cadical"
mkdir -p "$solver"
solver_flags=(-std=c++11 -O3 -DNDEBUG -DNBUILD -DNCLOSEFROM -mtail-call -pthread -fwasm-exceptions)
solver_objects=()
compiles=()
for source in "$cadical"/src/*.cpp; do
  name="$(basename "$source" .cpp)"
  [[ "$name" == mobical ]] && continue
  extra=()
  [[ "$name" == cadical ]] && extra=(-Dmain=cadical_app_main)
  object="$solver/$name.o"
  if [[ ! "$object" -nt "$source" ]]; then
    em++ -c "${solver_flags[@]}" "${extra[@]}" "$source" -o "$object" &
    compiles+=($!)
  fi
  solver_objects+=("$object")
done
for compile in "${compiles[@]}"; do wait "$compile"; done
em++ -c "${solver_flags[@]}" "$host/cadical-entry.cpp" -o "$solver/entry.o"
rm -f "$work/libcadical.a"
emar rcs "$work/libcadical.a" "$solver/entry.o" "${solver_objects[@]}"
note "Write the symbol table"
# The interpreter finds compiled Lean code through this table (see prepare-upstream.py).
python3 "$scripts/symbol-table.py" "$work/symbols.c" \
  --all "$runtime/libInit.a" "$runtime/libStd.a" "$runtime/libLean.a" \
  --prefixed "$runtime/libleanrt.a" "$runtime/libleancpp.a"
# The table declares C library functions it references, such as malloc, by their WASM signatures.
emcc -c -O1 -mtail-call -pthread -Wno-incompatible-library-redeclaration "$work/symbols.c" -o "$work/symbols.o"

note "Link lean.js and lean.wasm"
# PROXY_TO_PTHREAD: Lean's threads start more threads, which Emscripten creates through the
# runtime's main thread, so `main` runs on a pthread and leaves that thread's event loop free.
# The worker starts several relocation threads (lean-worker.ts) besides Lean's own two.
# -Wno-pthreads-mem-growth: with threads, growing memory makes JS views of it slower to use.
# Only the worker's file loading touches memory from JS, and Lean needs memory to grow.
exports=_main,_malloc,_free,_lean_web_mailbox,_lean_web_post,_lean_web_register_file,_lean_web_files_complete
emcc "$work/web-host.o" "$work/LeanWebServer.o" "$work/symbols.o" "$work/libcadical.a" \
  "$runtime/libleancpp.a" "$runtime/libInit.a" "$runtime/libStd.a" "$runtime/libLean.a" "$runtime/libleanrt.a" \
  "$stage/libuv/src/libuv/libuv.a" -lstdc++ -lm -lnodefs.js \
  -O1 -mtail-call -fwasm-exceptions -pthread -sMALLOC=mimalloc -Wno-pthreads-mem-growth \
  -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=536870912 -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=67108864 \
  -sPROXY_TO_PTHREAD=1 -sPTHREAD_POOL_SIZE=10 \
  -sEXPORTED_FUNCTIONS="$exports" -sEXPORTED_RUNTIME_METHODS=FS,callMain,wasmMemory \
  -o "$out/lean.js"
note "Linked"
