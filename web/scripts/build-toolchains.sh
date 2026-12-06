#!/usr/bin/env bash
set -eo pipefail

# Run inside the pinned source tree's docker-wasm builder.
source /opt/emsdk/emsdk_env.sh
export EM_CACHE="$2/em-cache"
export PKG_CONFIG_LIBDIR=/usr/lib/i386-linux-gnu/pkgconfig:/usr/share/pkgconfig
export NODE_OPTIONS=--max-old-space-size=16384

source_dir=$1
build_dir=$2
jobs=$3
python3 "$(dirname "$0")/prepare-upstream.py" "$source_dir"

common=(
  -DCMAKE_C_COMPILER_WORKS=1 -DUSE_GMP=OFF -DMMAP=OFF -DUSE_MIMALLOC=OFF
  -DCHECK_OLEAN_VERSION=ON -DSTAGE0_USE_GMP=OFF -DSTAGE0_MMAP=OFF
  -DSTAGE0_LEAN_EXTRA_CXX_FLAGS=-m32 -DSTAGE0_LEANC_OPTS=-m32
  -DSTAGE0_LEANC_EXTRA_CC_FLAGS=-m32 -DSTAGE0_LEAN_EXTRA_LINKER_FLAGS=-m32
  -DSTAGE0_CMAKE_CXX_COMPILER=clang++ -DSTAGE0_CMAKE_C_COMPILER=clang
  -DSTAGE0_CMAKE_EXECUTABLE_SUFFIX= -DSTAGE0_CMAKE_LIBRARY_PATH=/usr/lib/i386-linux-gnu/
)

cmake -S "$source_dir" -B "$build_dir/wasm" "${common[@]}" \
  '-DSTAGE1_LEAN_EXTRA_LAKEFILE_TOML=moreLeancArgs = ["-pthread", "-fwasm-exceptions", "-O1", "-fPIC"]' \
  -DCMAKE_AR="$EMSDK/upstream/emscripten/emar" \
  -DCMAKE_TOOLCHAIN_FILE="$EMSDK/upstream/emscripten/cmake/Modules/Platform/Emscripten.cmake"
cmake --build "$build_dir/wasm" --target stage1 --parallel "$jobs"
