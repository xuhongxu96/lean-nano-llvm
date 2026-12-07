#!/usr/bin/env bash
# Build the two oracles used by the differential-testing campaign at pinned revisions:
#   * llubi    (llvm-project/llvm/tools/llubi), the UB-aware LLVM IR interpreter
#   * alive-tv (AliveToolkit/alive2), the refinement checker
# plus the LLVM utilities the corpus and mutation pipeline need (opt, llvm-as, llvm-dis,
# FileCheck). One LLVM build with RTTI (required by Alive2) serves both oracles, so that
# llubi and Alive2 parse IR with the same LLVM.
#
# Usage: difftest/tools/build_oracles.sh [PREFIX]   (default PREFIX: difftest/.oracles)
#
# Pins are read from difftest/tools/pins.env; the resulting versions (commit hashes, Z3
# version, compiler) are written to $PREFIX/versions.json for the paper's artifact section.
# Prerequisites: cmake, ninja, a C++20 compiler, re2c, zlib.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
# shellcheck source=pins.env
source "$HERE/pins.env"
PREFIX=${1:-$ROOT/difftest/.oracles}
JOBS=${JOBS:-$(nproc)}
mkdir -p "$PREFIX"
PREFIX=$(cd "$PREFIX" && pwd)

fetch() { # fetch DIR URL COMMIT
  local dir=$1 url=$2 commit=$3
  if [ ! -d "$dir/.git" ]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "$url"
  fi
  if [ "$(git -C "$dir" rev-parse -q --verify HEAD 2>/dev/null || true)" != "$commit" ]; then
    git -C "$dir" fetch -q --depth 1 origin "$commit"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
}

fetch_tag() { # fetch_tag DIR URL TAG
  local dir=$1 url=$2 tag=$3
  if [ ! -d "$dir/.git" ]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "$url"
  fi
  if [ "$(git -C "$dir" describe --tags --exact-match 2>/dev/null || true)" != "$tag" ]; then
    git -C "$dir" fetch -q --depth 1 origin tag "$tag"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
}

LLVM_SRC=${LLVM_SRC:-$PREFIX/src/llvm-project}
Z3_SRC=${Z3_SRC:-$PREFIX/src/z3}
ALIVE2_SRC=${ALIVE2_SRC:-$PREFIX/src/alive2}
fetch "$LLVM_SRC" https://github.com/llvm/llvm-project.git "$LLVM_COMMIT"
fetch_tag "$Z3_SRC" https://github.com/Z3Prover/z3.git "$Z3_TAG"
fetch "$ALIVE2_SRC" https://github.com/AliveToolkit/alive2.git "$ALIVE2_COMMIT"

Z3_BUILD=$PREFIX/build/$Z3_TAG
Z3_INSTALL=$PREFIX/install/z3
Z3_CMAKE_ARGS=()
if ! printf '#include <format>\nint main() { return 0; }\n' | "${CXX:-c++}" -std=c++20 -x c++ -fsyntax-only - >/dev/null 2>&1; then
  COMPAT_FMT=$PREFIX/build/compat-format
  mkdir -p "$COMPAT_FMT"
  cat >"$COMPAT_FMT/format" <<'EOF'
#pragma once
#include <sstream>
#include <string>
#include <string_view>

namespace std {
namespace detail_z3_compat_format {
inline void fmt_impl(std::ostringstream& oss, std::string_view fmt) {
    oss << fmt;
}
template <typename T, typename... Args>
inline void fmt_impl(std::ostringstream& oss, std::string_view fmt, const T& first, const Args&... rest) {
    auto pos = fmt.find("{}");
    if (pos == std::string_view::npos) {
        oss << fmt;
        return;
    }
    oss << fmt.substr(0, pos) << first;
    fmt_impl(oss, fmt.substr(pos + 2), rest...);
}
} // namespace detail_z3_compat_format

template <typename... Args>
inline std::string format(std::string_view fmt, const Args&... args) {
    std::ostringstream oss;
    detail_z3_compat_format::fmt_impl(oss, fmt, args...);
    return oss.str();
}
} // namespace std
EOF
  Z3_CMAKE_ARGS+=("-DCMAKE_CXX_FLAGS=-idirafter $COMPAT_FMT")
fi
cmake -S "$Z3_SRC" -B "$Z3_BUILD" -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_INSTALL_PREFIX="$Z3_INSTALL" \
  -DZ3_BUILD_LIBZ3_SHARED=ON \
  -DZ3_BUILD_EXECUTABLE=ON \
  -DZ3_BUILD_TEST_EXECUTABLES=OFF \
  "${Z3_CMAKE_ARGS[@]}" >/dev/null
ninja -C "$Z3_BUILD" -j "$JOBS"
ninja -C "$Z3_BUILD" install >/dev/null
Z3_LIB=$(find "$Z3_INSTALL" \( -name 'libz3.so' -o -name 'libz3.dylib' \) | head -n 1)
Z3_LIB_DIR=$(dirname "$Z3_LIB")

LLVM_BUILD=$PREFIX/build/llvm
cmake -S "$LLVM_SRC/llvm" -B "$LLVM_BUILD" -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DLLVM_ENABLE_ASSERTIONS=ON \
  -DLLVM_ENABLE_RTTI=ON \
  -DLLVM_ENABLE_EH=ON \
  -DLLVM_TARGETS_TO_BUILD=X86 \
  -DLLVM_ENABLE_PROJECTS= \
  -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_INCLUDE_EXAMPLES=OFF \
  -DLLVM_ENABLE_ZSTD=OFF \
  -DLLVM_PARALLEL_LINK_JOBS=2 >/dev/null
ninja -C "$LLVM_BUILD" -j "$JOBS" llubi opt llvm-as llvm-dis llvm-extract FileCheck not count \
  LLVMPasses LLVMCodeGen LLVMX86CodeGen LLVMX86Desc LLVMX86Info LLVMBitWriter LLVMIRReader

ALIVE2_BUILD=$PREFIX/build/alive2
cmake -S "$ALIVE2_SRC" -B "$ALIVE2_BUILD" -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_LLVM_UTILS=ON \
  -DCMAKE_PREFIX_PATH="$LLVM_BUILD;$Z3_INSTALL" \
  -DZ3_INCLUDE_DIR="$Z3_INSTALL/include" \
  -DZ3_LIBRARIES="$Z3_LIB" \
  -DCMAKE_BUILD_RPATH="$Z3_LIB_DIR" \
  -DCMAKE_INSTALL_RPATH="$Z3_LIB_DIR" >/dev/null
ninja -C "$ALIVE2_BUILD" -j "$JOBS" alive-tv alive-exec

mkdir -p "$PREFIX/bin"
ln -sf "$Z3_INSTALL/bin/z3" "$PREFIX/bin/z3"
for t in llubi opt llvm-as llvm-dis llvm-extract FileCheck not count; do
  ln -sf "$LLVM_BUILD/bin/$t" "$PREFIX/bin/$t"
done
for t in alive-tv alive-exec; do
  ln -sf "$ALIVE2_BUILD/$t" "$PREFIX/bin/$t"
done

z3v=$("$PREFIX/bin/z3" --version 2>/dev/null || z3 --version 2>/dev/null || echo unknown)
cxxv=$(c++ --version | head -1)
cat >"$PREFIX/versions.json" <<JSON
{
  "llvm_commit": "$(git -C "$LLVM_SRC" rev-parse HEAD)",
  "llvm_commit_date": "$(git -C "$LLVM_SRC" log -1 --format=%cI)",
  "alive2_commit": "$(git -C "$ALIVE2_SRC" rev-parse HEAD)",
  "alive2_commit_date": "$(git -C "$ALIVE2_SRC" log -1 --format=%cI)",
  "z3_tag": "$Z3_TAG",
  "z3": "$z3v",
  "cxx": "$cxxv",
  "llvm_build_flags": "Release, assertions ON, RTTI ON, EH ON, targets X86"
}
JSON
echo "Oracles installed in $PREFIX/bin; versions in $PREFIX/versions.json"
