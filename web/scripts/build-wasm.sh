#!/usr/bin/env bash
set -euo pipefail

# Usage: build-wasm.sh [BUILD_DIR]   build into BUILD_DIR, by default web/.wasm-build
#        build-wasm.sh --image        print the builder image's name, for CI to build it with a cache
# An isolated build keeps 32-bit .olean files out of the native checkout's Lake cache.
repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
emsdk="${NANO_EMSDK_VERSION:-4.0.22}"
# The image is named by its Dockerfile, so an image of that name is up to date.
image="lean-nano-llvm-emscripten-builder:$emsdk-$(sha256sum "$repo/web/scripts/Dockerfile" | cut -c1-12)"
if [[ "${1:-}" == --image ]]; then
  echo "$image"
  exit
fi
build="${1:-"$repo/web/.wasm-build"}"
mkdir -p "$build"
build="$(cd -- "$build" && pwd)"
jobs="${NANO_WASM_JOBS:-$(getconf _NPROCESSORS_ONLN)}"
toolchain="$(cat "$repo/lean-toolchain")"
version="${toolchain#leanprover/lean4:}"
if [[ "$version" == "$toolchain" || "$version" != v* ]]; then
  printf 'Expected an official Lean release tag in lean-toolchain, got %s\n' "$toolchain" >&2
  exit 1
fi
# Print each step with the time since the build started, so a long quiet step can be told apart.
started=$SECONDS
step() { printf '==> [%d:%02d] %s\n' $(((SECONDS - started) / 60)) $(((SECONDS - started) % 60)) "$*"; }
source_dir="$build/source-$version"
mkdir -p "$repo/web/public/lean-wasm"
step "Get Lean $version and CaDiCaL"
if [[ ! -d "$source_dir/.git" ]]; then
  git clone --depth=1 --branch "$version" https://github.com/leanprover/lean4.git "$source_dir"
fi
commit="$(git -C "$source_dir" rev-parse "$version^{commit}")"
test "$(git -C "$source_dir" rev-parse HEAD)" = "$commit"
# The SAT solver for `bv_decide`, at the version this Lean release builds (see web-host.c).
cadical_tag="$(sed -n 's/^ *GIT_TAG \(rel-[0-9.]*\)$/\1/p' "$source_dir/CMakeLists.txt")"
if [[ -z "$cadical_tag" ]]; then
  printf 'Could not find the CaDiCaL version in %s/CMakeLists.txt\n' "$source_dir" >&2
  exit 1
fi
cadical_dir="$build/cadical-$cadical_tag"
if [[ ! -d "$cadical_dir/.git" ]]; then
  git -c advice.detachedHead=false clone --depth=1 --branch "$cadical_tag" https://github.com/arminbiere/cadical.git "$cadical_dir"
fi
if docker image inspect "$image" >/dev/null 2>&1; then
  step "Use the Emscripten builder image $image"
else
  step "Build the Emscripten builder image $image"
  docker build --platform linux/amd64 --build-arg "EMSDK_VERSION=$emsdk" -t "$image" "$repo/web/scripts"
fi

docker run --rm --platform linux/amd64 --user "$(id -u):$(id -g)" -e GIT_CONFIG_GLOBAL=/tmp/lean-nano-llvm-gitconfig \
  -e "BUILD_STARTED=$(($(date +%s) - (SECONDS - started)))" -e SOURCE_DATE_EPOCH=0 \
  -v "$source_dir:/source" -v "$cadical_dir:/cadical:ro" -v "$build:/workspace" \
  -v "$repo:/repo:ro" -v "$repo/web/public/lean-wasm:/output" \
  "$image" bash -euc '
    step() { elapsed=$(($(date +%s) - BUILD_STARTED)); printf "==> [%d:%02d] %s\n" $((elapsed / 60)) $((elapsed % 60)) "$*"; }
    git config --global --add safe.directory /source
    build="/workspace/$2/$3"
    stage="$build/wasm/stage1"
    # Lean'\''s stage1 makefile relinks its command-line bin/lean.js on every build, which takes
    # minutes and which the browser runtime does not use. So skip stage1 when nothing it is built
    # from changed: the Lean commit, Emscripten, and the scripts that patch and configure it.
    inputs="$(cat /repo/web/scripts/build-toolchains.sh /repo/web/scripts/prepare-upstream.py \
      /repo/web/scripts/upstream/* | sha256sum) $2 $3"
    if [[ -f "$stage/lib/lean/Init.olean" && "$(cat "$build/stage1.inputs" 2>/dev/null)" == "$inputs" ]]; then
      step "Lean with Emscripten (stage1) is up to date"
    else
      step "Build Lean with Emscripten (stage1)"
      rm -f "$build/stage1.inputs"
      bash /repo/web/scripts/build-toolchains.sh /source "$build" "$1"
      echo "$inputs" > "$build/stage1.inputs"
    fi
    set +u
    source /opt/emsdk/emsdk_env.sh >/dev/null 2>&1
    set -u
    export EM_CACHE="$build/em-cache"
    export PATH="$build/wasm/stage0/bin:$PATH"
    test "$(lean --githash)" = "$2"
    step "Compile the runtime and libraries as plain WASM"
    python3 /repo/web/scripts/compile-runtime.py /source "$stage" "$build/runtime" --jobs "$1"
    step "Link the browser runtime"
    bash /repo/web/scripts/build-server.sh "$stage" "$build/runtime" /cadical "$build/server"
    # The project builds in a directory that stays, so Lake rebuilds only what changed (CI caches
    # it on its own). The sources are copied afresh; Lake compares their content, not their times.
    project=/workspace/project
    mkdir -p "$project"
    rm -rf "$project/LeanNanoLlvm"
    cp -rp /repo/LeanNanoLlvm /repo/lakefile.toml /repo/lean-toolchain "$project/"
    cd "$project"
    step "Build this project as 32-bit Lean"
    lake build +LeanNanoLlvm.Refinement.WebSyntax
    step "Pack the files for the browser"
    python3 /repo/web/scripts/pack-wasm.py "$stage/lib/lean" .lake/build/lib/lean "$build/server" /output "$2"
    step "Done"
  ' bash "$jobs" "$commit" "$emsdk"
