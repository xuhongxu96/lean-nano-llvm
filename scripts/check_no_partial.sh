#!/usr/bin/env bash
# No `partial` definitions anywhere in the repository (the semantics, the tactics, the `llubi`
# port, tests, scripts): every function must be total, so that it reduces in the kernel and
# can be reasoned about. A recursion without an obvious measure takes a fuel argument.
#
# Scans every tracked Lean file. A declaration is `partial` when the keyword appears among its
# leading attributes and modifiers (`@[inline] private partial def`, `partial instance`, ...);
# comments and strings that mention the word are not declarations and are not matched.
set -euo pipefail
cd "$(dirname "$0")/.."

mods='(@\[[^]]*\]|private|protected|noncomputable|scoped|local|unsafe|nonrec)'
pattern="^[[:space:]]*(${mods}[[:space:]]+)*partial[[:space:]]+(def|instance|abbrev|theorem|opaque|example)\\b"

if git ls-files -z -- '*.lean' | xargs -0 grep -nE "$pattern"; then
  echo "Error: 'partial' definitions are not allowed anywhere in the repository." >&2
  exit 1
fi
