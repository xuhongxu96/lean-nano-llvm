import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1383: alive-tv loop unrolling rejects valid transformations (missing or stale exit values)

<https://github.com/AliveToolkit/alive2/issues/1383>: phi folded: equal on every edge.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` refines `@src`. Not yet decided (`llvm_refine`): `llvm_refine` does
not handle this loop. -/
def alive2_1383_claim : Prop :=
  ll_refines% "define i32 @src(i32 %0) {
entry:
  br label %H

H:
  %4 = phi i32 [ %0, %entry ], [ 0, %L ]
  switch i32 %0, label %X [
    i32 1, label %T
    i32 2, label %L
    i32 3, label %J
  ]

T:
  br label %J

L:
  %c = icmp eq i32 %4, 0
  br i1 %c, label %J, label %H

J:
  %m = phi i32 [ %4, %H ], [ %4, %T ], [ 0, %L ]
  br label %X

X:
  %r = phi i32 [ %m, %J ], [ 0, %H ]
  ret i32 %r
}

define i32 @tgt(i32 %0) {
entry:
  br label %H

H:
  %4 = phi i32 [ %0, %entry ], [ 0, %L ]
  switch i32 %0, label %X [
    i32 1, label %T
    i32 2, label %L
    i32 3, label %J
  ]

T:
  br label %J

L:
  %c = icmp eq i32 %4, 0
  br i1 %c, label %J, label %H

J:
  br label %X

X:
  %r = phi i32 [ %4, %J ], [ 0, %H ]
  ret i32 %r
}
"

end LeanNanoLlvm.Tests.Alive2Issues
