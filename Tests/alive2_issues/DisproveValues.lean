import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.Refinement.LlText

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement
/-!
# Alive2 issue #1201: bug in minnum and maxnum

<https://github.com/AliveToolkit/alive2/issues/1201>: maxnum(+0, -0) is +0.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1201p :
    ¬ ll_refines% "declare float @llvm.maxnum.f32(float, float)
define float @src() {
  %r = call float @llvm.maxnum.f32(float 0.0, float -0.0)
  ret float %r
}
define float @tgt() {
  ret float -0.0
}
" := by
  llvm_disprove

/-!
# Alive2 issue #1213: False negative due to possibly incomplete handling of `memory(argmem: ...)`

<https://github.com/AliveToolkit/alive2/issues/1213>: store observed by a call with memory(argmem: readwrite).
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1213 :
    ¬ ll_refines% "declare void @f(ptr)

define void @src(ptr %a) {
entry:
  store i32 1, ptr %a, align 4
  call void @f(ptr %a) memory(argmem: readwrite) willreturn
  ret void
}
define void @tgt(ptr %a) {
entry:
  ret void
}
" := by
  -- `%a` points into a global: `@src`'s store is defined and its call to `@f` is an event
  -- `@tgt` does not make
  llvm_disprove [ll_global_ptr% "@w = global [16 x i8] zeroinitializer" "w"]
    (module := ll_mod% "@w = global [16 x i8] zeroinitializer")

/-!
# Alive2 issue #1262: ldexp intrinsic not understood

<https://github.com/AliveToolkit/alive2/issues/1262>: ldexp exponent changed.
-/



/-- `@tgt` does not refine `@src`, as the issue says: `ldexp(1.0, 1)` is `2.0` in `@src` and
`ldexp(1.0, 0)` is `1.0` in `@tgt`. -/
theorem alive2_1262 :
    ¬ ll_refines% "declare float @llvm.ldexp.f32.i32(float, i32)
define float @src(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 %y)
  ret float %z
}
define float @tgt(float %x, i32 %y) {
  %z = call float @llvm.ldexp.f32.i32(float %x, i32 0)
  ret float %z
}
" := by
  llvm_disprove [RegisterValue.float AST.FloatType.float (PoisonOr.value { bits := 0x3f800000 }),
    RegisterValue.bv 32 (PoisonOr.value 1)]

/-!
# Alive2 issue #1279: Mismatch reported for nan values for promotion of half operation to float

<https://github.com/AliveToolkit/alive2/issues/1279>: half op promoted to float (double rounding is exact for half).
-/



/-- `@tgt` does not refine `@src`: computing `x * y + z` in `float` and rounding once to `half` is
more precise than `@src`'s two `half` roundings, and the results differ: for `x = 0x3926`
(0.6436), `y = 0xa170` (-0.01062), `z = 0xa09f` (-0.009026), `@src` returns `0xa410` (-0.015869)
and `@tgt` `0xa40f` (-0.015854). -/
theorem alive2_1279 :
    ¬ ll_refines% "define half @src(half noundef %x, half noundef %y, half noundef %z) {
  %mul = fmul half %x, %y
  %result = fadd half %mul, %z
  ret half %result
}

define half @tgt(half %x, half %y, half %z) {
  %x.ext = fpext half %x to float
  %y.ext = fpext half %y to float
  %z.ext = fpext half %z to float
  %mul = fmul float %x.ext, %y.ext
  %add = fadd float %mul, %z.ext
  %result = fptrunc float %add to half
  ret half %result
}
" := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x3926)), .float .half (.value (IEEEFloat.ofNatBits 0xa170)),
    .float .half (.value (IEEEFloat.ofNatBits 0xa09f))]

/-!
# Alive2 issue #1295: byval unsoundness

<https://github.com/AliveToolkit/alive2/issues/1295>: byval copies the pointed-to value.
-/



set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1295 :
    ¬ ll_refines% "declare i32 @g(ptr byval(i32))

define i32 @src() {
entry:
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 1, ptr %p, align 4
  store i32 2, ptr %q, align 4
  %r = call i32 @g(ptr byval(i32) %p)
  ret i32 %r
}

define i32 @tgt() {
entry:
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 1, ptr %p, align 4
  store i32 2, ptr %q, align 4
  %r = call i32 @g(ptr byval(i32) %q)
  ret i32 %r
}
" := by
  -- the `byval` copies hold 1 and 2: the call to `@g` observes different memory
  llvm_disprove []

/-!
# Alive2 issue #1360: missed alarm bug

<https://github.com/AliveToolkit/alive2/issues/1360>: frozen value passed to a call and returned.
Our analogue was a gap in `llvm_disprove`: a source with a value choice (here `freeze`) was
refuted only against a target without events.
-/



/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1360 :
    ¬ ll_refines% "declare void @g(i32)

define i32 @src() {
  %x = freeze i32 poison
  call void @g(i32 %x)
  ret i32 %x
}

define i32 @tgt() {
  call void @g(i32 0)
  ret i32 1
}
" := by
  -- for every value `%x` may take: `g(x)` meets the target's `g(0)` only if `x = 0`,
  -- and then `@src` returns 0, not 1
  llvm_disprove []

end LeanNanoLlvm.Tests.Alive2Issues
