"""Vector shuffles, masks and reductions, for fixed and scalable vectors."""

from __future__ import annotations

from .core import POISON, call, case, interesting, main, mask, rule, vec, vty

EW = 16  # element width of the data vectors


def data(r, n, poison=0.1):
    return [POISON if r.random() < poison else r.randrange(1 << EW) for _ in range(n)]


def bits(r, n):
    k = r.randrange(5)
    return [int(k == 0 or (k > 1 and r.random() < 0.5)) for _ in range(n)]


class Vecs:
    """Builds vectors of `known` (minimum) lanes. A scalable vector is computed from
    `llvm.stepvector`, so that its lanes differ, and the machine's vscale is `vs`."""

    def __init__(self, r):
        self.scalable = r.random() < 0.5
        self.vs = r.choice((1, 2, 3, 4)) if self.scalable else 1
        self.decls, self.body, self.n, self.r = {}, "", 0, r

    def ty(self, known, elem=f"i{EW}"):
        return f"<{'vscale x ' * self.scalable}{known} x {elem}>"

    def sfx(self, known, elem=f"i{EW}"):
        return f"{'nx' * self.scalable}v{known}{elem}"

    def call(self, ret, name, args):
        d, c = call(ret, name, args)
        self.decls[name] = d
        self.n += 1
        self.body += f"  %x{self.n} = {c}\n"
        return f"%x{self.n}"

    def data(self, known):
        """`(operand, lanes)`."""
        if not self.scalable:
            xs = data(self.r, known)
            return vec(f"i{EW}", xs), xs
        a, b, ty = self.r.randrange(1 << EW), self.r.randrange(1 << EW) | 1, self.ty(known)
        st = self.call(ty, f"llvm.stepvector.{self.sfx(known)}", [])
        self.n += 1
        k = self.n
        self.body += (f"  %x{k} = mul {ty} {st}, splat (i{EW} {b})\n"
                      f"  %y{k} = add {ty} %x{k}, splat (i{EW} {a})\n")
        return f"%y{k}", [(i * b + a) & mask(EW) for i in range(known * self.vs)]

    def finish(self, v, known, outs, elem=f"i{EW}", **kw):
        """Return a random lane of `v`, whose lanes should be `outs`."""
        k = self.r.randrange(len(outs))
        self.body += f"  %r = extractelement {self.ty(known, elem)} {v}, i32 {k}\n"
        return self.done(elem, outs[k], **kw)

    def done(self, elem, out, **kw):
        ir = main(self.body, elem, *self.decls.values(),
                  attrs=f"vscale_range({self.vs},{self.vs}) " if self.scalable else "")
        return case(ir, out, args=(f"--vscale={self.vs}",) if self.scalable else (), **kw)


@rule("llvm-vector-extract-intrinsic", "llvm.vector.extract", "llvm.stepvector")
def vector_extract(r):
    v = Vecs(r)
    sub = r.choice((1, 2, 4))
    known = sub * r.choice((1, 2, 3, 4))
    x, xs = v.data(known)
    idx = sub * r.randrange(known // sub)
    # a scalable subvector scales the index; the lanes then always exist
    at = idx * v.vs
    ret = v.call(v.ty(sub), f"llvm.vector.extract.{v.sfx(sub)}.{v.sfx(known)}", [(v.ty(known), x), ("i64", idx)])
    return v.finish(ret, sub, xs[at:at + sub * v.vs])


@rule("llvm-vector-extract-intrinsic", "llvm.vector.extract", "llvm.vector.insert")
def vector_fixed_in_scalable(r):
    """Fixed subvector of a scalable vector: the index is not scaled, and lanes beyond the runtime
    length make the whole result poison."""
    v = Vecs(r)
    v.scalable, v.vs = True, r.choice((1, 2, 3, 4))
    sub, known = r.choice((1, 2, 4)), r.choice((1, 2, 4))
    x, xs = v.data(known)
    idx = sub * r.randrange(0, 5)
    ok = idx + sub <= len(xs)
    sty = vty(sub, f"i{EW}")
    if r.random() < 0.5:
        ret = v.call(sty, f"llvm.vector.extract.v{sub}i{EW}.{v.sfx(known)}", [(v.ty(known), x), ("i64", idx)])
        k = r.randrange(sub)
        v.body += f"  %r = extractelement {sty} {ret}, i32 {k}\n"
        return v.done(f"i{EW}", xs[idx + k] if ok else POISON)
    ys = data(r, sub, 0)
    ret = v.call(v.ty(known), f"llvm.vector.insert.{v.sfx(known)}.v{sub}i{EW}",
                 [(v.ty(known), x), (sty, vec(f"i{EW}", ys)), ("i64", idx)])
    return v.finish(ret, known, xs[:idx] + ys + xs[idx + sub:] if ok else [POISON] * len(xs))


@rule("llvm-vector-insert-intrinsic", "llvm.vector.insert")
def vector_insert(r):
    v = Vecs(r)
    sub = r.choice((1, 2, 4))
    known = sub * r.choice((1, 2, 3, 4))
    (x, xs), (y, ys) = v.data(known), v.data(sub)
    idx = sub * r.randrange(known // sub)
    at = idx * v.vs
    ret = v.call(v.ty(known), f"llvm.vector.insert.{v.sfx(known)}.{v.sfx(sub)}",
                 [(v.ty(known), x), (v.ty(sub), y), ("i64", idx)])
    return v.finish(ret, known, xs[:at] + ys + xs[at + len(ys):])


@rule("llvm-vector-reverse-intrinsic", "llvm.vector.reverse", "llvm.vector.splice.left", "llvm.vector.splice.right")
def vector_reverse_splice(r):
    v, known = Vecs(r), r.choice((1, 2, 4, 5))
    (x, xs), (y, ys) = v.data(known), v.data(known)
    op, ty, n = r.choice(("reverse", "splice.left", "splice.right")), v.ty(known), len(xs)
    if op == "reverse":
        return v.finish(v.call(ty, f"llvm.vector.reverse.{v.sfx(known)}", [(ty, x)]), known, xs[::-1])
    k = r.randrange(n + 2)
    at = k if op == "splice.left" else n - k
    outs = (xs + ys)[at:at + n] if k <= n else [POISON] * n
    return v.finish(v.call(ty, f"llvm.vector.{op}.{v.sfx(known)}", [(ty, x), (ty, y), ("i32", k)]), known, outs)


@rule("llvm-vector-interleave2-3-4-5-6-7-8-intrinsic", "llvm.vector.interleave", "llvm.vector.deinterleave")
def vector_interleave(r):
    v, known, f = Vecs(r), r.choice((1, 2, 3)), r.randrange(2, 9)
    ty, big = v.ty(known), v.ty(known * f)
    if r.random() < 0.5:
        ops = [v.data(known) for _ in range(f)]
        ret = v.call(big, f"llvm.vector.interleave{f}.{v.sfx(known * f)}", [(ty, x) for x, _ in ops])
        return v.finish(ret, known * f, [xs[i] for i in range(known * v.vs) for _, xs in ops])
    x, xs = v.data(known * f)
    sty = "{ " + ", ".join([ty] * f) + " }"
    ret = v.call(sty, f"llvm.vector.deinterleave{f}.{v.sfx(known * f)}", [(big, x)])
    k = r.randrange(f)
    v.body += f"  %f = extractvalue {sty} {ret}, {k}\n"
    return v.finish("%f", known, xs[k::f])


@rule("llvm-get-active-lane-mask-intrinsics", "llvm.get.active.lane.mask")
def active_lane_mask(r):
    v, known, w = Vecs(r), r.choice((1, 2, 4, 8)), r.choice((3, 8, 32, 64))
    b, n = interesting(r, w), interesting(r, w)
    ret = v.call(v.ty(known, "i1"), f"llvm.get.active.lane.mask.{v.sfx(known, 'i1')}.i{w}", [(f"i{w}", b), (f"i{w}", n)])
    return v.finish(ret, known, [int(b + i < n) for i in range(known * v.vs)], "i1")


@rule("llvm-experimental-cttz-elts-intrinsic", "llvm.experimental.cttz.elts")
def cttz_elts(r):
    """Poison when the result type cannot hold the number of elements, whatever the count."""
    n, w, zp, ew = r.choice((1, 2, 3, 4, 8, 16)), r.choice((1, 2, 3, 4, 5, 8, 32)), r.randrange(2), r.choice((1, 8, 32))
    xs = [0] * n if r.random() < 0.3 else [r.choice((0, 0, 0, 1)) for _ in range(n)]
    decl, c = call(f"i{w}", f"llvm.experimental.cttz.elts.i{w}.v{n}i{ew}", [(vty(n, f"i{ew}"), vec(f"i{ew}", xs)), ("i1", zp)])
    k = xs.index(1) if 1 in xs else n
    return case(main(f"  %r = {c}\n", f"i{w}", decl), POISON if n > mask(w) or (zp and k == n) else k)


@rule("llvm-experimental-vector-compress-intrinsics", "llvm.experimental.vector.compress",
      "llvm.experimental.vector.extract.last.active", "llvm.experimental.vector.match")
def vector_masked_shuffles(r):
    n = r.choice((1, 2, 4, 8))
    xs, ps, m = data(r, n), data(r, n), bits(r, n)
    ty, mv = vty(n, f"i{EW}"), (vty(n, "i1"), vec("i1", m))
    on = [x for x, b in zip(xs, m) if b]
    op, k = r.randrange(3), r.randrange(n)
    if op == 0:
        decl, c = call(ty, f"llvm.experimental.vector.compress.v{n}i{EW}",
                       [(ty, vec(f"i{EW}", xs)), mv, (ty, vec(f"i{EW}", ps))])
        return case(main(f"  %v = {c}\n  %r = extractelement {ty} %v, i32 {k}\n", f"i{EW}", decl), (on + ps[len(on):])[k])
    if op == 1:
        decl, c = call(f"i{EW}", f"llvm.experimental.vector.extract.last.active.v{n}i{EW}",
                       [(ty, vec(f"i{EW}", xs)), mv, (f"i{EW}", ps[0])])
        return case(main(f"  %r = {c}\n", f"i{EW}", decl), on[-1] if on else ps[0])
    j = r.choice((1, 2, 4))
    xs, ys = [r.randrange(4) for _ in range(n)], [r.randrange(4) for _ in range(j)]
    decl, c = call(vty(n, "i1"), f"llvm.experimental.vector.match.v{n}i8.v{j}i8",
                   [(vty(n, "i8"), vec("i8", xs)), (vty(j, "i8"), vec("i8", ys)), mv])
    return case(main(f"  %v = {c}\n  %r = extractelement {vty(n, 'i1')} %v, i32 {k}\n", "i1", decl), int(m[k] and xs[k] in ys))


@rule("llvm-vp-merge-intrinsics", "llvm.vp.merge")
def vp_merge(r):
    """The pivot has no upper limit, unlike an explicit vector length."""
    n = r.choice((1, 2, 4, 8))
    xs, ys, m, k = data(r, n), data(r, n), bits(r, n), r.randrange(n)
    p = r.choice((r.randrange(n + 1), n + 1, 1 << 31, mask(32)))
    ty = vty(n, f"i{EW}")
    decl, c = call(ty, f"llvm.vp.merge.v{n}i{EW}", [(vty(n, "i1"), vec("i1", m)), (ty, vec(f"i{EW}", xs)),
                                                   (ty, vec(f"i{EW}", ys)), ("i32", p)])
    return case(main(f"  %v = {c}\n  %r = extractelement {ty} %v, i32 {k}\n", f"i{EW}", decl),
                xs[k] if m[k] and k < p else ys[k])


@rule("llvm-matrix-transpose-intrinsic", "llvm.matrix.transpose")
def matrix_transpose(r):
    a, b = r.randrange(1, 5), r.randrange(1, 5)
    xs, ty, k = data(r, a * b), vty(a * b, f"i{EW}"), r.randrange(a * b)
    decl, c = call(ty, f"llvm.matrix.transpose.v{a * b}i{EW}", [(ty, vec(f"i{EW}", xs)), ("i32", a), ("i32", b)])
    return case(main(f"  %v = {c}\n  %r = extractelement {ty} %v, i32 {k}\n", f"i{EW}", decl),
                [xs[j * a + i] for i in range(a) for j in range(b)][k])


@rule("llvm-experimental-get-vector-length-intrinsic", "llvm.experimental.get.vector.length", "llvm.vscale")
def get_vector_length(r):
    """The four constraints on the result, including the one across the iterations of a loop
    (`%bad` accumulates violations), and that the choice they leave is really taken."""
    vf, scalable = r.choice((1, 2, 3, 4, 8)), r.random() < 0.5
    vs = r.choice((1, 2, 4)) if scalable else 1
    lanes, w = vf * vs, r.choice((8, 16, 32, 64))
    args = (f"--vscale={vs}",) if scalable else ()
    attrs = f"vscale_range({vs},{vs}) " if scalable else ""
    cnt = r.randrange(0, min(4 * lanes + 3, 200))
    decl, c = call("i32", f"llvm.experimental.get.vector.length.i{w}", [(f"i{w}", "%cnt"), ("i32", vf), ("i1", int(scalable))])
    if r.random() < 0.4:
        lo = -(-cnt // -(-cnt // lanes)) if cnt else 0
        ok = range(lo, min(cnt, lanes) + 1)
        return case(main(f"  %cnt = add i{w} {cnt}, 0\n  %r = {c}\n", "i32", decl, attrs=attrs), *ok,
                    args=args, seeds=16 if len(ok) > 1 else 1, reach=min(len(ok), 2))
    # only a long loop over many lanes leaves room for an increase
    vf = r.choice((4, 8, 16))
    lanes = vf * vs
    cnt = r.randrange(lanes, min(6 * lanes, mask(w) // 2 + 1 if w == 8 else 6 * lanes))
    c = call("i32", f"llvm.experimental.get.vector.length.i{w}", [(f"i{w}", "%cnt"), ("i32", vf), ("i1", int(scalable))])[1]
    it = -(-cnt // lanes)
    ir = f"""{decl}define i32 @main() {attrs}{{
entry:
  br label %loop
loop:
  %cnt = phi i{w} [ {cnt}, %entry ], [ %next, %loop ]
  %prev = phi i32 [ {lanes}, %entry ], [ %len, %loop ]
  %bad = phi i1 [ false, %entry ], [ %bad.next, %loop ]
  %n = phi i32 [ 1, %entry ], [ %n.next, %loop ]
  %len = {c}
  %up = icmp ugt i32 %len, %prev
  %bad.next = or i1 %bad, %up
  %len.w = {'zext i32 %len to i64' if w == 64 else f'trunc i32 %len to i{w}' if w < 32 else 'add i32 %len, 0'}
  %next = sub i{w} %cnt, %len.w
  %n.next = add i32 %n, 1
  %done = icmp eq i{w} %next, 0
  br i1 %done, label %exit, label %loop
exit:
  %r = select i1 %bad.next, i32 -1, i32 %n
  ret i32 %r
}}
"""
    return case(ir, it, args=args, seeds=12)
