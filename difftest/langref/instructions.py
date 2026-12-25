"""Instructions, attributes and constants whose rules depend on a setting that is easy to
overlook: the index type, zero-sized types, `undef`, `noreturn`, the floating-point format."""

from __future__ import annotations

from .core import POISON, UB, case, interesting, main, mask, rule, s, u
from .floats import FMTS, class_bit, decode, ins, is_inf, is_nan, pow2, value

SIZE = 64


def rtype(r, i64_align, depth=0):
    """`(text, alloc size, alignment, index children)`; arrays may be empty."""
    k = r.randrange(6) if depth < 2 else 0
    if k in (0, 1):
        w = r.choice((1, 2, 4, 8))
        return (f"i{8 * w}", w, i64_align if w == 8 else w, None)
    if k in (2, 3, 4):
        t = rtype(r, i64_align, depth + 1)
        n = r.choice((0, 1, 2, 3, 20, 129, 257)) if depth == 0 else r.choice((0, 1, 3))
        return (f"[{n} x {t[0]}]", n * t[1], t[2], t)
    fs = [rtype(r, i64_align, depth + 1) for _ in range(r.randrange(1, 4))]
    off, offs = 0, []
    al = max(f[2] for f in fs)
    for f in fs:
        off = -(-off // f[2]) * f[2]
        offs.append(off)
        off += f[1]
    return ("{ " + ", ".join(f[0] for f in fs) + " }", -(-off // al) * al, al, list(zip(fs, offs)))


def path(r, t, small):
    """Random indices into `t`: `[(index text, index value, index width, scale or offset)]`."""
    def ix():
        w = r.choice((8, 16, 32, 64, 128))
        v = r.choice((-2, -1, 0, 0, 1, 1, 2, 3)) if small else s(interesting(r, w), w)
        return w, v

    w, v = ix()
    out = [(f"i{w} {v}", v, w, t[1], False)]
    while t[3] and r.random() < 0.8:
        if isinstance(t[3], list):
            k = r.randrange(len(t[3]))
            t, off = t[3][k]
            out.append((f"i32 {k}", 1, 0, off, k == 0))
        else:
            t = t[3]
            w, v = ix()
            out.append((f"i{w} {v}", v, w, t[1], False))
    return out


@rule("getelementptr-instruction", weight=4)
def gep_wrap(r):
    """`nusw` and `nuw`, and plain wrapping in the index type."""
    return gep(r, False)


@rule("getelementptr-instruction", weight=4)
def gep_inbounds(r):
    """`inbounds`, from bases inside and outside the object. All-zero *indices* are always in
    bounds; a zero *offset* (from a non-zero index into an empty type) is not."""
    return gep(r, True)


def gep(r, inb):
    """The rules on integers without a bound, step by step as LangRef lists them."""
    idx = r.choice((8, 8, 16, 32, 64))
    i64_align = r.choice((4, 8))
    t = rtype(r, i64_align)
    if r.random() < 0.3:
        n = r.choice((0, 0, 1, 2)) if inb else r.choice((128, 129, 256, 257, 300))
        t = (f"[{n} x {t[0]}]", n * t[1], t[2], t)
    p = path(r, t, small=inb or r.random() < 0.7)
    nusw, nuw = (True, False) if inb else (r.random() < 0.5, r.random() < 0.5)
    flags = "inbounds " if inb else "nusw " * nusw + "nuw " * nuw
    M = 1 << idx
    if inb:
        idx = r.choice((32, 64))
        M = 1 << idx
        base = r.choice((r.randrange(SIZE + 1), SIZE, SIZE + 1, SIZE + 2))
        head = f"  %b = getelementptr i8, ptr @g, i{idx} {base}\n"
        glob, addr = f"@g = global [{SIZE} x i8] zeroinitializer, align {SIZE}\n", None
        tail = "  %gi = ptrtoint ptr @g to i64\n  %pi = ptrtoint ptr %p to i64\n  %r = sub i64 %pi, %gi\n"
    else:
        addr = interesting(r, 64)
        head, glob = f"  %b = inttoptr i64 {addr} to ptr\n", ""
        tail = "  %r = ptrtoint ptr %p to i64\n"
    bad = False
    total = cur = base if inb else addr % M
    so = uo = 0
    nonzero = any((not z) if w == 0 else v != 0 for _, v, w, _, z in p)
    if inb and nonzero:
        bad |= base > SIZE
    fits_s, fits_u = (lambda x: -M // 2 <= x < M // 2), (lambda x: 0 <= x < M)
    for _, v, w, k, _ in p:
        # a struct field is index 1 of "size" its offset; that offset counts as an index too
        si, ui = s(v, idx), u(v, idx)
        if w > idx:
            bad |= nusw and si != v
            bad |= nuw and ui != u(v, w)
        bad |= nusw and not fits_s(si * k)
        bad |= nuw and not fits_u(ui * k)
        d = u(si * k, idx)
        so, uo = so + s(d, idx), uo + d
        bad |= nusw and not fits_s(so)
        bad |= nuw and not fits_u(uo)
        so, uo = s(so, idx), u(uo, idx)
        if inb:
            total += s(d, idx)
            bad |= nonzero and not 0 <= total <= SIZE
        else:
            bad |= nusw and not fits_u(cur + s(d, idx))
            bad |= nuw and not fits_u(cur + d)
            cur = (cur + d) % M
    z = u(total, 64) if inb else (addr & ~mask(idx)) | cur
    ir = main(f"{head}  %p = getelementptr {flags}{t[0]}, ptr %b, {', '.join(x[0] for x in p)}\n{tail}",
              "i64", glob, layout=f"e-p:64:64:64:{idx}-i64:{8 * i64_align}")
    return case(ir, POISON if bad else z)


CALLS = [("i32", "llvm.bswap.i32", "i32 1"), ("i32", "llvm.smax.i32", "i32 1, i32 2"), ("ptr", "malloc", "i64 8"),
         ("ptr", "calloc", "i64 1, i64 8"), ("void", "llvm.donothing", ""), ("void", "llvm.assume", "i1 true"),
         ("void", "free", "ptr null"), ("i32", "f", "i32 3"), ("i32", "llvm.vscale.i32", ""), ("i32", "puts", "ptr @s"),
         ("void", "llvm.memset.p0.i64", "ptr @s, i8 0, i64 1, i1 false")]


@rule("function-attributes", "llvm.donothing")
def noreturn(r):
    """Returning from a `noreturn` call is UB, whether the callee is a function, an intrinsic or a
    library function, and whether the call or the declaration says so."""
    ret, name, args = r.choice(CALLS)
    where = r.choice(("call", "decl", "none"))
    tys = ", ".join(("i1 immarg" if a.split()[0] == "i1" and "memset" in name else a.split()[0]) for a in args.split(", ") if a)
    attr = {w: " noreturn" * (w == where) for w in ("call", "decl")}
    if name == "f":
        fn = f"define i32 @f(i32 %x){attr['decl']} {{\n  ret i32 %x\n}}\n"
    else:
        fn = f"declare {ret} @{name}({tys}){attr['decl']}\n"
    body = f"  {'%x = ' if ret != 'void' else ''}call {ret} @{name}({args}){attr['call']}\n  %r = add i32 7, 0\n"
    return case(main(body, "i32", '@s = global [2 x i8] c"a\\00"\n', fn), 7 if where == "none" else UB)


@rule("undefined-values", "llvm.assume")
def undef_uses(r):
    """Uses of a literal `undef` that LangRef calls immediate UB, and some that it does not."""
    ty, n = r.choice((("i1", 0), ("i8", 0), ("i32", 0), ("i64", 0)))
    ub = [
        f"define i32 @main() {{\n  br i1 undef, label %a, label %b\na:\n  ret i32 1\nb:\n  ret i32 2\n}}\n",
        f"define i32 @main() {{\n  switch {ty} undef, label %a [ {ty} 1, label %b ]\na:\n  ret i32 1\nb:\n  ret i32 2\n}}\n",
        f"define i32 @f({ty} noundef %x) {{\n  ret i32 0\n}}\ndefine i32 @main() {{\n  %r = call i32 @f({ty} undef)\n  ret i32 %r\n}}\n",
        f"define i32 @f({ty} %x) {{\n  ret i32 0\n}}\ndefine i32 @main() {{\n  %r = call i32 @f({ty} noundef undef)\n  ret i32 %r\n}}\n",
        f"define noundef {ty} @f() {{\n  ret {ty} undef\n}}\ndefine i32 @main() {{\n  %x = call {ty} @f()\n  ret i32 0\n}}\n",
        f"define i32 @main() {{\n  store {ty} 0, ptr undef\n  ret i32 0\n}}\n",
        f"define i32 @main() {{\n  %x = load {ty}, ptr undef\n  ret i32 0\n}}\n",
    ]
    if r.random() < 0.7:
        return case(r.choice(ub), UB, args=("--undef",), seeds=8)
    ok = r.choice((
        "  %r = select i1 undef, i32 1, i32 2\n", "  %b = zext i1 undef to i32\n  %r = add i32 %b, 1\n",
        "  %f = freeze i1 undef\n  %r = select i1 %f, i32 1, i32 2\n"))
    return case(main(ok, "i32"), 1, 2, args=("--undef",), seeds=16, reach=2)


@rule("parameter-attributes")
def nofpclass(r):
    """A parameter or result of an excluded class is poison, in every floating-point format."""
    f, m = r.choice(FMTS), r.choice((1 << r.randrange(10), r.randrange(1, 1024)))
    x = value(r, f, 0.8)
    v, iw = decode(x, f), f"i{f.width}"
    attr, on_ret = f"nofpclass({m})", r.random() < 0.5
    fn = (f"define {attr if on_ret else ''} {f.ty} @f({f.ty} {'' if on_ret else attr} %x) {{\n  ret {f.ty} %x\n}}\n")
    body = f"{ins(f, [x])}  %v = call {f.ty} @f({f.ty} %a)\n  %r = bitcast {f.ty} %v to {iw}\n"
    return case(main(body, iw, fn), POISON if m >> class_bit(v, f) & 1 else x)


@rule("fast-math-flags")
def fast_math_poison(r):
    """`nnan`/`ninf`: a NaN/infinite operand or result is poison, in every format, on every
    instruction that takes the flags."""
    f, flag = r.choice(FMTS), r.choice(("nnan", "ninf", "nsz"))
    x = value(r, f, 0.8)
    v = decode(x, f)
    bad = is_nan if flag == "nnan" else is_inf if flag == "ninf" else lambda _: False
    k = r.randrange(5)
    iw, head = f"i{f.width}", ins(f, [x])
    if k == 0:
        op = f"  %v = select {flag} i1 true, {f.ty} %a, {f.ty} %a\n"
    elif k == 1:
        op = f"  %v = fneg {flag} {f.ty} %a\n"
    elif k == 2:
        op = f"  %c = fcmp {flag} uno {f.ty} %a, %a\n  %r = zext i1 %c to i32\n"
        return case(main(head + op, "i32"), POISON if bad(v) else int(is_nan(v)))
    elif k == 3:
        op = f"  %v = call {flag} {f.ty} @f({f.ty} %a)\n"
    else:
        op = f"  %v = fadd {flag} {f.ty} %a, %a\n"
    fn = f"define {f.ty} @f({f.ty} %x) {{\n  ret {f.ty} %x\n}}\n"
    top = r.randrange(f.width)  # any use of a poison value will do
    isbad = bad(v)
    if k == 4 and flag == "ninf" and not is_nan(v) and not is_inf(v):
        isbad = v[1] >= pow2(f.bias)  # doubling is exact unless it overflows
    body = f"{head}{op}  %i = bitcast {f.ty} %v to {iw}\n  %s = lshr {iw} %i, {top}\n  %t = and {iw} %s, 0\n  %r = trunc {iw} %t to i8\n"
    return case(main(body, "i8", fn), POISON if isbad else 0)
