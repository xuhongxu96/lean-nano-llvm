"""Integer intrinsics: every one is a function on mathematical integers in LangRef."""

from __future__ import annotations

from .core import POISON, UB, WIDTHS, call, case, interesting, main, mask, rule, s, u, vec, vty


def run_elementwise(r, name, w, arity, model, extra=(), widths=None, res_w=None):
    """A scalar call, or a vector call of which one random lane is returned. Poison in a lane of
    an operand makes that lane of the result poison and no other. `model` maps the operands of a
    lane to its set of allowed outcomes."""
    ty, rw = f"i{w}", res_w or w
    n = r.choice((0, 0, 2, 3, 4))
    lanes = [[interesting(r, w) for _ in range(arity)] for _ in range(n or 1)]
    if r.random() < 0.15:
        r.choice(lanes)[r.randrange(arity)] = POISON
    outs = [{POISON} if POISON in l else set(model(*l)) for l in lanes]
    if any(UB in o for o in outs):  # UB in any lane is UB of the program
        n, lanes, outs = 0, [next(l for l, o in zip(lanes, outs) if UB in o)], [{UB}]
    k = r.randrange(n or 1)
    if n == 0:
        decl, c = call(f"i{rw}", f"{name}.i{w}", [(ty, l) for l in lanes[0]] + list(extra))
        body = f"  %r = {c}\n"
    else:
        cols = [vec(ty, [l[a] for l in lanes]) for a in range(arity)]
        decl, c = call(vty(n, f"i{rw}"), f"{name}.v{n}i{w}", [(vty(n, ty), v) for v in cols] + list(extra))
        body = f"  %v = {c}\n  %r = extractelement {vty(n, f'i{rw}')} %v, i32 {k}\n"
    ds = len(outs[k])
    return case(main(body, f"i{rw}", decl), *outs[k], seeds=12 if ds > 1 else 1, reach=min(ds, 2))


def clamp(x, w, signed):
    lo, hi = (-(1 << (w - 1)), mask(w - 1) if w > 1 else 0) if signed else (0, mask(w))
    return u(max(lo, min(hi, x)), w)


def fits(x, w, signed):
    return s(x, w) == x if signed else u(x, w) == x


def val(x, w, signed):
    return s(x, w) if signed else x


def rev(x, w):
    return int(f"{x:0{w}b}"[::-1], 2)


@rule("llvm-abs-intrinsic", "llvm.abs")
def int_abs(r):
    w, f = r.choice(WIDTHS), r.randrange(2)
    lo = 1 << (w - 1)
    return run_elementwise(r, "llvm.abs", w, 1, lambda a: {POISON if f and a == lo else u(abs(s(a, w)), w)},
                           [("i1", f)])


@rule("llvm-ctlz-intrinsic", "llvm.ctlz", "llvm.cttz", "llvm.ctpop", "llvm.bitreverse")
def int_bits(r):
    w, f = r.choice(WIDTHS[2:]), r.randrange(2)
    name, model, flag = r.choice([
        ("ctlz", lambda a: w - a.bit_length(), True),
        ("cttz", lambda a: (a & -a).bit_length() - 1 if a else w, True),
        ("ctpop", lambda a: a.bit_count(), False),
        ("bitreverse", lambda a: rev(a, w), False)])
    return run_elementwise(r, f"llvm.{name}", w, 1,
                           lambda a: {POISON if flag and f and a == 0 else u(model(a), w)},
                           [("i1", f)] if flag else [])


@rule("llvm-bswap-intrinsics", "llvm.bswap")
def int_bswap(r):
    w = r.choice((16, 32, 48, 64, 128))
    return run_elementwise(r, "llvm.bswap", w, 1,
                           lambda a: {int.from_bytes(a.to_bytes(w // 8, "little"), "big")})


@rule("llvm-fshl-intrinsic", "llvm.fshl", "llvm.fshr")
def int_funnel(r):
    w, d = r.choice(WIDTHS), r.choice("lr")

    def f(a, b, c):
        c %= w
        x = a << w | b
        return {u(x << c >> w, w) if d == "l" else u(x >> c, w)}

    return run_elementwise(r, f"llvm.fsh{d}", w, 3, f)


@rule("saturation-arithmetic-intrinsics", "llvm.sadd.sat", "llvm.uadd.sat", "llvm.ssub.sat",
      "llvm.usub.sat", "llvm.sshl.sat", "llvm.ushl.sat")
def int_saturating(r):
    w, sg, op = r.choice(WIDTHS), r.random() < 0.5, r.choice(("add", "sub", "shl"))

    def f(a, b):
        if op == "shl" and b >= w:
            return {POISON}
        x, y = val(a, w, sg), val(b, w, sg)
        return {clamp(x + y if op == "add" else x - y if op == "sub" else x << b, w, sg)}

    return run_elementwise(r, f"llvm.{'su'[not sg]}{op}.sat", w, 2, f)


@rule("arithmetic-with-overflow-intrinsics", *(f"llvm.{a}{o}.with.overflow" for a in "su" for o in ("add", "sub", "mul")))
def int_overflow(r):
    w, sg, op = r.choice(WIDTHS), r.random() < 0.5, r.choice(("add", "sub", "mul"))
    a, b = interesting(r, w), interesting(r, w)
    x, y = val(a, w, sg), val(b, w, sg)
    z = {"add": x + y, "sub": x - y, "mul": x * y}[op]
    decl, c = call(f"{{ i{w}, i1 }}", f"llvm.{'su'[not sg]}{op}.with.overflow.i{w}", [(f"i{w}", a), (f"i{w}", b)])
    k = r.randrange(2)
    ty = ("i1" if k else f"i{w}")
    return case(main(f"  %s = {c}\n  %r = extractvalue {{ i{w}, i1 }} %s, {k}\n", ty, decl),
                int(not fits(z, w, sg)) if k else u(z, w))


@rule("standard-c-c-library-intrinsics", "llvm.smax", "llvm.smin", "llvm.umax", "llvm.umin")
def int_minmax(r):
    w, sg, op = r.choice(WIDTHS), r.random() < 0.5, r.choice((max, min))
    return run_elementwise(r, f"llvm.{'su'[not sg]}{op.__name__}", w, 2,
                           lambda a, b: {op(a, b, key=lambda x: val(x, w, sg))})


@rule("llvm-scmp-intrinsic", "llvm.scmp", "llvm.ucmp")
def int_cmp3(r):
    w, sg, rw = r.choice(WIDTHS), r.random() < 0.5, r.choice((2, 3, 8, 32))
    a, b = interesting(r, w), interesting(r, w)
    if r.random() < 0.2:
        b = a
    x, y = val(a, w, sg), val(b, w, sg)
    decl, c = call(f"i{rw}", f"llvm.{'su'[not sg]}cmp.i{rw}.i{w}", [(f"i{w}", a), (f"i{w}", b)])
    return case(main(f"  %r = {c}\n", f"i{rw}", decl), u((x > y) - (x < y), rw))


@rule("fixed-point-arithmetic-intrinsics",
      *(f"llvm.{a}{o}.fix{t}" for a in "su" for o in ("mul", "div") for t in ("", ".sat")))
def int_fixed_point(r):
    """The rounding direction is unspecified: both neighbours of an inexact result are allowed."""
    w, sg, op, sat = r.choice(WIDTHS[2:]), r.random() < 0.5, r.choice(("mul", "div")), r.random() < 0.5
    sc = r.randrange(w if sg else w + 1)
    if op == "div":
        sc = min(sc, w - 1)

    def f(a, b):
        x, y = val(a, w, sg), val(b, w, sg)
        if op == "mul":
            num, den = x * y, 1 << sc
        else:
            if y == 0:
                return {UB}
            num, den = x << sc, y
        cands = {num // den, -(-num // den)}
        if sat:
            return {clamp(c, w, sg) for c in cands}
        ok = {fits(c, w, sg) for c in cands}
        # one neighbour fits and the other does not: LangRef does not say which decides
        return {UB} if ok == {False} else {u(c, w) for c in cands} if ok == {True} else {UB, *(u(c, w) for c in cands if fits(c, w, sg))}

    c = run_elementwise(r, f"llvm.{'su'[not sg]}{op}.fix{'.sat' * sat}", w, 2, f, [("i32", sc)])
    if UB in c.allowed and len(c.allowed) > 1:
        c.reach = 1
    return c


@rule("llvm-clmul-intrinsic", "llvm.clmul", "llvm.pdep", "llvm.pext")
def int_bit_products(r):
    w, op = r.choice(WIDTHS), r.choice(("clmul", "pdep", "pext"))

    def f(a, b):
        ps = [i for i in range(w) if b >> i & 1]
        if op == "clmul":
            z = 0
            for p in ps:
                z ^= a << p
            return {u(z, w)}
        if op == "pdep":
            return {sum((a >> i & 1) << p for i, p in enumerate(ps))}
        return {sum((a >> p & 1) << i for i, p in enumerate(ps))}

    return run_elementwise(r, f"llvm.{op}", w, 2, f)


@rule("vector-reduction-intrinsics", *(f"llvm.vector.reduce.{o}" for o in
      ("add", "mul", "and", "or", "xor", "smax", "smin", "umax", "umin")))
def int_reduce(r):
    w, n = r.choice(WIDTHS), r.choice((1, 2, 3, 4, 7))
    ops = {"add": lambda a, b: a + b, "mul": lambda a, b: a * b, "and": lambda a, b: a & b,
           "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b, "umax": max, "umin": min,
           "smax": lambda a, b: max(a, b, key=lambda x: s(x, w)),
           "smin": lambda a, b: min(a, b, key=lambda x: s(x, w))}
    op = r.choice(sorted(ops))
    xs = [interesting(r, w) for _ in range(n)]
    out = xs[0]
    for x in xs[1:]:
        out = u(ops[op](out, x), w)
    if r.random() < 0.1:
        xs[r.randrange(n)] = out = POISON
    decl, c = call(f"i{w}", f"llvm.vector.reduce.{op}.v{n}i{w}", [(vty(n, f"i{w}"), vec(f"i{w}", xs))])
    return case(main(f"  %r = {c}\n", f"i{w}", decl), out)


@rule("llvm-is-constant-intrinsic", "llvm.is.constant")
def is_constant(r):
    """True for a manifest constant, whatever its type; the choice for other values is free."""
    w = r.choice(WIDTHS)
    ty, v = r.choice([(f"i{w}", interesting(r, w)), ("float", "1.0"), ("ptr", "null"), ("<2 x i8>", "<i8 1, i8 2>")])
    sfx = {"float": "f32", "ptr": "p0", "<2 x i8>": "v2i8"}.get(ty, ty)
    decl, c = call("i1", f"llvm.is.constant.{sfx}", [(ty, v)])
    return case(main(f"  %r = {c}\n", "i1", decl), 1, seeds=6)


@rule("llvm-expect-intrinsic", "llvm.expect", "llvm.ssa.copy")
def passes_operand(r):
    """Intrinsics that return their first operand, poison included."""
    w = r.choice(WIDTHS)
    v = POISON if r.random() < 0.2 else interesting(r, w)
    name, extra = r.choice([(f"llvm.expect.i{w}", [(f"i{w}", interesting(r, w))]), (f"llvm.ssa.copy.i{w}", []),
                            (f"llvm.expect.with.probability.i{w}", [(f"i{w}", interesting(r, w)), ("double", "0.5")])])
    decl, c = call(f"i{w}", name, [(f"i{w}", v)] + extra)
    return case(main(f"  %r = {c}\n", f"i{w}", decl), v)
