"""Floating-point intrinsics, on exact rationals.

A value is `("nan", quiet)`, `("inf", sign)` or `(sign, Fraction)`; `sign` is 0 or 1. Results that
are NaN are compared as "some NaN": the payload is the subject of the llubi comparison.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction

from .core import POISON, call, case, main, mask, rule, s, u, vec, vty


@dataclass(frozen=True)
class Fmt:
    ty: str
    sfx: str
    ebits: int
    sbits: int  # stored fraction bits
    kind: str = "ieee"  # or `x87` (explicit integer bit), `pair` (double-double)

    @property
    def width(self):
        return {"ieee": 1 + self.ebits + self.sbits, "x87": 80, "pair": 128}[self.kind]

    @property
    def bias(self):
        return (1 << (self.ebits - 1)) - 1


HALF = Fmt("half", "f16", 5, 10)
BFLOAT = Fmt("bfloat", "bf16", 8, 7)
FLOAT = Fmt("float", "f32", 8, 23)
DOUBLE = Fmt("double", "f64", 11, 52)
QUAD = Fmt("fp128", "f128", 15, 112)
X87 = Fmt("x86_fp80", "f80", 15, 63, "x87")
PPC = Fmt("ppc_fp128", "ppcf128", 11, 52, "pair")
FMTS = (HALF, BFLOAT, FLOAT, DOUBLE, QUAD, X87, PPC)

NAN = ("nan", True)


def is_nan(v):
    return v[0] == "nan"


def is_inf(v):
    return v[0] == "inf"


def finite(v):
    return not is_nan(v) and not is_inf(v)


def num(v):
    """The signed rational of a finite value."""
    return -v[1] if v[0] else v[1]


def pow2(e):
    return Fraction(1 << e) if e >= 0 else Fraction(1, 1 << -e)


def rne(q: Fraction) -> int:
    return round(q)  # Python rounds ties to even


def encode(v, f: Fmt) -> int:
    """Bits of `v` rounded to `f` (to nearest, ties to even)."""
    if f.kind == "pair":
        if not finite(v):
            return encode(v, DOUBLE)
        hi = encode(v, DOUBLE)
        h = decode(hi, DOUBLE)
        if not finite(h):
            return hi
        rest = num(v) - num(h)
        return hi | (encode((int(rest < 0), abs(rest)), DOUBLE) << 64 if rest else 0)
    emax, top = (1 << f.ebits) - 1, f.ebits + f.sbits + (f.kind == "x87")
    intbit = 1 << 63 if f.kind == "x87" else 0

    def pack(sign, e, frac):
        return sign << top | e << (top - f.ebits) | (intbit if e else 0) | frac

    if is_nan(v):
        return pack(0, emax, 1 << (f.sbits - 1) if v[1] else 1)
    if is_inf(v):
        return pack(v[1], emax, 0)
    sign, q = v
    if q == 0:
        return pack(sign, 0, 0)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    e -= q < pow2(e)
    e = max(e, 1 - f.bias)
    m = rne(q / pow2(e - f.sbits))
    if m >> (f.sbits + 1):
        m, e = m >> 1, e + 1
    if e > f.bias:
        return pack(sign, emax, 0)
    normal = m >> f.sbits
    return pack(sign, e + f.bias if normal else 0, m & mask(f.sbits))


def decode(b: int, f: Fmt):
    if f.kind == "pair":
        h, l = decode(b & mask(64), DOUBLE), decode(b >> 64, DOUBLE)
        if not finite(h) or num(h) == 0:
            return h
        x = num(h) + num(l)
        return (int(x < 0), abs(x))
    if f.kind == "x87":
        b = (b >> 64) << 63 | b & mask(63)
    e, m = b >> f.sbits & mask(f.ebits), b & mask(f.sbits)
    sign = b >> (f.ebits + f.sbits)
    if e == mask(f.ebits):
        return ("nan", bool(m >> (f.sbits - 1))) if m else ("inf", sign)
    return (sign, Fraction(m if e == 0 else m | 1 << f.sbits) * pow2(max(e, 1) - f.bias - f.sbits))


def rounded(v, f):
    return decode(encode(v, f), f)


def value(r, f: Fmt, special=0.5):
    """Bits of an interesting value of `f`."""
    if f.kind == "pair":
        # double pairs in canonical form: `hi` is the sum rounded to double
        k = r.randrange(4)
        if k:
            hi = value(r, DOUBLE, special)
            v = decode(hi, DOUBLE)
            # subnormal pairs have their own classification rules in LLVM; LangRef has none
            return hi if not finite(v) or v[1] == 0 or v[1] >= pow2(-900) else encode((0, Fraction(1)), DOUBLE)
        x = r.choice((-1, 1)) * (pow2(r.randrange(54, 70)) + r.choice((-1, 1)) * Fraction(r.randrange(1, 8), 4))
        return encode((int(x < 0), abs(x)), f)
    if r.random() < special:
        sign = r.randrange(2)
        tiny = pow2(1 - f.bias - f.sbits)
        return encode(r.choice((("nan", True), ("nan", False), ("inf", sign), (sign, Fraction(0)), (sign, tiny),
                                (sign, tiny * 5), (sign, pow2(1 - f.bias)), (sign, (2 - pow2(-f.sbits)) * pow2(f.bias)))), f)
    q = Fraction(r.randrange(1, 1 << r.randrange(1, 12)), 1 << r.randrange(0, 6))
    if r.random() < 0.2:
        q *= pow2(r.randrange(0, min(f.bias, 70) - 11)) if f.bias > 20 else 1
    return encode((r.randrange(2), q), f)


# --- IR -------------------------------------------------------------------------------------


def ins(f: Fmt, xs, names="abcdefgh"):
    return "".join(f"  %{n} = bitcast i{f.width} {x} to {f.ty}\n" for n, x in zip(names, xs))


def out(f: Fmt) -> str:
    """`%r`: the bits of `%v`, all ones for a NaN."""
    w = f.width
    return (f"  %nan = fcmp uno {f.ty} %v, %v\n  %bits = bitcast {f.ty} %v to i{w}\n"
            f"  %r = select i1 %nan, i{w} -1, i{w} %bits\n")


def res(v, f: Fmt) -> int:
    return mask(f.width) if is_nan(v) else encode(v, f)


def fcase(r, f, name, xs, outs, *extra, flags=""):
    """A call on `xs` whose result should be one of `outs`; sometimes with `nnan` or `ninf`, under
    which a NaN (infinite) operand or result is poison."""
    if r.random() < 0.15:
        flag, bad = r.choice((("nnan", is_nan), ("ninf", is_inf)))
        flags = f"{flags} {flag}".strip()
        any_bad = any(bad(decode(x, f)) for x in xs)
        outs = {POISON if any_bad or v == POISON or bad(rounded(v, f)) else v for v in outs}
    decl, c = call(f.ty, name, [(f.ty, f"%{n}") for n, _ in zip("abcdefgh", xs)] + list(extra), flags)
    outs = {v if v == POISON else res(v, f) for v in outs}
    n = len(outs)
    return case(main(f"{ins(f, xs)}  %v = {c}\n{out(f)}", f"i{f.width}", decl), *outs,
                seeds=16 if n > 1 else 1, reach=min(n, 2))


def class_bit(v, f: Fmt) -> int:
    """The bit of `v`'s class in the masks of `llvm.is.fpclass` and `nofpclass`."""
    if is_nan(v):
        return int(v[1])
    if is_inf(v):
        return 2 if v[1] else 9
    k = 0 if v[1] == 0 else 1 if v[1] < pow2(1 - f.bias) else 2
    return 5 - k if v[0] else 6 + k


# --- rules ----------------------------------------------------------------------------------


@rule("llvm-is-fpclass-intrinsic", "llvm.is.fpclass", weight=2)
def fp_class(r):
    f = r.choice(FMTS)
    x, m = value(r, f, 0.8), r.choice((r.randrange(1024), 1 << r.randrange(10), 0x108, 3))
    bit = class_bit(decode(x, f), f)
    decl, c = call("i1", f"llvm.is.fpclass.{f.sfx}", [(f.ty, "%a"), ("i32", m)])
    return case(main(f"{ins(f, [x])}  %r = {c}\n", "i1", decl), m >> bit & 1)


def pick(lt, a, b, prefer_max, nsz):
    """Lesser/greater of two numbers, -0.0 below +0.0; either zero with `nsz`."""
    if a[:1] != b[:1] and finite(a) and finite(b) and a[1] == b[1] == 0 and nsz:
        return {a, b}
    return {b if lt(a, b) == prefer_max else a}


def key(v):
    return (v[1] and -math.inf or math.inf, 0) if is_inf(v) else (num(v), -v[0])


def minmax(kind, a, b, nsz):
    """The set of results of `llvm.{min,max}{num,imum,imumnum}`."""
    mx, k = kind.startswith("max"), kind[3:]
    if k == "imum":
        if is_nan(a) or is_nan(b):
            return {NAN}
    elif is_nan(a) or is_nan(b):
        quiet = {NAN} if is_nan(a) and is_nan(b) else {b if is_nan(a) else a}
        signalling = ("nan", False) in (a, b)
        return quiet | {NAN} if k == "num" and signalling else quiet
    return pick(lambda x, y: key(x) < key(y), a, b, mx, nsz)


KINDS = ("minnum", "maxnum", "minimum", "maximum", "minimumnum", "maximumnum")


@rule("llvm-minnum-intrinsic", *(f"llvm.{k}" for k in KINDS), weight=3)
def fp_minmax(r):
    f, k, nsz = r.choice(FMTS), r.choice(KINDS), r.random() < 0.3
    x, y = value(r, f, 0.7), value(r, f, 0.7)
    if nsz and r.random() < 0.5:
        x, y = encode((0, Fraction(0)), f), encode((1, Fraction(0)), f)
    return fcase(r, f, f"llvm.{k}.{f.sfx}", [x, y], minmax(k, decode(x, f), decode(y, f), nsz), flags="nsz" * nsz)


def orders(vs, op):
    """All results of combining `vs` in any order and grouping."""
    memo = {}

    def go(idx):
        if len(idx) == 1:
            return {vs[idx[0]]}
        if idx not in memo:
            acc = set()
            for k in range(1, len(idx) // 2 + 1):
                for left in itertools.combinations(idx, k):
                    right = tuple(i for i in idx if i not in left)
                    for a in go(left):
                        for b in go(right):
                            acc |= op(a, b)
            memo[idx] = acc
        return memo[idx]

    return go(tuple(range(len(vs))))


def reduction(r, f, name, start, xs, outs, flags=""):
    n = len(xs)
    vt = vty(n, f.ty)
    iv = vty(n, f"i{f.width}")
    args = [(f.ty, "%a")] * (start is not None) + [(vt, "%xs")]
    decl, c = call(f.ty, f"{name}.v{n}{f.sfx}", args, flags)
    body = ins(f, [start]) if start is not None else ""
    outs = {res(v, f) for v in outs}
    return case(main(f"{body}  %xs = bitcast {iv} {vec(f'i{f.width}', xs)} to {vt}\n  %v = {c}\n{out(f)}", f"i{f.width}", decl),
                *outs, seeds=24 if len(outs) > 1 else 1, reach=min(len(outs), 2))


@rule("llvm-vector-reduce-fmax-intrinsic", *(f"llvm.vector.reduce.f{k}" for k in
      ("min", "max", "minimum", "maximum", "minimumnum", "maximumnum")))
def fp_reduce_minmax(r):
    f, k, n = r.choice((HALF, FLOAT, DOUBLE, PPC)), r.choice(KINDS), r.choice((1, 2, 3, 4))
    xs = [value(r, f, 0.6) for _ in range(n)]
    vs = [decode(x, f) for x in xs]
    return reduction(r, f, "llvm.vector.reduce.f" + k.removesuffix("num" if k[3:] == "num" else ""), None, xs,
                     orders(vs, lambda a, b: minmax(k, a, b, False)))


def add(a, b, f):
    if is_nan(a) or is_nan(b) or (is_inf(a) and is_inf(b) and a != b):
        return NAN
    if is_inf(a) or is_inf(b):
        return a if is_inf(a) else b
    x = num(a) + num(b)
    return rounded((int(x < 0) if x else a[0] & b[0], abs(x)), f)


def mul(a, b, f):
    sg = lambda v: v[1] if is_inf(v) else v[0]
    if is_nan(a) or is_nan(b) or (is_inf(a) and finite(b) and b[1] == 0) or (is_inf(b) and finite(a) and a[1] == 0):
        return NAN
    if is_inf(a) or is_inf(b):
        return ("inf", sg(a) ^ sg(b))
    return rounded((a[0] ^ b[0], a[1] * b[1]), f)


@rule("llvm-vector-reduce-fadd-intrinsic", "llvm.vector.reduce.fadd", "llvm.vector.reduce.fmul")
def fp_reduce_arith(r):
    """Sequential without `reassoc`; with it, any order."""
    f, op, n, ra = r.choice((HALF, FLOAT, DOUBLE)), r.choice((add, mul)), r.choice((1, 2, 3, 4)), r.random() < 0.6
    if ra and r.random() < 0.8:  # values whose sums and products do round
        e = f.sbits + 2
        xs = [encode((r.randrange(2), r.choice((pow2(e if f is not HALF else 11), Fraction(1), Fraction(3), Fraction(5, 3)))), f)
              for _ in range(n + 1)]
    else:
        xs = [value(r, f, 0.2) for _ in range(n + 1)]
    vs = [decode(x, f) for x in xs]
    if ra:
        outs = orders(vs, lambda a, b: {op(a, b, f)})
    else:
        acc = vs[0]
        for v in vs[1:]:
            acc = op(acc, v, f)
        outs = {acc}
    # few orders can give the second result, so only ask for two when several outcomes exist
    c = reduction(r, f, f"llvm.vector.reduce.f{op.__name__}", xs[0], xs[1:], outs, "reassoc" * ra)
    c.reach = 2 if len(c.allowed) > 2 else 1
    return c


@rule("llvm-fmuladd-intrinsic", "llvm.fmuladd", "llvm.fma")
def fp_fma(r):
    f, ma = r.choice((HALF, BFLOAT, FLOAT, DOUBLE, QUAD, X87)), r.random() < 0.6
    if r.random() < 0.6:  # (1 + a ulp)^2 - 1 rounds differently when fused
        q = 1 + r.randrange(1, 4) * pow2(-f.sbits)
        xs = [encode((0, q), f), encode((0, q), f), encode((1, Fraction(1)), f)]
    else:
        xs = [value(r, f, 0.3) for _ in range(3)]
    a, b, c = (decode(x, f) for x in xs)
    p = mul(a, b, f)
    if all(map(finite, (a, b, c))):
        z = num(a) * num(b) + num(c)
        exact_zero_sign = (a[0] ^ b[0]) & c[0]
        fused = rounded((int(z < 0) if z else exact_zero_sign, abs(z)), f)
    else:
        fused = add(p, c, f) if not finite(p) and not (finite(a) and finite(b)) else c if not is_nan(c) else NAN
        if finite(a) and finite(b) and is_inf(c):
            fused = c
    return fcase(r, f, f"llvm.{'fmuladd' if ma else 'fma'}.{f.sfx}", xs, {fused, add(p, c, f)} if ma else {fused})


def half_away(q):
    return math.floor(abs(q) + Fraction(1, 2)) * (1 if q >= 0 else -1)


ROUNDERS = {"ceil": math.ceil, "floor": math.floor, "trunc": int, "rint": rne, "nearbyint": rne,
            "roundeven": rne, "round": half_away}


@rule("llvm-ceil-intrinsic", *(f"llvm.{k}" for k in ROUNDERS))
def fp_round(r):
    f, k = r.choice(FMTS), r.choice(sorted(ROUNDERS))
    x = value(r, f, 0.25)
    v = decode(x, f)
    if finite(v):
        z = ROUNDERS[k](num(v))
        v = (v[0], Fraction(abs(z)))
    return fcase(r, f, f"llvm.{k}.{f.sfx}", [x], {v})


@rule("llvm-sqrt-intrinsic", "llvm.sqrt")
def fp_sqrt(r):
    f = r.choice(FMTS[:-1])
    x = value(r, f, 0.4)
    v = decode(x, f)
    if is_nan(v) or (is_inf(v) and v[1]) or (finite(v) and v[0] and v[1]):
        z = NAN
    elif is_inf(v) or v[1] == 0:
        z = v
    else:
        # enough extra bits, and a sticky one, that rounding the truncated root is exact
        e = 2 * (f.sbits + f.bias + 8)
        n = (v[1] * pow2(2 * e)).__floor__()
        t = math.isqrt(n)
        z = (0, Fraction(2 * t + (t * t != n), 2) * pow2(-e))
    return fcase(r, f, f"llvm.sqrt.{f.sfx}", [x], {z})


@rule("llvm-fabs-intrinsic", "llvm.fabs", "llvm.copysign")
def fp_sign(r):
    """Sign operations change the sign and nothing else, for a NaN too. The sign of a double pair
    is that of the high double, and a pair is negated by negating both."""
    f, cp = r.choice(FMTS), r.random() < 0.5
    x, y = value(r, f), value(r, f)
    top = 1 << (63 if f.kind == "pair" else f.width - 1)
    both = top | top << 64 if f.kind == "pair" and x >> 64 else top
    want = y & top if cp else 0
    z = x if x & top == want else x ^ both
    args = [(f.ty, "%a")] + [(f.ty, "%b")] * cp
    decl, c = call(f.ty, f"llvm.{'copysign' if cp else 'fabs'}.{f.sfx}", args)
    w = f.width
    if f.kind == "pair" and not x >> 64:  # the sign of a zero low double is immaterial
        return case(main(f"{ins(f, [x, y])}  %v = {c}\n  %q = bitcast {f.ty} %v to i128\n  %r = trunc i128 %q to i64\n", "i64", decl), u(z, 64))
    return case(main(f"{ins(f, [x, y])}  %v = {c}\n  %r = bitcast {f.ty} %v to i{w}\n", f"i{w}", decl), z)


@rule("llvm-fptoui-sat-intrinsic", "llvm.fptoui.sat", "llvm.fptosi.sat")
def fp_to_int_sat(r):
    f, sg, w = r.choice(FMTS), r.random() < 0.5, r.choice((1, 3, 8, 16, 32, 64, 100))
    x = value(r, f)
    v = decode(x, f)
    lo, hi = (-(1 << (w - 1)), mask(w - 1)) if sg else (0, mask(w))
    z = 0 if is_nan(v) else (lo if v[1] else hi) if is_inf(v) else max(lo, min(hi, int(num(v))))
    decl, c = call(f"i{w}", f"llvm.fpto{'us'[sg]}i.sat.i{w}.{f.sfx}", [(f.ty, "%a")])
    return case(main(f"{ins(f, [x])}  %r = {c}\n", f"i{w}", decl), u(z, w))


@rule("llvm-lround-intrinsic", "llvm.lround", "llvm.llround", "llvm.lrint", "llvm.llrint")
def fp_lround(r):
    """An unrepresentable result is a nondeterministic value, not poison."""
    f, k, w = r.choice((HALF, FLOAT, DOUBLE)), r.choice(("lround", "llround", "lrint", "llrint")), r.choice((32, 64))
    x = value(r, f)
    v = decode(x, f)
    z = (half_away if "round" in k else rne)(num(v)) if finite(v) else 1 << 200
    decl, c = call(f"i{w}", f"llvm.{k}.i{w}.{f.sfx}", [(f.ty, "%a")])
    if s(z, w) == z:
        return case(main(f"{ins(f, [x])}  %r = {c}\n", f"i{w}", decl), u(z, w))
    top = f"  %v = {c}\n  %h = lshr i{w} %v, {w - 1}\n  %r = trunc i{w} %h to i1\n"
    return case(main(ins(f, [x]) + top, "i1", decl), 0, 1, seeds=24, reach=2)


@rule("llvm-ldexp-intrinsic", "llvm.ldexp", "llvm.frexp")
def fp_ldexp(r):
    f = r.choice(FMTS)
    x = value(r, f, 0.4)
    v = decode(x, f)
    if r.random() < 0.5:
        lim = f.bias + f.sbits + 3
        e = r.randrange(-lim, lim) if f.kind != "pair" else r.randrange(-60, 60)
        z = (v[0], v[1] * pow2(e)) if finite(v) else v
        return fcase(r, f, f"llvm.ldexp.{f.sfx}.i32", [x], {z}, ("i32", e))
    ret = f"{{ {f.ty}, i32 }}"
    decl, c = call(ret, f"llvm.frexp.{f.sfx}.i32", [(f.ty, "%a")])
    e = 0
    if finite(v) and v[1]:
        q = v[1]
        e = q.numerator.bit_length() - q.denominator.bit_length()
        e += q >= pow2(e)
        v = (v[0], q * pow2(-e))
    body = f"{ins(f, [x])}  %p = {c}\n"
    if finite(v) and r.random() < 0.5:  # the exponent of an infinity or NaN is unspecified
        return case(main(f"{body}  %r = extractvalue {ret} %p, 1\n", "i32", decl), u(e, 32))
    return case(main(f"{body}  %v = extractvalue {ret} %p, 0\n{out(f)}", f"i{f.width}", decl), res(v, f))


@rule("llvm-modf-intrinsic", "llvm.modf", "llvm.canonicalize")
def fp_split(r):
    """`modf` returns `(fraction, integral part)`, both with the operand's sign. `canonicalize`
    keeps the value under the default denormal mode."""
    f = r.choice(FMTS)
    x = value(r, f, 0.4)
    v = decode(x, f)
    if r.random() < 0.3:
        return fcase(r, f, f"llvm.canonicalize.{f.sfx}", [x], {v})
    k = r.randrange(2)
    if finite(v):
        whole = Fraction(math.floor(v[1]))
        v = (v[0], whole if k else v[1] - whole)
    elif is_inf(v) and k == 0:
        v = (v[1], Fraction(0))
    ret = f"{{ {f.ty}, {f.ty} }}"
    decl, c = call(ret, f"llvm.modf.{f.sfx}", [(f.ty, "%a")])
    return case(main(f"{ins(f, [x])}  %p = {c}\n  %v = extractvalue {ret} %p, {k}\n{out(f)}", f"i{f.width}", decl), res(v, f))
