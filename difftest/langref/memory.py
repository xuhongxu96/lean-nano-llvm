"""Memory intrinsics over one 64-byte global.

The global is aligned to its size, so an access at byte offset `d` (computed modulo the width of
the index type) stays inside it exactly if `d mod 2^idx < 64`, wherever the global was placed.
The index width, the address space and the byte order vary: a rule that ignores one of them would
otherwise only ever see the default layout, in which many mistakes are invisible.
"""

from __future__ import annotations

from .core import POISON, UB, call, case, interesting, main, mask, rule, s, u, vec, vty

SIZE = 64


class Mem:
    def __init__(self, r):
        self.r = r
        self.asp = r.choice((0, 0, 1, 3))
        self.idx = r.choice((8, 16, 32, 64))
        self.big = r.random() < 0.2
        self.bytes = [r.randrange(256) for _ in range(SIZE)]
        self.before = list(self.bytes)
        self.ptr = "ptr" + f" addrspace({self.asp})" * (self.asp > 0)
        self.layout = ("E" if self.big else "e") + f"-p{self.asp or ''}:64:64:64:{self.idx}"
        init = "".join(f"\\{b:02X}" for b in self.bytes)
        kind = f"addrspace({self.asp}) global" if self.asp else "global"
        self.decls = [f'@g = {kind} [{SIZE} x i8] c"{init}", align {SIZE}\n']
        self.body = ""
        self.ub = False

    def at(self, d, n):
        """The offset of an `n`-byte access, or `None` (out of bounds, UB)."""
        d %= 1 << self.idx
        if d + n <= SIZE:
            return d
        self.ub = True
        return None

    def order(self, bs):
        return bs[::-1] if self.big else bs

    def load(self, d, n):
        o = self.at(d, n)
        return None if o is None else int.from_bytes(bytes(self.order(self.bytes[o:o + n])), "little")

    def store(self, d, n, v):
        o = self.at(d, n)
        if o is not None:
            self.bytes[o:o + n] = self.order([v >> 8 * i & 255 for i in range(n)])

    def gep(self, name, d):
        self.body += f"  {name} = getelementptr i8, {self.ptr} @g, i{self.idx} {s(d, self.idx)}\n"
        return name

    def geps(self, name, ds):
        n = len(ds)
        off = vec(f"i{self.idx}", [s(d, self.idx) for d in ds])
        self.body += f"  {name} = getelementptr i8, {self.ptr} @g, {vty(n, f'i{self.idx}')} {off}\n"
        return name

    def call(self, ret, name, args):
        d, c = call(ret, name, args)
        self.decls.append(d)
        self.body += f"  {'%v = ' if ret != 'void' else ''}{c}\n"

    def done(self, ret, *outs, **kw):
        return case(main(self.body, ret, *self.decls, layout=self.layout), *([UB] if self.ub else outs), **kw)

    def done_store(self):
        """Return eight bytes of the buffer, usually around one that should have changed."""
        d = self.r.randrange(SIZE - 7)
        changed = [i for i, (a, b) in enumerate(zip(self.before, self.bytes)) if a != b]
        if changed and self.r.random() < 0.8:
            d = max(0, min(SIZE - 8, self.r.choice(changed) - self.r.randrange(8)))
        ty = "i64"
        self.body += (f"  %q = getelementptr i8, {self.ptr} @g, i{self.idx} {d}\n"
                      f"  %r = load {ty}, {self.ptr} %q, align 1\n")
        ub, self.ub = self.ub, False
        v = self.load(d, 8)
        self.ub = ub
        return self.done(ty, v)


def lanes(r, m: Mem):
    """`(lanes, bytes per element, mask, base offset, stride-free positions)`."""
    n, w = r.choice((1, 2, 4, 8)), r.choice((1, 2, 4, 8))
    k = r.randrange(4)
    bits = [int(k == 0 or r.random() < 0.6) for _ in range(n)]
    base = w * r.randrange(max(1, SIZE // w - n + 1)) if r.random() < 0.85 else SIZE - w * r.randrange(0, n + 1)
    return n, w, bits, max(0, base)


def evl(r, n):
    return n + 1 if r.random() < 0.05 else r.randrange(n + 1) if r.random() < 0.6 else n


def offsets(r, m, n, w, bits, base):
    """Element offsets of a gather or scatter: anywhere, repeated and descending ones included.
    An inactive lane may point outside the object."""
    out = [w * r.randrange(SIZE // w) for _ in range(n)]
    for i in range(n):
        if r.random() < (0.02 if bits[i] else 0.3):
            out[i] = SIZE + w
    return out


@rule("llvm-masked-load-intrinsics", "llvm.masked.load", "llvm.masked.expandload", "llvm.masked.gather",
      "llvm.vp.load", "llvm.vp.gather")
def mem_vector_load(r):
    m = Mem(r)
    n, w, bits, base = lanes(r, m)
    kind = r.choice(("masked.load", "masked.expandload", "masked.gather", "vp.load", "vp.gather"))
    vp, e = kind[:2] == "vp", evl(r, n)
    on = [bool(b) and (not vp or i < e) for i, b in enumerate(bits)]
    if "gather" in kind:
        ds = offsets(r, m, n, w, on, base)
        ptr = (f"{vty(n, m.ptr)} align {w}", m.geps("%p", ds))
        sfx = f"v{n}i{8 * w}.v{n}p{m.asp}"
    else:
        ds, k = [], 0
        for i in range(n):
            ds.append(base + w * (k if "expand" in kind else i))
            k += on[i]
        ptr = (f"{m.ptr} align {w}", m.gep("%p", base))
        sfx = f"v{n}i{8 * w}.p{m.asp}"
    ty = vty(n, f"i{8 * w}")
    pas = [POISON if r.random() < 0.1 else r.randrange(1 << 8 * w) for _ in range(n)]
    outs = [m.load(d, w) if o else POISON if vp else p for d, o, p in zip(ds, on, pas)]
    if vp and e > n:
        m.ub = True
    last = ("i32", e) if vp else (ty, vec(f"i{8 * w}", pas))
    m.call(ty, f"llvm.{kind}.{sfx}", [ptr, (vty(n, "i1"), vec("i1", bits)), last])
    k = r.randrange(n)
    m.body += f"  %r = extractelement {ty} %v, i32 {k}\n"
    return m.done(f"i{8 * w}", outs[k])


@rule("llvm-masked-store-intrinsics", "llvm.masked.store", "llvm.masked.compressstore", "llvm.masked.scatter",
      "llvm.vp.store", "llvm.vp.scatter")
def mem_vector_store(r):
    """Overlapping scatter lanes are written in lane order."""
    m = Mem(r)
    n, w, bits, base = lanes(r, m)
    kind = r.choice(("masked.store", "masked.compressstore", "masked.scatter", "vp.store", "vp.scatter"))
    vp, e = kind[:2] == "vp", evl(r, n)
    on = [bool(b) and (not vp or i < e) for i, b in enumerate(bits)]
    if "scatter" in kind:
        ds = offsets(r, m, n, w, on, base)
        ptr = (f"{vty(n, m.ptr)} align {w}", m.geps("%p", ds))
        sfx = f"v{n}i{8 * w}.v{n}p{m.asp}"
    else:
        ds, k = [], 0
        for i in range(n):
            ds.append(base + w * (k if "compress" in kind else i))
            k += on[i]
        ptr = (f"{m.ptr} align {w}", m.gep("%p", base))
        sfx = f"v{n}i{8 * w}.p{m.asp}"
    ty, xs = vty(n, f"i{8 * w}"), [r.randrange(1 << 8 * w) for _ in range(n)]
    m.call("void", f"llvm.{kind}.{sfx}", [(ty, vec(f"i{8 * w}", xs)), ptr, (vty(n, "i1"), vec("i1", bits))] + [("i32", e)] * vp)
    if vp and e > n:
        m.ub = True
    for d, o, x in zip(ds, on, xs):
        if o:
            m.store(d, w, x)
    return m.done_store()


def stride(r, m, w):
    """A stride whose low `idx` bits are small, in a type narrower or wider than the index type."""
    sw = r.choice((8, 16, 32, 64))
    st = w * r.choice((-2, -1, 0, 1, 1, 2, 3))
    if sw > m.idx and r.random() < 0.7:
        st += r.choice((-1, 1, 2)) << m.idx
    return sw, s(st, sw)


@rule("llvm-experimental-vp-strided-load-intrinsic", "llvm.experimental.vp.strided.load",
      "llvm.experimental.vp.strided.store")
def mem_strided(r):
    """`ptr + i * stride`, the stride sign-extended or truncated to the index type."""
    m = Mem(r)
    n, w, bits, _ = lanes(r, m)
    sw, st = stride(r, m, w)
    e, ty, iv = evl(r, n), vty(n, f"i{8 * w}"), (vty(n, "i1"), vec("i1", bits))
    base = w * r.randrange(SIZE // w)
    ptr = (f"{m.ptr} align {w}", m.gep("%p", base))
    on = [bool(b) and i < e for i, b in enumerate(bits)]
    m.ub = e > n
    sfx = f"v{n}i{8 * w}.p{m.asp}.i{sw}"
    if r.random() < 0.5:
        outs = [m.load(base + i * st, w) if o else POISON for i, o in enumerate(on)]
        m.call(ty, f"llvm.experimental.vp.strided.load.{sfx}", [ptr, (f"i{sw}", st), iv, ("i32", e)])
        k = r.randrange(n)
        m.body += f"  %r = extractelement {ty} %v, i32 {k}\n"
        return m.done(f"i{8 * w}", outs[k])
    xs = [r.randrange(1 << 8 * w) for _ in range(n)]
    m.call("void", f"llvm.experimental.vp.strided.store.{sfx}", [(ty, vec(f"i{8 * w}", xs)), ptr, (f"i{sw}", st), iv, ("i32", e)])
    for i, o in enumerate(on):
        if o:
            m.store(base + i * st, w, xs[i])
    return m.done_store()


@rule("llvm-matrix-column-major-store-intrinsic", "llvm.matrix.column.major.store")
def mem_matrix_store(r):
    """Column `c` starts at `ptr + c * stride` elements, computed in the index type."""
    m = Mem(r)
    rows, cols, w = r.randrange(1, 4), r.randrange(1, 5), r.choice((1, 2, 4))
    sw = r.choice((8, 16, 32, 64))
    st = rows + r.randrange(3)
    if sw > m.idx and r.random() < 0.6:  # a large stride that comes back to the buffer
        st = (r.randrange(1, 3) << m.idx) // w + r.choice((-3, -2, 0, 1, 2)) * rows
    if not rows <= st <= mask(sw - 1):
        st = rows
    base = w * r.randrange(SIZE // w)
    xs, ty = [r.randrange(1 << 8 * w) for _ in range(rows * cols)], vty(rows * cols, f"i{8 * w}")
    m.call("void", f"llvm.matrix.column.major.store.v{rows * cols}i{8 * w}.i{sw}",
           [(ty, vec(f"i{8 * w}", xs)), (f"{m.ptr} align {w}", m.gep("%p", base)), (f"i{sw}", st), ("i1", 0),
            ("i32", rows), ("i32", cols)])
    for i, x in enumerate(xs):
        m.store(base + (i // rows * st + i % rows) * w, w, x)
    return m.done_store()


@rule("llvm-experimental-vector-histogram-intrinsic", *(f"llvm.experimental.vector.histogram.{o}" for o in
      ("add", "uadd.sat", "umax", "umin")), weight=3)
def mem_histogram(r):
    """Buckets are addresses: lanes that reach one through different pointers still meet there."""
    m = Mem(r)
    n, w, op = r.choice((2, 4, 8)), r.choice((1, 2, 4, 8)), r.choice(("add", "uadd.sat", "umax", "umin"))
    bits, inc = [int(r.random() < 0.8) for _ in range(n)], interesting(r, 8 * w)
    ds = [w * r.randrange(min(3, SIZE // w)) for _ in range(n)]
    pt = vty(n, m.ptr)
    m.geps("%p", ds)
    if r.random() < 0.5:  # the same addresses, without the provenance of the original pointer
        iv, sel = vty(n, "i64"), vec("i1", [r.randrange(2) for _ in range(n)])
        m.body += (f"  %pi = ptrtoint {pt} %p to {iv}\n  %pj = inttoptr {iv} %pi to {pt}\n"
                   f"  %ps = select {vty(n, 'i1')} {sel}, {pt} %pj, {pt} %p\n")
        ptrs = "%ps"
    else:
        ptrs = "%p"
    m.call("void", f"llvm.experimental.vector.histogram.{op}.v{n}p{m.asp}.i{8 * w}",
           [(pt, ptrs), (f"i{8 * w}", inc), (vty(n, "i1"), vec("i1", bits))])
    for d in sorted({d for d, b in zip(ds, bits) if b}):
        k, x = sum(1 for e, b in zip(ds, bits) if b and e == d), m.load(d, w)
        z = {"add": x + k * inc, "uadd.sat": min(x + k * inc, mask(8 * w)), "umax": max(x, inc), "umin": min(x, inc)}[op]
        m.store(d, w, u(z, 8 * w))
    return m.done_store()


@rule("llvm-memcpy-intrinsic", "llvm.memcpy", "llvm.memmove", "llvm.memset")
def mem_transfer(r):
    """`memcpy` ranges are equal or disjoint; a zero length accesses nothing."""
    m = Mem(r)
    k, lw = r.choice(("memcpy", "memmove", "memset")), r.choice((16, 32, 64))
    n = 0 if r.random() < 0.15 else r.randrange(1, 40)
    a, b = (r.randrange(SIZE - n + 1 if r.random() < 0.9 else SIZE + 1) for _ in range(2))
    if r.random() < 0.15:
        b = a
    if n:
        m.at(a, n)
        if k != "memset":
            m.at(b, n)
            m.ub |= k == "memcpy" and a != b and a < b + n and b < a + n
    p = (m.ptr, m.gep("%p", a))
    if k == "memset":
        src, v = ("i8", r.randrange(256)), None
        v = src[1]
        name = f"llvm.memset.p{m.asp}.i{lw}"
    else:
        src, v = (m.ptr, m.gep("%s", b)), None
        name = f"llvm.{k}.p{m.asp}.p{m.asp}.i{lw}"
    m.call("void", name, [p, src, (f"i{lw}", n), ("i1", 0)])
    if not m.ub:
        m.bytes[a:a + n] = m.bytes[b:b + n] if v is None else [v] * n
    return m.done_store()


@rule("llvm-ptrmask-intrinsic", "llvm.ptrmask")
def ptrmask(r):
    """Address bits above the index type are not affected."""
    m = Mem(r)
    a, k = interesting(r, 64), interesting(r, m.idx)
    m.body = f"  %p = inttoptr i64 {a} to {m.ptr}\n"
    m.call(m.ptr, f"llvm.ptrmask.p{m.asp}.i{m.idx}", [(m.ptr, "%p"), (f"i{m.idx}", k)])
    m.body += f"  %r = ptrtoint {m.ptr} %v to i64\n"
    return m.done("i64", a & (k | mask(64) & ~mask(m.idx)))


@rule("llvm-objectsize-intrinsic", "llvm.objectsize", weight=2)
def objectsize(r):
    """The minimum is at most, the maximum at least the bytes left; a known null has none."""
    m = Mem(r)
    lo, unk, w = r.randrange(2), r.randrange(2), r.choice((32, 64))
    null = r.random() < 0.5
    d = r.randrange(SIZE + 1)
    ptr = "null" if null else m.gep("%p", d)
    m.call(f"i{w}", f"llvm.objectsize.i{w}.p{m.asp}", [(m.ptr, ptr), ("i1", lo), ("i1", unk), ("i1", r.randrange(2))])
    if null and (unk or m.asp):  # the size is unknown
        m.body += f"  %b = icmp eq i{w} %v, 0\n  %r = zext i1 %b to i32\n"
        return m.done("i32", 0, 1, seeds=4)
    size = 0 if null else SIZE - d
    op = "eq" if null else "ule" if lo else "uge"
    m.body += f"  %b = icmp {op} i{w} %v, {size}\n  %r = zext i1 %b to i32\n"
    return m.done("i32", 1, seeds=6)


@rule("llvm-stacksave-intrinsic", "llvm.stacksave", "llvm.stackrestore", "llvm.lifetime.start", "llvm.lifetime.end")
def mem_stack(r):
    """Objects allocated after the save are gone after the restore, earlier ones are not. Outside
    its lifetime, storing to a stack object is UB but loading from it gives poison."""
    x, alive, st = r.randrange(1 << 32), r.random() < 0.5, r.random() < 0.5
    last = f"  store i32 {x}, ptr %q\n  %r = add i32 {x}, 0\n" if st else "  %r = load i32, ptr %q\n"
    if r.random() < 0.5:
        body = (f"  %a = alloca i32\n  store i32 {x}, ptr %a\n  %s = call ptr @llvm.stacksave.p0()\n"
                f"  %b = alloca i32\n  store i32 {x}, ptr %b\n  call void @llvm.stackrestore.p0(ptr %s)\n"
                f"  %q = getelementptr i8, ptr {'%a' if alive else '%b'}, i64 0\n")
        decls = "declare ptr @llvm.stacksave.p0()\n", "declare void @llvm.stackrestore.p0(ptr)\n"
        # whether a popped object is "outside its lifetime" or deallocated is not said: store only
        if not alive and not st:
            last = f"  store i32 {x}, ptr %q\n  %r = add i32 {x}, 0\n"
        return case(main(body + last, "i32", *decls), x if alive else UB)
    body = (f"  %a = alloca i32\n  call void @llvm.lifetime.start.p0(ptr %a)\n  store i32 {x}, ptr %a\n"
            + "  call void @llvm.lifetime.end.p0(ptr %a)\n" * (not alive) + "  %q = getelementptr i8, ptr %a, i64 0\n")
    decls = "declare void @llvm.lifetime.start.p0(ptr)\n", "declare void @llvm.lifetime.end.p0(ptr)\n"
    return case(main(body + last, "i32", *decls), x if alive else UB if st else POISON)
