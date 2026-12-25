"""Rule registry, case representation and helpers to write IR."""

from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import Callable

POISON = "poison"
UB = "UB"
Outcome = "int | str"  # the bits of the integer `@main` returns, `POISON` or `UB`


@dataclass
class Case:
    """One program and everything LangRef allows it to do."""

    ir: str
    allowed: frozenset
    args: tuple[str, ...] = ()
    # Number of seeds to run. More than one only makes sense for a nondeterministic result.
    seeds: int = 1
    # How many distinct allowed outcomes the seeds must reach. A model of a nondeterministic
    # operation that always makes the same choice proves wrong refinements, so "every outcome is
    # allowed" alone is not enough.
    reach: int = 1


@dataclass
class Rule:
    name: str
    section: str
    covers: tuple[str, ...]
    gen: Callable[[random.Random], Case]
    weight: int = 1  # multiplies the number of cases, for rules with many corner cases


RULES: list[Rule] = []


def rule(section: str, *covers: str, weight: int = 1):
    """Register a generator. `section` is the LangRef section the model is written from, `covers`
    the intrinsics (base names, without type suffixes) that it exercises."""

    def deco(fn):
        RULES.append(Rule(fn.__name__, section, covers, fn, weight))
        return fn

    return deco


def case(ir: str, *allowed, **kw) -> Case:
    return Case(ir, frozenset(allowed), **kw)


# --- integers -------------------------------------------------------------------------------

WIDTHS = (1, 2, 3, 7, 8, 13, 16, 31, 32, 33, 64, 65, 128)


def mask(w: int) -> int:
    return (1 << w) - 1


def u(x: int, w: int) -> int:
    return x & mask(w)


def s(x: int, w: int) -> int:
    x &= mask(w)
    return x - (1 << w) if x >> (w - 1) else x


def interesting(r: random.Random, w: int) -> int:
    """A `w`-bit value, biased towards the boundaries."""
    m = mask(w)
    k = r.randrange(6)
    if k == 0:
        return r.choice((0, 1, m, m >> 1, (m >> 1) + 1)) & m
    if k == 1:
        return (1 << r.randrange(w)) & m
    if k == 2:
        return r.randrange(min(w + 2, m + 1)) & m
    if k == 3:
        return u(-r.randrange(1, 5), w)
    return r.randrange(m + 1)


# --- IR text --------------------------------------------------------------------------------


def lane(ty: str, v) -> str:
    return f"{ty} {v}"


def vec(ty: str, vs) -> str:
    """A constant vector; `POISON` lanes print as `poison`."""
    return "<" + ", ".join(lane(ty, v) for v in vs) + ">"


def vty(n: int, ty: str) -> str:
    return f"<{n} x {ty}>"


def call(ret: str, name: str, args: list[tuple[str, str]], flags: str = "") -> tuple[str, str]:
    """`(declaration, call expression)`."""
    decl = f"declare {ret} @{name}({', '.join(t for t, _ in args)})\n"
    immargs = ", ".join(f"{t} {v}" for t, v in args)
    return decl, f"call {flags + ' ' if flags else ''}{ret} @{name}({immargs})"


def main(body: str, ret: str, *decls: str, layout: str = "", attrs: str = "") -> str:
    """A module whose `@main` runs `body`, which defines `%r` of type `ret`."""
    head = f'target datalayout = "{layout}"\n' if layout else ""
    return head + "".join(decls) + f"define {ret} @main() {attrs}{{\n{body}  ret {ret} %r\n}}\n"
