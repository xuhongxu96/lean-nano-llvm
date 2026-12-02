"""Refinement verdicts from Alive2 (`alive-tv`).

Each pair module defines ``@src`` and ``@tgt``; ``alive-tv`` checks that ``tgt`` refines
``src``. The tool's text output is parsed into one verdict from ``VERDICTS``:

* ``correct``: "Transformation seems to be correct!" (``syntactic_eq`` records the
  "(syntactically equal)" variant).
* ``incorrect``: "Transformation doesn't verify!" with an SMT counterexample.
  ``error_kind`` is one of ``ERROR_KINDS``; ``counterexample`` lists the input values of
  Alive2's (minimized) model, parsed by type (`parse_value`);
  ``unique`` records Alive2's "The counterexample is unique" note.
* ``inconclusive``: Alive2 could not decide: SMT timeout or memory-out, a counterexample
  that depends on approximated semantics ("Couldn't prove the correctness"), or a function
  with no path to ``ret`` within the loop-unrolling bound (``unroll-bound``). ``reason`` says
  which.
* ``unsupported``: Alive2 does not model a feature of the input ("ERROR: Unsupported ...",
  type-check failure, signature mismatch).
* ``error``: anything else, including a crash or a wall-clock timeout of the process.

Configurations. Alive2's default treats function inputs as possibly ``undef``; our default
semantics (``SemanticsConfig.modern``) disables ``undef``. The primary configuration is
therefore ``--disable-undef-input``; the default configuration is recorded as a secondary
configuration, so results can be reported both ways. ``test-args`` runs each Alive2 test with
its own ``; TEST-ARGS:``, the configuration its expected verdict refers to.
"""

from __future__ import annotations

import re
from typing import Any

from .common import run, sha256, tool

VERDICTS = ["correct", "incorrect", "inconclusive", "unsupported", "error"]
ERROR_KINDS = {
    "Value mismatch": "value-mismatch",
    "Source is more defined than target": "ub-introduced",
    "Target is more poisonous than source": "poison-introduced",
    "Target's return value is more undefined": "undef-introduced",
    "Mismatch in memory": "memory-mismatch",
}
CONFIGS = {
    "no-undef-input": ["--disable-undef-input"],
    "default": [],
    # Alive2 tests only: each test's own `; TEST-ARGS:` (the configuration its expected verdict
    # refers to). Used for the oracle sanity check.
    "test-args": [],
}

SUMMARY_RE = re.compile(
    r"Summary:\s+(\d+) correct transformations\s+(\d+) incorrect transformations\s+"
    r"(\d+) failed-to-prove transformations\s+(\d+) Alive2 errors"
)
# an input in a counterexample; unnamed values are printed `%#0`, `%#1`, ...
EXAMPLE_VAR_RE = re.compile(r"^(?P<ty>.+?) (?P<name>%[-\w.$\"#]+) = (?P<val>.*)$")
# An integer or float value: its bits in hexadecimal, then Alive2's reading(s) of them in
# parentheses: `#x05 (5)`, `#xd4 (212, -44)` (unsigned and signed), `#x7f800000 (+oo)`. The
# parenthesis is absent for some wide values.
HEX_VAL_RE = re.compile(r"#x([0-9a-f]+)(?: \(([^()]*)\))?")

FLOAT_TYPES = ("half", "bfloat", "float", "double", "fp128", "x86_fp80", "ppc_fp128")


def parse_type(text: str, named: dict[str, str] | None = None) -> tuple[Any, str] | None:
    """An LLVM type at the start of `text` and the rest of the text, or None. Types are JSON
    trees: ``["int", w]``, ``["float", name]``, ``["ptr", addrspace]``, ``["vector", n, t]``,
    ``["array", n, t]``, ``["struct", packed, [t, ...]]``. Whatever follows the type (Alive2
    prints a parameter's attributes after its type: ``i32 noundef``, ``float nofpclass(nan)``)
    is returned as the rest. `named` maps the names of named types (`%T`) to their definitions.
    """
    t = text.lstrip()
    m = re.match(r"%([-\w.$]+|\"[^\"]*\")", t)
    if m and named and m.group(1) in named:
        body = named[m.group(1)]
        named_rest = {k: v for k, v in named.items() if k != m.group(1)}  # no infinite unfolding
        r = parse_type(body, named_rest)
        return None if r is None or r[1].strip() else (r[0], t[m.end():])
    m = re.match(r"i(\d+)\b", t)
    if m:
        return ["int", int(m.group(1))], t[m.end():]
    for f in FLOAT_TYPES:
        if re.match(re.escape(f) + r"\b", t):
            return ["float", f], t[len(f):]
    m = re.match(r"ptr(?: addrspace\((\d+)\))?\b", t)
    if m:
        return ["ptr", int(m.group(1) or 0)], t[m.end():]
    # a scalable vector as Alive2 prints it in a counterexample, at the `vscale` it chose:
    # `<vscale:2 x 4 x i32>` (8 lanes)
    m = re.match(r"<\s*vscale:(\d+) x (\d+) x ", t)
    if m:
        r = parse_type(t[m.end():], named)
        if r is None or not r[1].lstrip().startswith(">"):
            return None
        return ["vector", int(m.group(1)) * int(m.group(2)), r[0]], r[1].lstrip()[1:]
    for open_, close, kind in (("<", ">", "vector"), ("[", "]", "array")):
        m = re.match(re.escape(open_) + r"\s*(?:vscale x )?(\d+) x ", t)
        if m and not t.startswith("<{"):
            if "vscale x" in m.group(0):
                # a scalable type as written (`<vscale x 4 x i32>`): its lanes depend on vscale
                r = parse_type(t[m.end():], named)
                if r is None or not r[1].lstrip().startswith(close):
                    return None
                return ["scalable", int(m.group(1)), r[0]], r[1].lstrip()[1:]
            r = parse_type(t[m.end():], named)
            if r is None:
                return None
            elem, rest = r
            rest = rest.lstrip()
            if not rest.startswith(close):
                return None
            return [kind, int(m.group(1)), elem], rest[1:]
    for open_, close, packed in (("<{", "}>", True), ("{", "}", False)):
        if t.startswith(open_):
            rest, fields = t[len(open_):].lstrip(), []
            if rest.startswith(close):
                return ["struct", packed, []], rest[len(close):]
            while True:
                r = parse_type(rest, named)
                if r is None:
                    return None
                ft, rest = r
                fields.append(ft)
                rest = rest.lstrip()
                if rest.startswith(","):
                    rest = rest[1:]
                elif rest.startswith(close):
                    return ["struct", packed, fields], rest[len(close):]
                else:
                    return None
    return None


def _split_top(body: str) -> list[str]:
    """The comma-separated items of an aggregate's body, at nesting depth 0."""
    items, depth, cur = [], 0, ""
    for ch in body:
        if ch in "<{[(":
            depth += 1
        elif ch in ">}])":
            depth -= 1
        if ch == "," and depth == 0:
            items.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        items.append(cur.strip())
    return items


def _value(ty: Any, raw: str) -> dict[str, Any]:
    raw = raw.strip()
    if raw == "poison":
        return {"kind": "poison", "ltype": ty}
    if raw == "undef":
        return {"kind": "undef", "ltype": ty}
    k = ty[0]
    if k == "int":
        v = HEX_VAL_RE.fullmatch(raw)
        if v:
            w = ty[1]
            return {"kind": "int", "width": w, "bits": int(v.group(1), 16) & ((1 << w) - 1), "ltype": ty}
    elif k == "float":
        v = HEX_VAL_RE.fullmatch(raw)
        if v:
            return {"kind": "float", "type": ty[1], "bits": int(v.group(1), 16), "text": v.group(2) or "",
                    "ltype": ty}
    elif k == "ptr":
        if raw == "null":
            return {"kind": "null", "ltype": ty}
    else:
        # Alive2 prints arrays like vectors, `< ... >` (accepted with LLVM's `[ ... ]` too)
        delims = {"vector": [("<", ">")], "array": [("<", ">"), ("[", "]")]}.get(k) or \
            [("<{", "}>") if ty[1] else ("{", "}")]
        delim = next((d for d in delims if raw.startswith(d[0]) and raw.endswith(d[1])), None)
        if delim is not None:
            items = _split_top(raw[len(delim[0]):len(raw) - len(delim[1])])
            tys = [ty[2]] * ty[1] if k in ("vector", "array") else ty[2]
            if len(items) == len(tys):
                elems = [_value(t, it) for t, it in zip(tys, items)]
                if all(e["kind"] != "raw" for e in elems):
                    return {"kind": k, "elems": elems, "ltype": ty}
    return {"kind": "raw", "text": raw, "ltype": ty}


def _project(v: dict[str, Any], decl: Any) -> dict[str, Any] | None:
    """`v` (read with the type Alive2 prints) as a value of the declared type `decl`. Alive2
    prints a struct with its padding as explicit integer fields (`{ i8, i32 }` is printed
    `{i8, i24, i32}`); they are dropped. A padding field follows the field it pads, so each
    declared field is matched to the first remaining printed field of its type. None when the
    value does not fit the declared type."""
    t = v.get("ltype")
    if t == decl:
        return v
    if decl[0] == "scalable":
        # instantiated at the counterexample's vscale, the declared type is the printed vector
        if t is not None and t[0] == "vector" and t[1] % decl[1] == 0:
            return _project(v, ["vector", t[1], decl[2]])
        return None
    if v["kind"] == "poison" and (t is None or _type_fits(t, decl)):
        return {**v, "ltype": decl}
    if t is None or t[0] != decl[0]:
        return None
    if decl[0] in ("vector", "array"):
        if t[1] != decl[1]:
            return None
        elems = [_project(e, decl[2]) for e in v["elems"]]
        return None if any(e is None for e in elems) else {**v, "elems": elems, "ltype": decl}
    if decl[0] == "struct" and t[1] == decl[1]:
        elems, i = [], 0
        for ft in decl[2]:
            while i < len(v["elems"]) and not _fits(v["elems"][i], ft):
                if v["elems"][i].get("ltype", [None])[0] != "int":
                    return None  # only integer fields are padding
                i += 1
            if i == len(v["elems"]):
                return None
            elems.append(_project(v["elems"][i], ft))
            i += 1
        if any(e is None for e in elems) or any(e.get("ltype", [None])[0] != "int" for e in v["elems"][i:]):
            return None
        return {**v, "elems": elems, "ltype": decl}
    return None


def _fits(v: dict[str, Any], decl: Any) -> bool:
    """Whether the printed type of `v` is the declared type `decl` (up to struct padding)."""
    return _type_fits(v.get("ltype"), decl)


def _type_fits(t: Any, decl: Any) -> bool:
    if t == decl:
        return True
    if decl[0] == "scalable":
        return t is not None and t[0] == "vector" and t[1] % decl[1] == 0 and _type_fits(t[2], decl[2])
    if t is None or t[0] != decl[0]:
        return False
    if decl[0] in ("vector", "array"):
        return t[1] == decl[1] and _type_fits(t[2], decl[2])
    if decl[0] == "struct" and t[1] == decl[1]:
        i = 0
        for ft in decl[2]:
            while i < len(t[2]) and not _type_fits(t[2][i], ft):
                if t[2][i][0] != "int":
                    return False
                i += 1
            if i == len(t[2]):
                return False
            i += 1
        return all(x[0] == "int" for x in t[2][i:])
    return False


def parse_value(ty: str, raw: str, decl: str | None = None,
                named: dict[str, str] | None = None) -> dict[str, Any]:
    """A value Alive2 prints, read by its type (`ty` as printed, possibly followed by parameter
    attributes; `decl`, the declared type of the parameter it is the value of, when Alive2 prints
    another one). ``kind`` is ``int`` (``width``, ``bits``), ``float`` (``type``, ``bits``),
    ``poison``, ``undef``, ``null``, ``vector`` / ``array`` / ``struct`` (``elems``), or ``raw``
    (``text``) for what we do not read (a pointer into an object, ...). ``ltype`` is the type
    (`parse_type`)."""
    r = parse_type(ty)
    if r is None:
        return {"kind": "raw", "text": raw.strip()}
    v = _value(r[0], raw)
    d = parse_type(decl, named) if decl else None
    if d is not None and v["kind"] != "raw":
        pv = _project(v, d[0])
        return pv if pv is not None else {"kind": "raw", "text": raw.strip(), "ltype": d[0]}
    return v


def source_param_types(out: str, fn: str | None = None) -> list[str] | None:
    """The parameters (type, attributes and name, as printed) of the function `@fn` defined in
    `out` (by default the first function, which in Alive2's output is the source), or None."""
    name = re.escape(fn) if fn else r"[-\w.$\"]+"
    m = re.search(r"^define [^\n]*?@" + name + r"\(", out, re.M)
    if not m:
        return None
    depth, i = 1, m.end()
    while i < len(out) and depth:
        depth += {"(": 1, ")": -1}.get(out[i], 0)
        i += 1
    params = out[m.end():i - 1].strip()
    return _split_top(params) if params else []


def counterexample_vscale(out: str) -> int | None:
    """The `vscale` of the machine of Alive2's counterexample, when it involves scalable vectors
    (Alive2 prints their types `<vscale:2 x 4 x i32>`); None otherwise."""
    ks = {int(k) for k in re.findall(r"<\s*vscale:(\d+) x", out)}
    return ks.pop() if len(ks) == 1 else None


def read_counterexample(out: str, src_fn_text: str, fn: str | None = None) -> list[dict[str, Any]] | None:
    """The input values of a counterexample in Alive2's output `out`, read against the
    parameter types of the source function as written in its own module (`src_fn_text`; Alive2
    prints aggregate types with their padding as fields, also in the signature), the function
`@fn` of that module. None when the
    output has no example or the example does not give exactly one value per parameter."""
    rec = parse_output(out)
    cex = rec.get("counterexample")
    params = source_param_types(src_fn_text, fn)
    if cex is None or "\nExample:\n" not in out or params is None or len(params) != len(cex):
        return None
    named = {m.group(1): m.group(2) for m in re.finditer(r"^%([-\w.$]+|\"[^\"]*\") = type (.*)$", src_fn_text, re.M)}
    return [{**c, "value": parse_value(c["type"], c["raw"], d, named)} for c, d in zip(cex, params)]


def parse_output(out: str) -> dict[str, Any]:
    rec: dict[str, Any] = {}
    s = SUMMARY_RE.search(out)
    rec["summary"] = [int(x) for x in s.groups()] if s else None
    if "Transformation seems to be correct!" in out:
        rec["verdict"] = "correct"
        rec["syntactic_eq"] = "(syntactically equal)" in out
        return rec
    if "Couldn't prove the correctness of the transformation" in out:
        rec["verdict"], rec["reason"] = "inconclusive", "approximation"
        rec["approximations"] = re.findall(r"^ - (.*)$", out, re.M)
        return rec
    m = re.search(r"^ERROR: (.*)$", out, re.M)
    if "Transformation doesn't verify!" in out and m and m.group(1).startswith("program doesn't type check"):
        rec["verdict"], rec["reason"] = "unsupported", "type-check"
        return rec
    if "Transformation doesn't verify!" in out:
        rec["verdict"] = "incorrect"
        msg = m.group(1).strip() if m else ""
        rec["error"] = msg
        rec["error_kind"] = next((v for k, v in ERROR_KINDS.items() if msg.startswith(k)), "other")
        rec["unique"] = "NOTE: The counterexample is unique." in out
        cex = []
        ex = out.split("\nExample:\n", 1)
        if len(ex) == 2:
            for line in ex[1].splitlines():
                if not line.strip() or line.startswith(("Source", "Target")):
                    break
                vm = EXAMPLE_VAR_RE.match(line)
                if vm:
                    cex.append({"name": vm["name"], "type": vm["ty"].strip(), "raw": vm["val"].strip()})
        params = source_param_types(out)
        for k, c in enumerate(cex):
            decl = params[k] if params is not None and len(params) == len(cex) else None
            c["value"] = parse_value(c["type"], c["raw"], decl)
        rec["counterexample"] = cex
        # Whether the example gives a value for every parameter of the source function (so it is
        # a complete input: an empty example is the input of a function without parameters).
        rec["counterexample_complete"] = len(ex) == 2 and params is not None and len(params) == len(cex)
        return rec
    if m:
        msg = m.group(1).strip()
        rec["error"] = msg
        if msg.startswith("Timeout") or "Timeout" in msg:
            rec["verdict"], rec["reason"] = "inconclusive", "smt-timeout"
        elif msg.startswith("Out of memory") or "memory" in msg.lower() and "out of" in msg.lower():
            rec["verdict"], rec["reason"] = "inconclusive", "smt-memout"
        elif msg.startswith("SMT Error"):
            rec["verdict"], rec["reason"] = "inconclusive", "smt-error"
        elif "program doesn't reach a return instruction" in msg:
            # Alive2 unrolls loops a bounded number of times (--src-unroll/--tgt-unroll, default
            # 0): it cannot decide functions whose every path within the bound loops.
            rec["verdict"], rec["reason"] = "inconclusive", "unroll-bound"
        elif "Unsupported" in msg or "Signature mismatch" in msg or "unsupported" in msg:
            rec["verdict"], rec["reason"] = "unsupported", msg[:200]
        else:
            rec["verdict"], rec["reason"] = "error", msg[:200]
        return rec
    rec["verdict"], rec["reason"] = "error", "unparsed-output"
    return rec


SECTION_SEP = "\n----------------------------------------\n"


CALL_RE = re.compile(r"^\s*(?:(%[-\w.$]+) = )?(?:tail |musttail |notail )?call [^@]*@([-\w.$]+)\(", re.M)
DUMP_RE = re.compile(r"^(?P<ty>.+?) (?P<name>%[-\w.$#]+) = (?P<val>.*)$")


GLOBAL_DECL_RE = re.compile(r"^@([-\w.$]+) = .*?(\d+) bytes", re.M)
BLOCK_RE = re.compile(r"^Block (\d+) >\s*size: (\d+)\s.*?alive: (\w+)", re.M)


def parse_global_contents(out: str) -> list[tuple[str, list[int]]]:
    """The initial contents of globals in a counterexample, where Alive2 reports them: for a
    non-local block of the source's memory state whose contents are one value for every offset
    (`*: #x<hex>`), the global it is (the module's globals in order, matched by size) and the
    value's bytes, little-endian. Other contents (per offset, pointers) are left out."""
    if "SOURCE MEMORY STATE" not in out:
        return []
    header = out.split("\n=>\n", 1)[0]
    globals_ = [(m.group(1), int(m.group(2))) for m in GLOBAL_DECL_RE.finditer(header)]
    mem = out.split("SOURCE MEMORY STATE", 1)[1].split("\nTarget:", 1)[0]
    blocks = []
    for part in re.split(r"(?=^Block \d+ >)", mem, flags=re.M):
        m = BLOCK_RE.match(part)
        if not m:
            continue
        size, alive = int(m.group(2)), m.group(3) == "true"
        if size == 0 and not alive:
            continue  # the null block
        fill = re.search(r"^\*: #x([0-9a-f]+)\s*$", part, re.M)
        blocks.append((size, fill.group(1) if fill else None))
    res = []
    gi = 0
    for size, fill in blocks:
        while gi < len(globals_) and globals_[gi][1] != size:
            gi += 1
        if gi == len(globals_):
            break
        name = globals_[gi][0]
        gi += 1
        if fill is None or len(fill) % 2:
            continue
        raw = bytes.fromhex(fill)
        res.append((name, list(reversed(raw))))
    return res


def parse_target_values(out: str) -> list[int]:
    """The bits of the integer and float values Alive2 reports for the target's registers in a
    counterexample (the values its choices took there): hints for the target's oracle."""
    if "\nTarget:\n" not in out:
        return []
    vals: list[int] = []
    for line in out.split("\nTarget:\n", 1)[1].splitlines():
        if not line.strip() or line.startswith(("TARGET MEMORY", "Source value")):
            break
        m = DUMP_RE.match(line)
        if not m:
            continue
        v = parse_value(m["ty"].strip(), m["val"].strip())
        if v.get("kind") in ("int", "float") and v["bits"] not in vals:
            vals.append(v["bits"])
    return vals


def parse_call_results(out: str) -> list[dict[str, Any]]:
    """The results of the source function's calls of non-intrinsic functions in a counterexample,
    in program order (the order of execution on a path without branches): Alive2 reports them
    among the source's register values. A void call is ``{"kind": "void"}`` (it still takes a
    place in the order); a result Alive2 does not report or we cannot read is ``{"kind": "raw"}``.
    Empty when the source calls nothing."""
    if "\nSource:\n" not in out or "\n=>\n" not in out:
        return []
    src_fn = out.split("\n=>\n", 1)[0]
    src_fn = src_fn[src_fn.rfind("\ndefine "):] if "\ndefine " in src_fn else src_fn
    dump: dict[str, tuple[str, str]] = {}
    for line in out.split("\nSource:\n", 1)[1].splitlines():
        if not line.strip() or line.startswith(("SOURCE MEMORY", "Target")):
            break
        m = DUMP_RE.match(line)
        if m:
            dump[m["name"]] = (m["ty"].strip(), m["val"].strip())
    res = []
    for m in CALL_RE.finditer(src_fn):
        name, fn = m.group(1), m.group(2)
        if fn.startswith("llvm."):
            continue
        if name is None:
            res.append({"kind": "void"})
        elif name in dump:
            ty, val = dump[name]
            res.append({**parse_value(ty, val), "type": ty})
        else:
            res.append({"kind": "raw", "text": ""})
    return res


def select_section(out: str, fn: str) -> str | None:
    """alive-tv checks every function pair it finds (a test file may define `@src`, `@src3`,
    ...), printing one section per pair. Return the section of the pair whose source function is
    `@fn`, followed by the summary, or ``None`` if there is no such section."""
    parts = out.split(SECTION_SEP)
    head = re.compile(r"^define [^@]*@" + re.escape(fn) + r"\(", re.M)
    for part in parts[1:]:
        first = next((l for l in part.splitlines() if l.startswith("define ")), "")
        if head.match(first):
            body = part.split("\nSummary:", 1)[0]
            return SECTION_SEP + body
    return None


def check(src_module: str, tgt_module: str | None = None, config: str = "no-undef-input",
          smt_timeout_ms: int = 10000, wall_timeout: float = 120.0, extra: list[str] | None = None,
          keep_output: bool = True, src_fn: str | None = None) -> dict[str, Any]:
    """Check one pair. With ``tgt_module=None``, ``src_module`` defines ``@src`` and ``@tgt``
    (single-file mode); otherwise the two modules are compared function by function, by name
    (two-file mode, used for opt-derived and mutation-derived pairs)."""
    import tempfile

    args = [f"--smt-to={smt_timeout_ms}", *CONFIGS[config], *(extra or [])]
    with tempfile.TemporaryDirectory() as d:
        files = [f"{d}/src.ll"]
        open(files[0], "w").write(src_module)
        if tgt_module is None:
            args = ["--src-fn=src", "--tgt-fn=tgt", *args]
        else:
            files.append(f"{d}/tgt.ll")
            open(files[1], "w").write(tgt_module)
        r = run([tool("alive-tv"), *args, *files], timeout=wall_timeout)
        out = (r.stdout + "\n" + r.stderr).replace(d + "/", "")
    if r.timeout:
        rec = {"verdict": "error", "reason": "wall-timeout"}
    elif r.exit is not None and r.exit < 0:
        rec = {"verdict": "error", "reason": f"signal-{-r.exit}"}
    else:
        rec = parse_output(out)
        if rec.get("summary") and sum(rec["summary"]) > 1:
            # Several function pairs were compared: the verdict is that of the pair under test
            # only (``src_fn``, ``src`` in single-file mode), not of the whole file.
            fn = src_fn or ("src" if tgt_module is None else None)
            sec = select_section(out, fn) if fn else None
            summary = rec["summary"]
            if sec is None:
                rec = {"verdict": "error", "reason": "pair-not-found-in-multi-pair-output"}
            else:
                rec = parse_output(sec)
            rec["summary"] = summary
            rec["note"] = "more than one function pair compared; verdict of the section for @" + str(fn)
    rec.update({
        "config": config,
        "args": args,
        "exit": r.exit,
        "wall_s": r.wall_s,
        "pair_sha256": sha256(src_module + "\0" + (tgt_module or "")),
    })
    if keep_output:
        rec["output"] = out[-20000:]
    return rec
