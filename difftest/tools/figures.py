#!/usr/bin/env python3
"""Paper figures, derived only from `dt report`'s CSV tables and the per-row result records.

Usage: figures.py WORK [OUT]     (default OUT: WORK/report/figures; writes PDF and PNG)
Requires matplotlib (tested with 3.9.2). Every figure has a CSV/LaTeX table of the same data
in WORK/report/, so no number appears only in a figure.

Colors: the validated categorical order (blue, orange, aqua, yellow; adjacent CVD dE >= 9.1)
and a single-hue sequential ramp for the heat map. Aqua and yellow are below 3:1 contrast on
white, so every mark carrying them is directly labeled.
"""
from __future__ import annotations

import argparse
import csv
import glob
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from matplotlib.gridspec import GridSpec  # noqa: E402
from matplotlib.patches import Patch, Rectangle  # noqa: E402

SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100"]
INK, INK2, GRID = "#0b0b0b", "#52514e", "#e4e3df"
BLUES = LinearSegmentedColormap.from_list("blues", ["#f3f7fd", "#9cc0ee", "#2a78d6", "#123d73"])

plt.rcParams.update({
    "font.size": 8, "axes.edgecolor": INK2, "axes.labelcolor": INK, "xtick.color": INK2,
    "ytick.color": INK2, "axes.spines.top": False, "axes.spines.right": False,
    "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6, "axes.axisbelow": True,
    "pdf.fonttype": 42, "savefig.bbox": "tight", "savefig.dpi": 200,
})


def table(rep: Path, name: str) -> list[dict[str, str]]:
    p = rep / f"{name}.csv"
    return list(csv.DictReader(p.open())) if p.exists() else []


def save(fig, out: Path, name: str) -> None:
    out.mkdir(parents=True, exist_ok=True)
    for ext in ("pdf", "png"):
        fig.savefig(out / f"{name}.{ext}")
    plt.close(fig)
    print(out / f"{name}.pdf")


def hbar(ax, labels, values, color, fmt="{:,}", log=False):
    y = range(len(labels))
    ax.barh(list(y), values, color=color, height=0.62, edgecolor="white", linewidth=1)
    ax.set_yticks(list(y), labels)
    ax.invert_yaxis()
    ax.grid(axis="y", visible=False)
    if log:
        ax.set_xscale("log")
    for i, v in enumerate(values):
        ax.text(v * (1.08 if log else 1.0) + (0 if log else max(values) * 0.01), i, fmt.format(v),
                va="center", ha="left", color=INK, fontsize=7)


def fig_llubi_classes(rep: Path, out: Path) -> None:
    rows = table(rep, "triage_llubi_classes")
    if not rows:
        return
    rows = [r for r in rows if int(r["total"]) > 0]
    fig, ax = plt.subplots(figsize=(4.2, 0.28 * len(rows) + 0.6))
    hbar(ax, [r["class"] for r in rows], [int(r["total"]) for r in rows], SERIES[0], log=True)
    ax.set_xlabel("llubi runs (log scale)")
    ax.set_title("Every execution run by triage class", loc="left", color=INK, fontsize=9)
    save(fig, out, "llubi_triage_classes")


def fig_bugs(rep: Path, out: Path) -> None:
    rows = table(rep, "triage_bugs")
    if not rows:
        return
    sem = [r for r in rows if r["bug"].startswith("B")]
    fmt = [r for r in rows if r["bug"].startswith("P")]
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 0.24 * max(len(sem), len(fmt)) + 0.9))
    for ax, rs, title, col in ((axes[0], sem, "Semantic bugs (B)", SERIES[0]),
                               (axes[1], fmt, "Output-only differences (P)", SERIES[1])):
        if rs:
            hbar(ax, [r["bug"] for r in rs], [int(r["units"]) for r in rs], col)
        ax.set_title(title, loc="left", color=INK, fontsize=9)
        ax.set_xlabel("distinct corpus units affected")
    save(fig, out, "bugs_units")


def fig_confusion(rep: Path, out: Path) -> None:
    rows = table(rep, "refinement_confusion")
    if not rows:
        return
    if "origin" in rows[0]:
        rows = [r for r in rows if r["origin"] == "all"]
    rows = [r for r in rows if r["Alive2 \\ ours"] != "total"]
    if not rows:
        return
    cols = [c for c in rows[0] if c not in ("origin", "Alive2 \\ ours", "total")]
    data = [[int(str(r[c]).split()[0]) for c in cols] for r in rows]
    import math
    fig, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.imshow([[math.log10(v + 1) for v in row] for row in data], cmap=BLUES, aspect="auto")
    ax.set_xticks(range(len(cols)), cols, rotation=20, ha="right")
    ax.set_yticks(range(len(rows)), [r["Alive2 \\ ours"] for r in rows])
    ax.grid(False)
    top = max(math.log10(v + 1) for row in data for v in row) or 1
    for i, row in enumerate(data):
        for j, v in enumerate(row):
            ax.text(j, i, f"{v:,}", ha="center", va="center", fontsize=7,
                    color="white" if math.log10(v + 1) > 0.6 * top else INK)
    ax.set_xlabel("our verdict")
    ax.set_ylabel("Alive2 verdict")
    ax.set_title("Refinement verdicts: Alive2 against ours (pairs; color log-scaled)", loc="left", color=INK, fontsize=9)
    save(fig, out, "refinement_confusion")


def fig_features(rep: Path, out: Path) -> None:
    p = rep / "refinement_by_feature.csv"
    if not p.exists():
        return
    with p.open() as f:
        raw = list(csv.reader(f))
    if len(raw) < 2:
        return
    rows = raw[1:]
    pct = lambda s: float(s.rstrip("%")) if s not in ("-", "") else 0.0
    labels = [r[0] for r in rows]
    a = [pct(r[3]) for r in rows]
    b = [pct(r[6]) for r in rows]
    fig, ax = plt.subplots(figsize=(4.4, 0.36 * len(rows) + 0.8))
    y = list(range(len(rows)))
    h = 0.36
    ax.barh([i - h / 2 for i in y], a, height=h, color=SERIES[0], edgecolor="white", linewidth=1,
            label="proved (of Alive2-correct)")
    ax.barh([i + h / 2 for i in y], b, height=h, color=SERIES[1], edgecolor="white", linewidth=1,
            label="disproved (of Alive2-incorrect)")
    for i in y:
        ax.text(a[i] + 1, i - h / 2, f"{a[i]:.0f}%", va="center", fontsize=6.5, color=INK)
        ax.text(b[i] + 1, i + h / 2, f"{b[i]:.0f}%", va="center", fontsize=6.5, color=INK)
    ax.set_yticks(y, labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 105)
    ax.grid(axis="y", visible=False)
    ax.set_xlabel("pairs (%)")
    ax.legend(loc="lower right", frameon=False, fontsize=7)
    ax.set_title("Proof and disproof rates by feature class", loc="left", color=INK, fontsize=9)
    save(fig, out, "refinement_by_feature")


def fig_cost(work: Path, out: Path) -> None:
    series: dict[str, list[float]] = {"llubi": [], "ours (llubi frontend)": [], "alive-tv": [], "ours (Lean obligation)": []}
    for f in glob.glob(str(work / "results" / "llubi*.jsonl")):
        for line in open(f):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            series["llubi"].append(r["llubi"]["wall_s"])
            series["ours (llubi frontend)"].append(r["ours"]["wall_s"])
    for f in glob.glob(str(work / "results" / "alive2-no-undef-input*.jsonl")):
        for line in open(f):
            try:
                series["alive-tv"].append(json.loads(line)["wall_s"])
            except (ValueError, KeyError):
                pass
    for f in glob.glob(str(work / "results" / "lean*.jsonl")):
        for line in open(f):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if r.get("wall_s") is not None:
                series["ours (Lean obligation)"].append(r["wall_s"])
    fig, ax = plt.subplots(figsize=(4.4, 2.6))
    for (name, xs), col in zip(series.items(), SERIES):
        if not xs:
            continue
        xs = sorted(max(x, 1e-3) for x in xs)
        n = len(xs)
        step = max(1, n // 2000)
        px = xs[::step] + [xs[-1]]
        py = [i / n for i in range(0, n, step)] + [1.0]
        ax.plot(px, py, color=col, linewidth=2, label=f"{name} (n={n:,})")
    ax.set_xscale("log")
    ax.set_xlabel("wall-clock time per check (s, log scale)")
    ax.set_ylabel("fraction of checks")
    ax.legend(loc="lower right", frameon=False, fontsize=6.5)
    ax.set_title("Cost per check", loc="left", color=INK, fontsize=9)
    save(fig, out, "cost_ecdf")


def _load_confusion_by_origin(rep: Path) -> dict[str, tuple[list[str], list[str], list[list[int]]]]:
    """Parse per-origin and all-origin confusion matrices from report CSVs."""
    by_origin_rows = table(rep, "refinement_confusion_by_origin")
    all_rows = table(rep, "refinement_confusion")
    if not all_rows and not by_origin_rows:
        return {}

    grouped: dict[str, list[dict[str, str]]] = {}
    if by_origin_rows:
        for r in by_origin_rows:
            grouped.setdefault(r["origin"], []).append(r)
        if all_rows:
            grouped["all"] = all_rows
    elif "origin" in all_rows[0]:
        for r in all_rows:
            grouped.setdefault(r["origin"], []).append(r)
    else:
        grouped["all"] = all_rows

    out: dict[str, tuple[list[str], list[str], list[list[int]]]] = {}
    for orig, rs in grouped.items():
        data_rows = [r for r in rs if r["Alive2 \\ ours"] != "total"]
        if not data_rows:
            continue
        row_labels = [r["Alive2 \\ ours"] for r in data_rows]
        col_labels = [c for c in data_rows[0] if c not in ("origin", "Alive2 \\ ours", "total")]
        matrix = [[int(str(r[c]).split()[0]) for c in col_labels] for r in data_rows]
        out[orig] = (row_labels, col_labels, matrix)
    return out


def _fmt_pct(p: float) -> str:
    return f"{p:.2f}%" if 0 < p < 0.1 else f"{p:.1f}%"


def fig_refinement_overview(rep: Path, out: Path) -> None:
    """Visualize the full confusion matrices and agreement rates across pair origins and all."""
    matrices = _load_confusion_by_origin(rep)
    if not matrices:
        return

    preferred = ["alive2-test", "opt", "mutation", "all"]
    origins = [o for o in preferred if o in matrices] + [o for o in matrices if o not in preferred]
    short_cols = {
        "proved": "proved",
        "disproved": "disproved",
        "unknown": "unknown",
        "translation-error": "parse-err",
        "inconsistent": "inconsist.",
    }

    fig = plt.figure(figsize=(16.5, 11.4))
    gs = GridSpec(
        3,
        2,
        figure=fig,
        height_ratios=[1.15, 1.15, 0.92],
        hspace=0.52,
        wspace=0.28,
        top=0.87,
        bottom=0.08,
        left=0.09,
        right=0.90,
    )

    last_im = None
    for idx, orig in enumerate(origins[:4]):
        ax = fig.add_subplot(gs[idx // 2, idx % 2])
        row_labels, col_labels, data = matrices[orig]
        nrows, ncols = len(row_labels), len(col_labels)
        row_totals = [sum(r) for r in data]
        col_totals = [sum(data[i][j] for i in range(nrows)) for j in range(ncols)]
        orig_total = sum(row_totals)
        pct_matrix = [
            [(100.0 * data[i][j] / row_totals[i]) if row_totals[i] else 0.0 for j in range(ncols)]
            for i in range(nrows)
        ]

        last_im = ax.imshow(pct_matrix, cmap=BLUES, vmin=0, vmax=100, aspect="auto")
        ax.grid(False)
        for x in range(ncols + 1):
            ax.axvline(x - 0.5, color="white", linewidth=1.1)
        for y in range(nrows + 1):
            ax.axhline(y - 0.5, color="white", linewidth=1.1)

        r_idx = {lbl: i for i, lbl in enumerate(row_labels)}
        c_idx = {lbl: j for j, lbl in enumerate(col_labels)}

        for i in range(nrows):
            for j in range(ncols):
                v = data[i][j]
                rp = pct_matrix[i][j]
                op = (100.0 * v / orig_total) if orig_total else 0.0
                fg = "white" if rp > 55.0 else INK
                ax.text(j, i - 0.13, f"{v:,}", ha="center", va="center", fontsize=8.5, fontweight="bold", color=fg)
                ax.text(j, i + 0.21, f"{_fmt_pct(rp)} / {_fmt_pct(op)}", ha="center", va="center", fontsize=6.5, color=fg)

        for av, ov, col_box in (
            ("correct", "proved", "#1baf7a"),
            ("incorrect", "disproved", "#1baf7a"),
            ("correct", "disproved", "#eb6834"),
            ("incorrect", "proved", "#eb6834"),
        ):
            if av in r_idx and ov in c_idx:
                ii, jj = r_idx[av], c_idx[ov]
                if col_box == "#1baf7a" or data[ii][jj] > 0:
                    ax.add_patch(
                        Rectangle((jj - 0.48, ii - 0.48), 0.96, 0.96, fill=False, edgecolor=col_box, linewidth=2.1, zorder=4)
                    )

        ax.set_yticks(
            range(nrows),
            [
                f"{row_labels[i]}\n{row_totals[i]:,} ({_fmt_pct(100.0 * row_totals[i] / orig_total if orig_total else 0.0)})"
                for i in range(nrows)
            ],
            fontsize=7.3,
        )
        ax.set_xticks(
            range(ncols),
            [
                f"{short_cols.get(col_labels[j], col_labels[j])}\n"
                f"{col_totals[j]:,} ({_fmt_pct(100.0 * col_totals[j] / orig_total if orig_total else 0.0)})"
                for j in range(ncols)
            ],
            fontsize=7.3,
        )
        ax.set_xlabel("Our verdict", fontsize=8, labelpad=4)
        if idx % 2 == 0:
            ax.set_ylabel("Alive2 verdict", fontsize=8, labelpad=4)
        ax.set_title(f"Origin: {orig} (n = {orig_total:,})", loc="left", color=INK, fontsize=10, fontweight="bold", pad=6)

    if last_im is not None:
        cax = fig.add_axes([0.92, 0.36, 0.014, 0.50])
        cbar = fig.colorbar(last_im, cax=cax)
        cbar.set_label("% within Alive2 verdict (row %)", fontsize=8.5, color=INK)
        cbar.ax.tick_params(labelsize=7.5)

    def _draw_stacked(ax, target_av: str, title: str, segments: list[tuple[str, str, str]]) -> None:
        y = list(range(len(origins)))
        lefts = [0.0] * len(origins)
        totals = []
        disagrees = []
        for row_i, orig in enumerate(origins):
            row_labels, col_labels, data = matrices[orig]
            r_idx = {lbl: i for i, lbl in enumerate(row_labels)}
            c_idx = {lbl: j for j, lbl in enumerate(col_labels)}
            ri = r_idx[target_av]
            tot = sum(data[ri])
            totals.append(tot)
            dis_col = "disproved" if target_av == "correct" else "proved"
            disagrees.append(data[ri][c_idx[dis_col]])

        for ov_col, lbl, color in segments:
            widths = []
            counts = []
            for orig in origins:
                row_labels, col_labels, data = matrices[orig]
                r_idx = {l: i for i, l in enumerate(row_labels)}
                c_idx = {l: j for j, l in enumerate(col_labels)}
                ri = r_idx[target_av]
                tot = sum(data[ri])
                v = data[ri][c_idx[ov_col]]
                counts.append(v)
                widths.append((100.0 * v / tot) if tot else 0.0)
            ax.barh(y, widths, left=lefts, height=0.58, color=color, edgecolor="white", linewidth=0.9, label=lbl)
            fg = "white" if color in ("#2a78d6", "#1baf7a", "#eb6834") else INK
            for i, (w, v, lft) in enumerate(zip(widths, counts, lefts)):
                if w >= 14.0:
                    ax.text(lft + w / 2.0, i, f"{w:.1f}%\n({v:,})", ha="center", va="center", fontsize=6.7, color=fg, fontweight="bold")
                elif w >= 7.5:
                    ax.text(lft + w / 2.0, i, f"{w:.1f}%", ha="center", va="center", fontsize=6.5, color=fg, fontweight="bold")
            lefts = [l + w for l, w in zip(lefts, widths)]

        for i, (tot, dis) in enumerate(zip(totals, disagrees)):
            dp = (100.0 * dis / tot) if tot else 0.0
            ax.text(101.8, i, f"n={tot:,} | disagree: {dis:,} ({_fmt_pct(dp)})", ha="left", va="center", fontsize=7.1, color=INK)

        ax.axvline(100.0, color=INK2, linewidth=0.8, linestyle=":")
        ax.set_yticks(y, origins, fontsize=8.3)
        ax.invert_yaxis()
        ax.set_xlim(0, 148)
        ax.set_xticks([0, 20, 40, 60, 80, 100], ["0%", "20%", "40%", "60%", "80%", "100%"])
        ax.grid(axis="y", visible=False)
        ax.set_xlabel("% within Alive2 verdict row", fontsize=8)
        ax.set_title(title, loc="left", color=INK, fontsize=10, fontweight="bold", pad=6)
        ax.legend(loc="upper left", bbox_to_anchor=(0.0, -0.22), ncol=2, frameon=False, fontsize=7.4)

    ax_bl = fig.add_subplot(gs[2, 0])
    _draw_stacked(
        ax_bl,
        "correct",
        "Within Alive2-correct pairs (% of Alive2 correct)",
        [
            ("proved", "agree: proved", "#2a78d6"),
            ("unknown", "gap: proof not found", "#d8e1ec"),
            ("translation-error", "translation-error", "#94a3b8"),
            ("disproved", "DISAGREE: we refute", "#eb6834"),
        ],
    )

    ax_br = fig.add_subplot(gs[2, 1])
    _draw_stacked(
        ax_br,
        "incorrect",
        "Within Alive2-incorrect pairs (% of Alive2 incorrect)",
        [
            ("disproved", "agree: disproved", "#1baf7a"),
            ("unknown", "gap: disproof not found", "#d8e1ec"),
            ("translation-error", "translation-error", "#94a3b8"),
            ("proved", "DISAGREE: we prove", "#eb6834"),
        ],
    )

    fig.suptitle(
        "Refinement Checking Overview: Lean-Nano-LLVM vs. Alive2 (f120035c + Z3 5.5.0, no-undef-input)",
        fontsize=12.5,
        fontweight="bold",
        color=INK,
        y=0.975,
    )
    legend_handles = [
        Patch(facecolor="none", edgecolor="#1baf7a", linewidth=2.0, label="Agree cell (proved A2-correct / disproved A2-incorrect)"),
        Patch(facecolor="none", edgecolor="#eb6834", linewidth=2.0, label="Disagree cell (refute A2-correct / prove A2-incorrect)"),
        Patch(facecolor="none", edgecolor="none", label="Heatmap cell: count / (row % vs Alive2  /  origin %)"),
    ]
    fig.legend(handles=legend_handles, loc="upper center", bbox_to_anchor=(0.5, 0.942), ncol=3, frameon=False, fontsize=8.2)
    save(fig, out, "refinement_full_overview")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", help="dt work directory")
    ap.add_argument("out", nargs="?", help="output directory (default: WORK/report/figures)")
    ap.add_argument(
        "--only",
        choices=["all", "llubi_classes", "bugs", "confusion", "features", "cost", "refinement_overview"],
        default="all",
        help="render only the named figure (default: all)",
    )
    args = ap.parse_args()
    work = Path(args.work)
    out = Path(args.out) if args.out else work / "report" / "figures"
    rep = work / "report"
    runners = {
        "llubi_classes": lambda: fig_llubi_classes(rep, out),
        "bugs": lambda: fig_bugs(rep, out),
        "confusion": lambda: fig_confusion(rep, out),
        "features": lambda: fig_features(rep, out),
        "cost": lambda: fig_cost(work, out),
        "refinement_overview": lambda: fig_refinement_overview(rep, out),
    }
    if args.only == "all":
        for fn in runners.values():
            fn()
    else:
        runners[args.only]()
    return 0


if __name__ == "__main__":
    sys.exit(main())
