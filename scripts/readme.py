"""Render README and SVGs with Python 3.10+. See docs/README.md."""
import argparse
import csv
import io
import math
import re
import subprocess
from collections import defaultdict, namedtuple
from datetime import date
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

getcontext().prec = 105
ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/results.csv"
Row = namedtuple("Row", "problem date commit value note description external", defaults=("", ""))
VDW, MAT, CAT, SUM, ZERO, HEIL, AVG, BLOCK, GRID, CHAIN, SID, PATH = (
    "van-der-waerden matroid-prophet catalan 3sum critical-line-zeros "
    "heilbronn-triangle average-sensitivity block-sensitivity "
    "unit-distance-grid contingency-tables sidorenko directed-sssp"
).split()
UP = {VDW, MAT, ZERO, HEIL, BLOCK, PATH}
# Each chart uses a single comparable quantity. Multivariate changes are in the table.
METRICS = {
    VDW: ("Van der Waerden numbers", "Coefficient c", "c"),
    MAT: ("One-sample matroid prophet", "Fraction of expected optimum", "ratio"),
    CAT: ("Catalan’s constant", "Irrationality measure upper bound", "μ(G)"),
    SUM: ("Deterministic 3SUM", "Word-RAM exponent", "exponent"),
    ZERO: ("Simple critical-line zeros", "Lower bound on the limiting proportion", "proportion"),
    HEIL: ("Heilbronn triangle", "Power saving η", "η"),
    AVG: ("Average sensitivity", "Coefficient of d√n", "C"),
    BLOCK: ("Block sensitivity", "Separation exponent", "α"),
    GRID: ("Planar unit-distance grid", "Edges in the final obstruction", "edges"),
    CHAIN: ("Contingency tables", "Inverse gap bound at d = 100", "inverse gap"),
    SID: ("Sidorenko counterexample", "Offset valid for D ≥ 33", "residual estimate"),
    PATH: ("Directed shortest paths", "Log power in the edge threshold", "threshold / time"),
}
GITHUB = "https://github.com/mvp593/math/tree/"
SPECIAL = {
    "6468792e": "C drops by 4",
    "f4337031": "C drops by 1",
    "683bcb8a": "20 → 17 at D ≥ 30",
    "1aae1610": "27 → 26 at D ≥ 28",
    "ed93c2c5": "26 → 24 at D ≥ 28",
    "71e19ed2": "20 → 17 at D ≥ 29",
}
COLLAPSE_THRESHOLD = 8


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def scan(rows):
    """Opt-in import for packages exporting a literal rational in Race.bound."""
    for key in (CAT, MAT, ZERO, SUM, HEIL, AVG, VDW):
        last = rows[key][-1]
        path = key + "/Submission.lean"
        changes = git("log", "--first-parent", "--reverse", "--format=%H %as",
                      last.commit + "..HEAD", "--", path)
        for line in changes.splitlines():
            sha, day = line.split()
            lean = git("show", sha + ":" + path)
            headers = re.findall(r"(?m)^theorem (?:Race\.)?bound\s*:(.*?)\s*:=", lean, re.S)
            literals = re.findall(r"(\d+)(?:\s*:\s*[ℚℝ]\))?\s*/\s*(\d+)(?:\s*\^\s*(\d+))?",
                                  headers[0]) if len(headers) == 1 else []
            if len(literals) != 1:
                raise ValueError(f"Review {key} at {sha} manually")
            a, b, power = literals[0]
            value = Q(int(a), int(b) ** int(power or 1))
            delta = (value - Q(rows[key][-1].value)) * (1 if key in UP else -1)
            if delta < 0:
                raise ValueError(f"Weaker or changed statement at {sha}. Review manually.")
            if delta:
                subj = git("show", "-s", "--format=%s", sha)
                print("New result", key, day, sha)
                rows[key].append(Row(key, day, sha, str(value), "", subj, ""))


def decimal(v):
    return Decimal(v.numerator) / Decimal(v.denominator)


def fmt(v, digits=6):
    x = decimal(v)
    if not x:
        return "0"
    if x.adjusted() < -4 or x.adjusted() >= 7:
        base, power = f"{x:.{digits-1}e}".split("e")
        return base.rstrip("0").rstrip(".") + "e" + str(int(power))
    return format(Decimal(f"{x:.{digits}g}").normalize(), "f")


def value(row):
    q = Q(row.value)
    return q * 100**int(row.note) if row.problem == CHAIN else q


def label(row):
    k, q = row.problem, value(row)
    if k == VDW and q == Q(10**1300 - 8, 8 * (10**1300 - 7)):
        return "(d − 1)/(8d)"
    if k == MAT and q < Q(1, 10**7):
        return "≈ " + fmt(q, 14)
    if k in (CAT, SUM):
        return format(decimal(q), "f")
    if k == AVG:
        return "≈ " + fmt(q, 16)
    if k == PATH:
        return f"log^{q} / log^{q+1}"
    if k == CHAIN:
        return f"{int(row.value):,} d^{row.note}"
    if k == SID:
        return row.note
    return row.value


def change(prev, row):
    k = row.problem
    if prev is None:
        return "—"
    if k == SID:
        return SPECIAL[row.commit[:8]]
    diff = value(row) - value(prev)
    if k == CHAIN:
        a, b = int(prev.note), int(row.note)
        return (f"Power −{a-b}, factor {prev.value} → {row.value}" if a != b
                else f"Factor −{int(prev.value)-int(row.value):,}")
    if k == PATH:
        return "Both powers +1"
    if k == ZERO:
        return "+" + fmt(diff * 100) + " pp"
    return ("+" if diff > 0 else "−") + fmt(abs(diff), 8)


def progress(k, series):
    first, last = series[0], series[-1]
    v0, v1 = value(first), value(last)
    if k == VDW:
        return "1/9 → c < 1/8"
    if k == MAT:
        mult = f"{decimal(v1 / v0):,.0f}"
        return f"{fmt(v0, 3)} → {label(last)} ({mult}×)"
    if k == CAT:
        return f"{label(first)} → {label(last)}"
    if k == SUM:
        return f"−{fmt(v0 - v1, 3)}"
    if k == ZERO:
        return f"{fmt(v0 * 100, 4)}% → {fmt(v1 * 100, 6)}%"
    if k == HEIL:
        mult = fmt(v1 / v0, 2)
        return f"1/177,022 → η < 1/37,778 ({mult}×)"
    if k == AVG:
        return f"{fmt(v0, 5)} → {fmt(v1, 5)} (−25%)"
    if k == BLOCK:
        return f"{fmt(v0, 4)} → {fmt(v1, 5)}"
    if k == GRID:
        return f"{label(first)} → {label(last)} edges"
    if k == CHAIN:
        return f"{int(first.value):,} d^{first.note} → {int(last.value):,} d^{last.note}"
    if k == SID:
        return "C = 33 → offset 17 (D ≥ 29)"
    if k == PATH:
        return f"log^{v0} → log^{v1}"
    return f"{label(first)} → {label(last)}"


# Tick spacing is in displayed units. Log scales are labelled with powers of ten.
# Keep the exact subtraction for small reductions before scaling for the chart.
AXES = {
    VDW: ("Coefficient c", 1, .005),
    MAT: ("Guaranteed fraction of expected optimum · log scale", None, 1),
    CAT: ("Upper bound on the irrationality measure", 1, 3),
    SUM: ("Reduction in the time exponent since result 1  (×10⁻¹⁵)", 10**15, 1),
    ZERO: ("Simple zeros on the critical line · lower bound (%)", 100, .25),
    HEIL: ("Power saving η  (×10⁻⁶)", 10**6, .2),
    AVG: ("Coefficient of d√n", 1, .2),
    BLOCK: ("Separation exponent α", 1, .04),
    GRID: ("Edges in the final grid", 1, 1),
    CHAIN: ("Inverse gap bound at d = 100 · log scale", None, 5),
    SID: ("Residual offset for D ≥ 33", 1, 5),
    PATH: ("Power of log n in the edge threshold", 1, 1),
}


def power_label(n):
    return "10" + str(int(n)).translate(str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"))


def _draw_panel(svg, metric, values, labels, step, final, *, left, right, top, base, log=False, title_size=16):
    low, high = min(values), max(values)
    while (high-low)/step > 6:
        step *= 2
    lo, hi = math.floor(low/step), math.ceil(high/step)
    if lo == hi:
        hi += 1

    def y(v):
        return base - (base-top)*(v/step-lo)/(hi-lo)

    n = len(values)
    points = [(left + i*(right-left)/(max(n-1, 1)), y(v)) for i, v in enumerate(values)]

    def text(x, yy, s, anchor="start", css=""):
        svg.append(f'<text x="{x:.2f}" y="{yy:.2f}" text-anchor="{anchor}" '
                   f'class="{css}">{escape(str(s))}</text>')

    css_lbl = "label" if title_size == 16 else "label sublabel"
    text(left, 23, metric, css=css_lbl)
    for j in range(lo, hi+1):
        v = j*step
        yy = y(v)
        lbl = power_label(v) if log else f"{v:g}"
        text(left-13, yy+5.5, lbl, "end")
        if j != lo:
            svg.append(f'<path class="grid" d="M{left} {yy:.2f}H{right}"/>')
        svg.append(f'<path class="axis" d="M{left-5} {yy:.2f}h5"/>')
    svg.append(f'<path class="axis" fill="none" d="M{left} {top-6}V{base}H{right}"/>')
    for i, tick in sorted(labels.items()):
        x = points[i][0]
        svg.append(f'<path class="axis" d="M{x:.2f} {base}v5"/>')
        text(x, base+25, tick, "middle")
    path = f'M{points[0][0]:.2f} {points[0][1]:.2f}'
    for x, yy in points[1:]:
        path += f'L{x:.2f} {yy:.2f}'
    svg.append(f'<path class="line" fill="none" stroke-linejoin="round" stroke-width="2.4" d="{path}"/>')
    for i, (x, yy) in enumerate(points):
        radius = 5 if i == len(points)-1 else 3 if len(points) > 25 else 4
        svg.append(f'<circle class="point" cx="{x:.2f}" cy="{yy:.2f}" r="{radius}"/>')
    text(right+11, points[-1][1]+5, final, css="last")


def _ticks(n, offset=1):
    interval = next(i for i in (1, 2, 5, 10, 20, 50, 100, n) if n <= 9*i)
    ticks = {0: offset, n-1: offset + n - 1}
    for j in range(interval, n, interval):
        if min(j-1, n-j)/max(n-1, 1) >= .08:
            ticks[j-1] = offset + j - 1
    return ticks


def _svg_header(title, width, height):
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" role="img">',
        f'<title>{escape(title)}</title>',
        '<style>',
        'text{font:16px "DejaVu Sans",Arial,sans-serif;fill:#475569;font-variant-numeric:tabular-nums}',
        '.label{font-weight:600;fill:#202936}.sublabel{font-size:14px}.axis{stroke:#788595}.grid{stroke:#dce1e7}',
        '.line{stroke:#2158ad}.point{fill:#2158ad}.last{fill:#174c9e;font-weight:600}',
        '@media(prefers-color-scheme:dark){text{fill:#b6c2ce}.label{fill:#e6edf3}.axis{stroke:#8290a0}',
        '.grid{stroke:#323d48}.line{stroke:#84b9ff}.point,.last{fill:#84b9ff}}',
        '</style>',
    ]


def chart(metric, values, labels, step, final, *, log=False):
    """Draw a self-contained figure for GitHub's light and dark backgrounds."""
    left, right, top, base = 83, 752, 51, 213
    width, height = 880, base + 65
    svg = _svg_header(f"{metric} by result number", width, height)
    _draw_panel(svg, metric, values, labels, step, final, left=left, right=right, top=top, base=base, log=log)
    svg.append(f'<text x="{(left+right)/2:.2f}" y="{base+53:.2f}" text-anchor="middle">Result number</text>')
    return "\n".join(svg + ["</svg>\n"])


def split_chart(title, left_spec, right_spec, *, right_left=525):
    """Draw a two-panel figure split across an imported external Lean record."""
    top, base = 51, 213
    width, height = 880, base + 65
    svg = _svg_header(title, width, height)
    _draw_panel(svg, *left_spec, left=76, right=392, top=top, base=base, title_size=14)
    _draw_panel(svg, *right_spec, left=right_left, right=752, top=top, base=base, title_size=14)
    svg.append(f'<text x="234.00" y="{base+53:.2f}" text-anchor="middle">Result number</text>')
    svg.append(f'<text x="{(right_left+752)/2:.2f}" y="{base+53:.2f}" text-anchor="middle">Result number</text>')
    return "\n".join(svg + ["</svg>\n"])


def graph(k, series):
    splits = [i for i, r in enumerate(series) if i > 0 and r.external]
    if splits:
        cut = splits[-1]
        ext_name = series[cut].external
        s1, s2 = series[:cut], series[cut:]
        p1, p2 = [value(r) for r in s1], [value(r) for r in s2]
        if k == HEIL:
            v1 = [float(v * 10**6) for v in p1]
            v2 = [float(v * 10**6) for v in p2]
            return split_chart(
                "Heilbronn power saving η (split at external record)",
                ("Power saving η (×10⁻⁶)", v1, _ticks(len(s1), 1), .2, fmt(p1[-1] * 10**6, 4)),
                (f"After {ext_name}: η (×10⁻⁶)", v2, _ticks(len(s2), cut + 1), .0002, fmt(p2[-1] * 10**6, 6)),
                right_left=555,
            )
        if k == SUM:
            b1 = Q(192027940818474, 10**14)
            b2 = Q(1920279408184742288, 10**18)
            v1 = [float((v - b1) * 10**15) for v in p1]
            v2 = [float((v - b2) * 10**20) for v in p2]
            return split_chart(
                "3SUM exponent (split at external record)",
                ("Exponent − 1.92027940818474 (×10⁻¹⁵)", v1, _ticks(len(s1), 1), 1, fmt((p1[-1] - b1) * 10**15, 4)),
                (f"After {ext_name}: …42288 + (×10⁻²⁰)", v2, _ticks(len(s2), cut + 1), 1, fmt((p2[-1] - b2) * 10**20, 4)),
            )
    metric, scale, step = AXES[k]
    points = [value(r) for r in series]
    if k == SUM:
        points = [points[0]-v for v in points]
    end = fmt(points[-1], 5)
    if scale is None:
        if "e" in end:
            mantissa, exponent = end.split("e")
            end = mantissa + " × " + power_label(exponent)
        values = [math.log10(float(v)) for v in points]
    else:
        values = [float(v*scale) for v in points]
        end = fmt(points[-1]*scale, 5)
    if k == VDW and points[-1] < Q(1, 8) and end == "0.125":
        end = "< 0.125"
    if k == MAT:
        end = label(series[-1]) if len(label(series[-1])) <= 10 else end
    if k == ZERO:
        end = fmt(points[-1]*100, 6) + "%"
    if k == BLOCK:
        end = str(points[-1])
    return chart(metric, values, _ticks(len(series), 1), step, end, log=scale is None)


def table(k, series):
    lines = [
        f"| # | Date | {METRICS[k][2]} | Δ | What changed |",
        "|---:|---|---:|---:|---|",
    ]
    prev = None
    for r in series:
        if not re.fullmatch("[0-9a-f]{40}", r.commit) or value(r) <= 0:
            raise ValueError(r)
        date.fromisoformat(r.date)
        if prev and (prev.date > r.date or
                     (k != SID and (value(r)-value(prev)) * (1 if k in UP else -1) <= 0)):
            raise ValueError(f"Check order and improvement for {r.commit}")
        result = label(r)
        if r == series[-1]:
            result = f"**{result}**"
        desc = r.description.replace("|", "\\|")
        lines.append(f"| {len(lines)-1} | {r.date} | {result} | {change(prev, r)} | {desc} |")
        prev = r
    body = "\n".join(lines)
    if len(series) > COLLAPSE_THRESHOLD:
        return (
            f"<details>\n"
            f"<summary>History ({len(series)} entries)</summary>\n\n"
            f"{body}\n\n"
            f"</details>"
        )
    return body


def render(rows):
    template = (ROOT / "docs/portfolio.md").read_text()
    notes = (ROOT / "docs/histories.md").read_text()
    texts = dict(part.strip().split("\n", 1) for part in notes.split("## ") if part.strip())
    if set(rows) != set(METRICS) or set(rows) != set(texts):
        raise ValueError("Missing or unknown history")
    multiple = f"{decimal(value(rows[MAT][-1])/value(rows[MAT][0])):,.0f}"
    index = ["| Problem | Current bound | Progress | History |", "|---|---|---|---|"]
    sections = []
    files = {}
    for k, (name, title, unit) in METRICS.items():
        series = rows[k]
        if len({r.commit for r in series}) != len(series):
            raise ValueError("Duplicate commit in " + k)
        n = len(series)
        copy = texts[k].replace("{{value}}", label(series[-1])).replace("{{multiple}}", multiple)
        if "{{percent}}" in copy:
            copy = copy.replace("{{percent}}", fmt(100*value(series[-1]), 6))
        summary, body = copy.split("\n\n", 1)
        index.append(f"| [{name}]({k}/README.md) | {summary} | {progress(k, series)} | [{n} entries](#{k}) |")
        image = f"docs/progress/{k}.svg"
        files[image] = graph(k, series)
        entry = "Audit.lean" if k == SID else "Submission.lean"
        heading = f"### {name}"
        if k != name.lower().replace(" ", "-"):
            heading = f'<a name="{k}"></a>\n\n' + heading
        sections.extend([
            heading,
            body,
            f"[{k}/README.md]({k}/README.md) · [{entry}]({k}/{entry})",
            f"![{title}]({image})",
            table(k, series),
        ])
    dates = [r.date for s in rows.values() for r in s]
    fields = dict(
        date=max(dates),
        multiple=multiple,
        vdw_steps=len(rows[VDW])-1,
        catalan=label(rows[CAT][-1]),
    )
    page = template.replace("{{index}}", "\n".join(index)).replace("{{sections}}", "\n\n".join(sections))
    files["README.md"] = re.sub(r"\{\{(\w+)\}\}", lambda m: str(fields[m[1]]), page)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="Import new literal bounds from committed history")
    parser.add_argument("--check", action="store_true", help="Report stale files without writing")
    args = parser.parse_args()
    rows = defaultdict(list)
    with SOURCE.open(newline="") as f:
        for entry in csv.DictReader(f):
            row = Row(**entry)
            rows[row.problem].append(row)
    if args.scan:
        scan(rows)
    outputs = render(rows)
    if args.scan:
        out = io.StringIO()
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(Row._fields)
        for series in rows.values():
            writer.writerows(series)
        outputs["docs/results.csv"] = out.getvalue()
    stale = []
    for file, content in outputs.items():
        path = ROOT / file
        if not path.exists() or path.read_text() != content:
            stale.append(file)
            if not args.check:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
    if args.check and stale:
        raise SystemExit("Stale files: " + ", ".join(stale))


if __name__ == "__main__":
    main()
