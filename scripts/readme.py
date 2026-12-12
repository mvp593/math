"""Render README and SVGs with Python 3.10+. See docs/README.md."""
import argparse
import csv
import io
import math
import re
import subprocess
from collections import defaultdict, namedtuple
from datetime import date, timedelta
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path
from xml.sax.saxutils import escape

getcontext().prec = 105
ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/results.csv"
Row = namedtuple("Row", "problem date commit value note")
VDW, MAT, CAT, SUM, ZERO, HEIL, AVG, DFT, BLOCK, GRID, CHAIN, SID, PATH = (
    "van-der-waerden matroid-prophet catalan 3sum critical-line-zeros "
    "heilbronn-triangle average-sensitivity exact-dft block-sensitivity "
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
    DFT: ("Exact DFT", "Exponential coefficient", "C"),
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


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def scan(rows):
    """Opt-in import for packages exporting a literal rational in Race.bound."""
    for key in (CAT, MAT, ZERO, SUM, HEIL, AVG, DFT, VDW):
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
                print("New result", key, day, sha)
                rows[key].append(Row(key, day, sha, str(value), ""))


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
    if k in (AVG, DFT):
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
        return "Baseline"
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
    DFT: ("Reduction in the coefficient since result 1  (×10⁻⁸⁰)", 10**80, .5),
    BLOCK: ("Separation exponent α", 1, .04),
    GRID: ("Edges in the final grid", 1, 1),
    CHAIN: ("Inverse gap bound at d = 100 · log scale", None, 5),
    SID: ("Residual offset for D ≥ 33", 1, 5),
    PATH: ("Power of log n in the edge threshold", 1, 1),
}


def power_label(n):
    return "10" + str(int(n)).translate(str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"))


def chart(metric, values, labels, step, final, *, log=False, overview=False):
    """Draw a self-contained figure for GitHub's light and dark backgrounds."""
    left, right, top = 83, 752, 51
    base = 254 if overview else 213
    width, height = 880, base + 65
    low, high = min(values), max(values)
    while (high-low)/step > 6:
        step *= 2
    lo, hi = math.floor(low/step), math.ceil(high/step)
    if lo == hi:
        hi += 1

    def y(v):
        return base - (base-top)*(v/step-lo)/(hi-lo)

    points = [(left + i*(right-left)/(len(values)-1), y(v)) for i, v in enumerate(values)]
    xlabel = "Commit date" if overview else "Result number"
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" role="img">',
           f'<title>{escape(metric)} by {xlabel.lower()}</title>',
           '<style>',
           'text{font:16px "DejaVu Sans",Arial,sans-serif;fill:#475569;font-variant-numeric:tabular-nums}',
           '.label{font-weight:600;fill:#202936}.axis{stroke:#788595}.grid{stroke:#dce1e7}',
           '.line{stroke:#2158ad}.point{fill:#2158ad}.last{fill:#174c9e;font-weight:600}',
           '@media(prefers-color-scheme:dark){text{fill:#b6c2ce}.label{fill:#e6edf3}.axis{stroke:#8290a0}',
           '.grid{stroke:#323d48}.line{stroke:#84b9ff}.point,.last{fill:#84b9ff}}',
           '</style>']

    def text(x, y, s, anchor="start", css=""):
        svg.append(f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" '
                   f'class="{css}">{escape(str(s))}</text>')

    text(left, 23, metric, css="label")
    for j in range(lo, hi+1):
        v = j*step
        yy = y(v)
        label = power_label(v) if log else f"{v:g}"
        text(left-13, yy+5.5, label, "end")
        if j != lo:
            svg.append(f'<path class="grid" d="M{left} {yy:.2f}H{right}"/>')
        svg.append(f'<path class="axis" d="M{left-5} {yy:.2f}h5"/>')
    svg.append(f'<path class="axis" fill="none" d="M{left} {top-6}V{base}H{right}"/>')
    for i, tick in sorted(labels.items()):
        x = points[i][0]
        svg.append(f'<path class="axis" d="M{x:.2f} {base}v5"/>')
        text(x, base+25, tick, "middle")
    text((left+right)/2, base+53, xlabel, "middle")
    path = f'M{points[0][0]} {points[0][1]:.2f}'
    for x, yy in points[1:]:
        path += f'H{x:.2f}V{yy:.2f}' if overview else f'L{x:.2f} {yy:.2f}'
    svg.append(f'<path class="line" fill="none" stroke-linejoin="round" stroke-width="2.4" d="{path}"/>')
    for i, (x, yy) in enumerate(points):
        radius = 5 if i == len(points)-1 else 3 if len(points) > 25 else 4
        svg.append(f'<circle class="point" cx="{x:.2f}" cy="{yy:.2f}" r="{radius}"/>')
    text(right+13, points[-1][1]+5, final, css="last")
    return "\n".join(svg + ["</svg>\n"])


def graph(k, series):
    metric, scale, step = AXES[k]
    points = [value(r) for r in series]
    if k in (SUM, DFT):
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
    n = len(series)
    interval = next(i for i in (1, 2, 5, 10, 20, 50, 100, n) if n <= 9*i)
    ticks = {0: 1, n-1: n}
    for j in range(interval, n, interval):
        if min(j-1, n-j)/(n-1) >= .055:
            ticks[j-1] = j
    return chart(metric, values, ticks, step, end, log=scale is None)


def timeline(rows):
    dates = sorted(date.fromisoformat(r.date) for group in rows.values() for r in group)
    count = (dates[-1]-dates[0]).days + 1
    days = [dates[0] + timedelta(days=i) for i in range(count)]
    points = [sum(d <= day for d in dates) for day in days]
    interval = math.ceil((count-1)/7)
    ticks = {i: f"{day.day} {day:%b}" for i, day in enumerate(days)
             if i == count-1 or (i % interval == 0 and count-1-i >= interval*.75)}
    return chart("Cumulative results across all tracked problems",
                 points, ticks, 50, str(points[-1]), overview=True)


def table(k, series):
    lines = [f"| # | Commit date | {METRICS[k][2]} | Change | Source |", "|---:|---|---:|---:|---|"]
    prev = None
    for r in series:
        if not re.fullmatch("[0-9a-f]{40}", r.commit) or value(r) <= 0:
            raise ValueError(r)
        date.fromisoformat(r.date)
        if prev and (prev.date > r.date or
                     (k != SID and (value(r)-value(prev)) * (1 if k in UP else -1) <= 0)):
            raise ValueError(f"Check order and improvement for {r.commit}")
        note = " · " + r.note if r.note and k not in (SID, CHAIN) else ""
        result = label(r)
        if r == series[-1]:
            result = f"**{result}**"
        source = f"[{r.commit[:8]}]({GITHUB}{r.commit})"
        lines.append(f"| {len(lines)-1} | {r.date} | {result}{note} | {change(prev, r)} | {source} |")
        prev = r
    body = "\n".join(lines)
    if len(series) > 8:
        return (f"<details>\n<summary>Show all {len(series)} results and changes</summary>"
                f"\n\n{body}\n\n</details>")
    return body


def render(rows):
    template = (ROOT / "docs/portfolio.md").read_text()
    notes = (ROOT / "docs/histories.md").read_text()
    texts = dict(part.strip().split("\n", 1) for part in notes.split("## ") if part.strip())
    if set(rows) != set(METRICS) or set(rows) != set(texts):
        raise ValueError("Missing or unknown history")
    index = ["| Problem | Result in this repository | History |", "|---|---|---:|"]
    sections = []
    files = {}
    for k, (name, title, unit) in METRICS.items():
        series = rows[k]
        if len({r.commit for r in series}) != len(series):
            raise ValueError("Duplicate commit in " + k)
        n = len(series)
        copy = texts[k].replace("{{value}}", label(series[-1]))
        if "{{percent}}" in copy:
            copy = copy.replace("{{percent}}", fmt(100*value(series[-1]), 10))
        summary, body = copy.split("\n\n", 1)
        index.append(f"| [{name}]({k}/README.md) | {summary} | [{n} entries](#{k}) |")
        image = f"docs/progress/{k}.svg"
        files[image] = graph(k, series)
        entry = "Audit.lean" if k == SID else "Submission.lean"
        heading = f"### {name}"
        if k != name.lower().replace(" ", "-"):
            heading = f'<a name="{k}"></a>\n\n' + heading
        sections.extend([heading, body,
                         f"[Proof and credits]({k}/README.md) · [Lean entry point]({k}/{entry}) · [Index](#proof-index)",
                         f"![{title} across {n} results]({image})", table(k, series)])
    dates = [r.date for s in rows.values() for r in s]
    more = template.split("### Other proof")[1].split("## Result histories")[0].count("\n- **[")
    fields = dict(packages=len(rows)+more, histories=len(rows), steps=len(dates)-len(rows),
                  date=max(dates), first=min(dates),
                  multiple=f"{decimal(value(rows[MAT][-1])/value(rows[MAT][0])):,.0f}",
                  vdw_steps=len(rows[VDW])-1, catalan=label(rows[CAT][-1]))
    page = template.replace("{{index}}", "\n".join(index)).replace("{{sections}}", "\n\n".join(sections))
    files["README.md"] = re.sub(r"\{\{(\w+)\}\}", lambda m: str(fields[m[1]]), page)
    files["docs/progress/overview.svg"] = timeline(rows)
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
