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


def chart(title, labels, points, ticks, overview=False):
    """Subtract before conversion to float so even 10^-80 differences survive."""
    height = 248 if overview else 158
    left, right, top, bottom = 36, 924, 60, height - 35
    low, high = min(points), max(points)
    coords = [(left + (right-left)*i/(len(points)-1),
               bottom - (bottom-top)*float((v-low)/(high-low))) for i, v in enumerate(points)]
    color, ink = "#50e3c2", "#f1f5fc"
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="960" height="{height}" '
           f'viewBox="0 0 960 {height}" role="img"><title>{escape(title+" · "+labels)}</title>',
           '<rect width="100%" height="100%" rx="14" fill="#101e33"/>',
           '<g font-family="DejaVu Sans, sans-serif">']

    def text(x, y, s, size, fill, anchor="start"):
        svg.append(f'<text x="{x:.1f}" y="{y}" text-anchor="{anchor}" '
                   f'font-size="{size}" fill="{fill}">{escape(s)}</text>')

    text(left, 33, title, 19, ink)
    text(right, 33, labels, 17, color, "end")
    for i in range(3):
        y = top + i*(bottom-top)/2
        svg.append(f'<path d="M{left} {y}H{right}" stroke="#324763" stroke-dasharray="4 5"/>')
    for i, tick in ticks.items():
        x = coords[i][0]
        text(x, height-11, tick, 15, "#c0cee2",
             "start" if not i else "end" if i == len(points)-1 else "middle")
    line = " ".join(f"{x:.2f},{y:.2f}" for x, y in coords)
    svg.append(f'<polygon points="{left},{bottom} {line} {right},{bottom}" fill="#50e3c2" opacity=".10"/>')
    svg.append(f'<polyline points="{line}" fill="none" stroke="{color}" stroke-width="3" stroke-linejoin="round"/>')
    for i, (x, y) in enumerate(coords):
        end = i in (0, len(points)-1)
        svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{5 if end else 3}" fill="{ink if end else color}"/>')
        if overview and i in ticks and not end:
            text(x, round(y)-11, str(points[i]), 15, ink, "middle")
    return "\n".join(svg + ["</g></svg>\n"])


def graph(k, series):
    points = [value(r) for r in series]
    title = METRICS[k][1]
    if k in (SUM, DFT):
        points = [points[0]-p for p in points]
        title = "Cumulative reduction in " + ("exponent" if k == SUM else "coefficient")
    def short(q):
        if k == VDW and q > Q(12499999999, 10**11):
            return "< 0.125"
        return fmt(q, 7)
    labels = short(points[0]) + "  →  " + short(points[-1])
    if k in (MAT, CHAIN):
        title += "  ·  log scale"
        points = [math.log10(float(p)) for p in points]
    n = len(series)
    ticks = {0: "First result", n-1: f"Result {n}"}
    if n >= 6:
        ticks.update({i: str(i+1) for i in range(n//4, n-1, n//4) if i < .88*n})
    return chart(title, labels, points, ticks)


def timeline(rows):
    dates = sorted(date.fromisoformat(r.date) for group in rows.values() for r in group)
    count = (dates[-1]-dates[0]).days + 1
    days = [dates[0] + timedelta(days=i) for i in range(count)]
    points = [sum(d <= day for d in dates) for day in days]
    ticks = {i: day.strftime("%d %b") for i, day in enumerate(days)
             if i in (0, count-1) or (i % max(2, count//6) == 0 and i < count-2)}
    return chart("Cumulative milestones by commit date",
                 f"{len(dates)} results across {len(rows)} histories", points, ticks, True)


def table(k, series):
    lines = [f"| Commit date | {METRICS[k][2]} | Change | Source |", "|---|---:|---:|---|"]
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
        lines.append(f"| {r.date} | {result}{note} | {change(prev, r)} | {source} |")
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
