"""Build the Lean import closure of the two audits."""
from pathlib import Path
import re
import subprocess

root = Path("lean")
build = Path(".build")
built = {}


def compile_module(name):
    if name in built:
        return built[name]
    stem = Path(*name.split("."))
    source = root / stem.with_suffix(".lean")
    target = build / stem.with_suffix(".olean")
    imports = re.findall(r"^(?:public +)?import +(\S+)", source.read_text(), re.M)
    dependencies = [
        compile_module(dep)
        for dep in imports
        if (root / Path(*dep.split(".")).with_suffix(".lean")).is_file()
    ]
    newest_input = max(path.stat().st_mtime_ns for path in [source, *dependencies])
    if not target.exists() or target.stat().st_mtime_ns < newest_input:
        target.parent.mkdir(parents=True, exist_ok=True)
        print(name, flush=True)
        warning_options = [] if name.startswith("OAI.") else ["-DwarningAsError=true"]
        subprocess.run(
            ["lean", "--root=lean", *warning_options, "-o", str(target), str(source)],
            check=True,
        )
    built[name] = target
    return target


for audit in ("Axioms", "PartialAudit"):
    for dependency in re.findall(r"^import +(\S+)", (root / f"{audit}.lean").read_text(), re.M):
        compile_module(dependency)
