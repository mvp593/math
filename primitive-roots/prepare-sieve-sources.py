#!/usr/bin/env python3
"""Extract the pinned Lean sieve source slice for the local review build."""

import argparse
import csv
import hashlib
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile


def candidate_only(module, source):
    """Drop declarations from the alternative route to the final theorem."""
    if module == "ManuscriptTheorem":
        proof = source.split("/-- The original candidate-prime estimate", 1)[1]
        proof = proof.split("/-- The quantitative manuscript conclusion", 1)[0]
        header = source.split("public import Artin.SourceKummer\n", 1)[0]
        return (
            header + "public import Artin.ManuscriptRough\n\n"
            "@[expose] public section\n\nnamespace Artin\n\n"
            "/-- The original candidate-prime estimate" + proof + "end Artin\n"
        )
    if module == "AnalyticReduction":
        begin = source.index("/-- The actual primes in the dyadic interval")
        header = source[:begin].replace(
            "public import Artin.ConcreteCounting\npublic import Artin.Density",
            "public import Artin.CandidateBridge\n"
            "public import Mathlib.Algebra.BigOperators.Field\n"
            "public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics\n"
            "public import Mathlib.NumberTheory.PrimeCounting",
        )
        header = header[:header.index("/-!")] + header[header.index("@[expose]"):]
        ambient = source[begin:source.index("theorem ambientPrimes_lower_bound")]
        count_start = source.index("/-- The concrete, unweighted candidate count")
        count_end = source.index("/-- The concrete union of small-index obstructions")
        estimate_start = source.index("/-- Intermediate bridge 1")
        estimate_end = source.index("/-- Intermediate bridge 2")
        count = source[count_start:count_end]
        estimate = source[estimate_start:estimate_end]
        return header + ambient + count + estimate + "end Artin\n"
    if module == "OrderExceptions":
        start = source.index("/-- Distinct prime divisors")
        end = source.index("/-- The finite-field order identifies")
        body_start = source.index("open scoped")
        body_end = source.index("/-- The integer whose")
        header = source[:source.index("/-!")] + source[body_start:body_end]
        return header + source[start:end] + "end Artin\n"
    if module == "CandidateSieve":
        start = source.index("/-- The complete fixed-parameter choice")
        end = source.index("/-- Assemble a fixed finite partition")
        return source[:start] + source[end:]
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    inventory = root / "sources/review-inventory.tsv"
    with inventory.open(encoding="utf-8") as stream:
        modules = {
            row["module"].removeprefix("Artin."): row["sha256"]
            for row in csv.DictReader(stream, delimiter="\t")
            if row["origin"] == "bhargava"
        }
    if hashlib.sha256(args.archive.read_bytes()).hexdigest() != (
        "64989cdf9e312e937d43ba8bf983481cafb0780e8022cd32ff024226cf545187"
    ):
        parser.error("archive SHA-256 differs from the pinned source")

    output = root / "sieve-sources"
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        scratch = Path(scratch)
        with ZipFile(args.archive) as archive:
            for module in modules:
                relative = f"Artin/{module}.lean"
                archive.extract(f"artin_lean/{relative}", scratch)
        sources = scratch / "artin_lean"
        subprocess.run(
            ["patch", "--quiet", "-d", sources, "-p1",
             "-i", root / "xu-port/bhargava-review-4341.patch"],
            check=True,
        )
        for module, expected in modules.items():
            path = sources / "Artin" / f"{module}.lean"
            source = path.read_text(encoding="utf-8")
            sliced = candidate_only(module, source)
            if sliced != source:
                path.write_text(sliced, encoding="utf-8")
            if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Unexpected source hash for Artin.{module}")
        output.mkdir(exist_ok=True)
        (output / "Artin").mkdir(exist_ok=True)
        for module in modules:
            relative = f"Artin/{module}.lean"
            (sources / relative).replace(output / relative)
    print(f"Prepared {len(modules)} Lean modules in {output}")


if __name__ == "__main__":
    main()
