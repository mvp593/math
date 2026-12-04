#!/usr/bin/env python3
"""Audit that the parameterized bridge preserves the trusted comparator assumptions."""
from pathlib import Path
import hashlib
import re
from fractions import Fraction

trusted = Path("TrustedStatement.lean").read_text()
upstream_block = "abbrev Weights " + trusted.split("abbrev Weights ", 1)[1].split(
    "def OneSampleAtAnySeed.", 1
)[0]
expected_sha256 = "1e1cebc26948c0d947cd13dbb29862490f68cf92c1140c052fb417a10252ea7c"
if hashlib.sha256(upstream_block.encode()).hexdigest() != expected_sha256:
    raise SystemExit("trusted definitions differ from the audited upstream comparator")
bridge = Path("TightCorner/Reduction.lean").read_text()

def definition(src: str, name: str) -> str:
    m = re.search(rf"^def {re.escape(name)}(?:\.|\s)[^\n]*: Prop :=.*?(?=^(?:def|theorem|/--|end\b))", src, re.M | re.S)
    if not m:
        raise SystemExit(f"cannot locate proposition {name}")
    return m.group(0).rstrip()

upstream = definition(trusted, "OneSampleChallenge")
parameterized = definition(trusted, "OneSampleAtAnySeed")
expected = upstream.replace("OneSampleChallenge", "OneSampleAtAnySeed")
expected = expected.replace("def OneSampleAtAnySeed.{u} :", "def OneSampleAtAnySeed.{u} (c : ℝ) :")
expected = expected.replace("((2 : ℝ) ^ 310)⁻¹ *", "c *")
if parameterized != expected:
    import difflib
    print("".join(difflib.unified_diff(expected.splitlines(True), parameterized.splitlines(True),
                                      fromfile="trusted statement parameterized", tofile="bridge")))
    raise SystemExit("statement assumptions differ")

# The leaderboard statement additionally fixes the exact record seed length and unbiased
# product law, as required by exact-record/PROOF.md Theorem 1.
leaderboard = definition(bridge, "OneSampleAt")
seed_binder = "∃ (bits : ℕ) (ν : Measure (Seed bits)), IsProbabilityMeasure ν ∧"
fair_seed_binder = (
    "∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 47 * n + 27 ∧\n"
    "      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))\n"
    "        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧"
)
expected_leaderboard = expected.replace("def OneSampleAtAnySeed.", "def OneSampleAt.")
if expected_leaderboard.count(seed_binder) != 1:
    raise SystemExit("cannot locate unique trusted seed binder")
expected_leaderboard = expected_leaderboard.replace(seed_binder, fair_seed_binder, 1)
if leaderboard != expected_leaderboard:
    raise SystemExit("OneSampleAt differs from trusted statement beyond the coefficient and exact seed")
fixed_vector = definition(bridge, "FixedVectorAt")
if fair_seed_binder not in fixed_vector:
    raise SystemExit("FixedVectorAt omits exact fair-seed requirements")

# Check that the conditional reduction is stated at the exact certificate fraction and
# concludes the exact leaderboard proposition, rather than a generic coefficient result.
target_bridge = Path("TightCorner/TargetBridge.lean").read_text()
exact_target = re.search(
    r"theorem exact_target_from_fixed_vector\s*\(h : FixedVectorAt \(TightCorner\.recordRatio : ℝ\)\)\s*:\s*OneSampleAt \(TightCorner\.recordRatio : ℝ\)",
    target_bridge,
)
if not exact_target:
    raise SystemExit("exact target bridge does not use recordRatio on both sides")
scalar = Path("TightCorner/ExactFraction.lean").read_text()
if not re.search(r"theorem coeff_eq_recordRatio\s*:\s*coeff B = recordRatio", scalar):
    raise SystemExit("exact coefficient certificate is not connected to recordRatio")
ratio_match = re.search(r"def recordRatio : ℚ :=\s*([0-9]+)\s*/\s*([0-9]+)", scalar)
if not ratio_match:
    raise SystemExit("cannot parse the Lean recordRatio numerator and denominator")
lean_ratio = (int(ratio_match.group(1)), int(ratio_match.group(2)))
record_fraction = Path(
    "reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d/exact_fraction.txt"
).read_text().splitlines()
try:
    i = record_fraction.index("numerator:")
    trusted_ratio = (int(record_fraction[i + 1]), int(record_fraction[i + 4]))
except (ValueError, IndexError):
    raise SystemExit("cannot parse the pinned exact-record exact_fraction.txt")
if lean_ratio != trusted_ratio:
    raise SystemExit("Lean recordRatio differs from the pinned exact-record fraction")
improved_lines = Path("improved_fraction.txt").read_text().splitlines()
improved_ratio = (int(improved_lines[improved_lines.index("numerator:") + 1]),
                  int(improved_lines[improved_lines.index("denominator:") + 1]))
expected_improved = Fraction(*trusted_ratio) * Fraction(262136, 262121)
if improved_ratio != (expected_improved.numerator, expected_improved.denominator):
    raise SystemExit("improved_fraction.txt differs from the exact improvement")
submission = Path("Submission.lean").read_text()
score = re.search(r"theorem bound : Bound \(\s*([0-9]+)\s*/\s*([0-9]+)\)", submission)
if not score or (int(score[1]), int(score[2])) != improved_ratio:
    raise SystemExit("Race.bound differs from the improved exact fraction")
final = Path("TightCorner/ChenFixedVector.lean").read_text()
if not re.search(
    r"^namespace OAI\.MatroidProphet\s+.*?^theorem oneSample_matroid_prophet_record\s*:\s*"
    r"OneSampleAt \(TightCorner\.recordRatio : ℝ\) :=",
    final, re.M | re.S,
):
    raise SystemExit("original theorem is not declared at the exact record target")
if not re.search(
    r"^theorem oneSample_matroid_prophet_improved\s*:\s*OneSampleAt \(TightCorner\.improvedRatio : ℝ\) :=",
    final, re.M,
):
    raise SystemExit("final theorem is not declared at the improved exact target")
print("PASS: Lean recordRatio numerator/denominator match the pinned exact_fraction.txt.")
print("PASS: Race.bound targets the reduced exact fraction in improved_fraction.txt.")
print("PASS: OneSampleAtAnySeed preserves the trusted OneSampleChallenge hypotheses and conclusion,\n"
      "      changing only the guarantee coefficient to c.")
print("PASS: model declarations match the trusted comparator, including pairedCoordinates, Feasible, and reward.")
print("PASS: OneSampleAt differs only in the coefficient and requiring exactly 47n+27 independent fair bits.")
print("PASS: the fair-seed theorem targets improvedRatio (Lean check is separate).")
