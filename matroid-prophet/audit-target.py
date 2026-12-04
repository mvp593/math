#!/usr/bin/env python3
"""Audit that the parameterized bridge preserves the trusted comparator assumptions."""
from pathlib import Path
import hashlib
import re

trusted_path = Path("reference/lean/ComparatorChallenges/MatroidProphet.lean")
trusted_bytes = trusted_path.read_bytes()
expected_sha256 = "2bdb8a904832c5bc8e380d85951cca6f7cf535fc0c882b2b41384c2197dcadfa"
if hashlib.sha256(trusted_bytes).hexdigest() != expected_sha256:
    raise SystemExit("trusted comparator file hash differs from audited upstream commit")
trusted = trusted_bytes.decode()
bridge = Path("TightCorner/Reduction.lean").read_text()

def definition(src: str, name: str) -> str:
    m = re.search(rf"^def {re.escape(name)}(?:\.|\s)[^\n]*: Prop :=.*?(?=^(?:theorem|/--|end\b))", src, re.M | re.S)
    if not m:
        raise SystemExit(f"cannot locate proposition {name}")
    return m.group(0).rstrip()

model_path = "lean/OAI/Probability/MatroidProphet/Model.lean"
models = [Path(root, model_path) for root in ("reference", "sources/bottlebrushes")]
def model_declarations(src: str) -> str:
    if "abbrev Weights " not in src or "def OneSampleChallenge." not in src:
        raise SystemExit("cannot find audited model declaration block")
    return src.split("abbrev Weights ", 1)[1].split("def OneSampleChallenge.", 1)[0]

upstream = definition(trusted, "OneSampleChallenge")
for path in models:
    model = path.read_text()
    if model_declarations(trusted) != model_declarations(model):
        raise SystemExit(f"model declarations differ from the trusted comparator: {path}")
    if definition(model, "OneSampleChallenge") != upstream:
        raise SystemExit(f"model challenge differs from the trusted comparator: {path}")
parameterized = definition(bridge, "OneSampleAtAnySeed")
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
final = Path("TightCorner/ChenFixedVector.lean").read_text()
if not re.search(
    r"^namespace OAI\.MatroidProphet\s+.*?^theorem oneSample_matroid_prophet_record\s*:\s*"
    r"OneSampleAt \(TightCorner\.recordRatio : ℝ\) :=",
    final, re.M | re.S,
):
    raise SystemExit("final theorem is not declared at the exact record target")
print("PASS: Lean recordRatio numerator/denominator match the pinned exact_fraction.txt.")
print("PASS: OneSampleAtAnySeed preserves the trusted OneSampleChallenge hypotheses and conclusion,\n"
      "      changing only the guarantee coefficient to c.")
print("PASS: model declarations match the trusted comparator, including pairedCoordinates, Feasible, and reward.")
print("PASS: OneSampleAt differs only in the coefficient and requiring exactly 47n+27 independent fair bits.")
print("PASS: the final declaration and fixed-vector bridge target recordRatio (Lean check is separate).")
