#!/usr/bin/env python3
"""Check the HANDOFF §2 tuple against the requested shipped exact coefficient."""
from decimal import Decimal, localcontext
from fractions import Fraction
import importlib.util
from pathlib import Path

record = Path("reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d")
spec = importlib.util.spec_from_file_location("record_check", record / "check_C.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
lines = (record / "exact_fraction.txt").read_text().splitlines()
i = lines.index("numerator:")
target = Fraction(int(lines[i + 1]), int(lines[i + 4]))

def coefficient(params):
    x = checker.build(params)
    return x["C_of"](x["B"])

shipped = coefficient(checker.PARAMS)
historical = coefficient(checker.RANK1_PARAMS)
assert shipped == target, "Lean's shipped scalar tuple is not the exact_fraction.txt target"
assert historical != target, "expected historical HANDOFF tuple to differ from shipped target"
def decimal_string(value: Fraction) -> str:
    # Avoid binary-float rounding: the exact requested coefficient is very close to
    # the incumbent, so the displayed digits must agree with exact_fraction.txt.
    with localcontext() as ctx:
        ctx.prec = 25
        return f"{Decimal(value.numerator) / Decimal(value.denominator):.19g}"

print(f"PASS: shipped tuple has exact target C(B) = {decimal_string(shipped)}")
print(f"CONFIRMED SPEC CONFLICT: historical HANDOFF §2 tuple has C(B) = {decimal_string(historical)}")
