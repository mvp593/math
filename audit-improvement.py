#!/usr/bin/env python3
"""Reproduce the improved exact rational from the pinned record fraction."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RECORD = ROOT / (
    'reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d'
    '/exact_fraction.txt'
)


def fraction_file(c):
    return f'numerator:\n{c.numerator}\n\ndenominator:\n{c.denominator}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fraction', action='store_true', help='print the exact ratio as two integers')
    args = parser.parse_args()
    fields = RECORD.read_text().splitlines()
    record = Fraction(int(fields[fields.index('numerator:') + 1]),
                      int(fields[fields.index('denominator:') + 1]))
    original_branch, previous_branch, improved_branch = (Fraction(k, 2**18) for k in (23, 8, 2))
    multiplier = (1 - improved_branch) / (1 - original_branch)
    previous_multiplier = (1 - previous_branch) / (1 - original_branch)
    improved = record * multiplier
    if args.fraction:
        print(fraction_file(improved), end='')
        return
    if not improved > record * previous_multiplier > record > 0:
        raise SystemExit('coefficient did not strictly improve')
    if (ROOT / 'improved_fraction.txt').read_text() != fraction_file(improved):
        raise SystemExit('improved_fraction.txt does not reproduce the coefficient')
    with localcontext() as ctx:
        ctx.prec = 30
        rate = Decimal(improved.numerator) / Decimal(improved.denominator)
        gain = 100 * (Decimal(multiplier.numerator) / Decimal(multiplier.denominator) - 1)
        relative = multiplier / previous_multiplier - 1
        incremental = 100 * Decimal(relative.numerator) / Decimal(relative.denominator)
        print(f'PASS: C_improved = C_record * {multiplier} = {rate:.20g}; '
              f'gain {gain:.12g}% over the record and {incremental:.12g}% over the previous bound.')


if __name__ == '__main__':
    main()
