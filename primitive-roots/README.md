# Primitive-root primes at exponent 1

For each integer base other than −1 or a square, the theorem gives a positive
constant `c_b` such that every sufficiently large open interval `(x, 2x)`
contains at least `c_b x / log x` primes for which the base is a primitive
root. This is exponent 1 in the [Big O Speedrun challenge](https://bigospeedrun.com/other/primitive-roots).

[TrustedStatement.lean](TrustedStatement.lean) defines the scored proposition
`Bound (a : ℚ)` using the exponent `a`. [Submission.lean](Submission.lean)
proves `Target ↔ Bound 1` and exports `Race.bound : Bound 1` from the closed
proof in [AcceptedSourcesBridge.lean](xu-port/AcceptedSourcesBridge.lean).
[SubmissionControls.lean](SubmissionControls.lean) rules out a positive
dyadic bound for the square base 4 and uses Chebyshev's upper bound to prove
`¬ Bound a` for every `a < 1`.

## Rebuild

Use Lean 4.34.1 and a checkout of [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Point `LEAN_PACKAGES` to
a directory with that checkout named `mathlib`. A compatible Mathlib
cache can speed up the build.

If `sieve-sources/` is absent, prepare it once from the pinned Bhargava archive
`artin_positive_proportion_lean_checked_core.zip`.
The preparation checks the archive hash, applies the Mathlib compatibility
patch, and extracts the candidate-sieve modules used by the dyadic proof.
The dyadic proof uses Xu's splitting estimate.

```sh
python3 prepare-sieve-sources.py /path/to/artin_positive_proportion_lean_checked_core.zip
```

```sh
LEAN_BIN=/path/to/lean-4.34.1/bin \
LEAN_PACKAGES=/path/to/packages \
BUILD_DIR=/path/to/new-build-directory \
./review-build.sh --build
```

The build verifies the source hashes and reads the sieve sources directly
from `sieve-sources/`. The remaining source snapshot is under
`review-sources/`. Omit `--build` to check source availability. Use a new
build directory for an independent build.

The [Lean audit](xu-port/VerifyTarget.lean) prints the transitive axioms of
the original endpoint, the scored theorem, and both controls. The sieve
slice and submission were rebuilt with Lean 4.34.1 using cached artifacts
for Mathlib and the other upstream libraries. The audit reported only
`propext`, `Classical.choice`, and `Quot.sound` for all four results.

The archive has no published redistribution license, so the extracted Lean
files are local to each checkout. See [NOTICE.md](NOTICE.md) for licensing
and attribution.

## Attribution

The proof uses Manjul Bhargava's sieve archive and Yao Xu's Lean development,
with a strengthened splitting estimate and a bridge to the dyadic bound.
It also uses kimihiro64's Bombieri–Vinogradov development and the libraries
listed in [source notices](sources/notices) and the
[hash inventory](sources/review-inventory.tsv). The exponent-1 result is
already credited to Rogerhu12 on the leaderboard.
