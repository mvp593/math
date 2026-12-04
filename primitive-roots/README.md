# Primitive-root primes at exponent 1

For each integer base other than −1 or a square, the theorem gives a positive
constant `c_b` such that every sufficiently large open interval `(x, 2x)`
contains at least `c_b x / log x` primes for which the base is a primitive
root. This is exponent 1 in the [Big O Speedrun challenge](https://bigospeedrun.com/other/primitive-roots).

The statement is [`PrimitiveRootPrimes.Target`](PrimitiveRootPrimes.lean).
The closed proof is [`archived_sources_prove_target`](xu-port/AcceptedSourcesBridge.lean).
The [audit](xu-port/VerifyTarget.lean) checks its type and rejects transitive
axioms outside `propext`, `Classical.choice` and `Quot.sound`.

## Rebuild

Use Lean 4.34.1 and a checkout of [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Point `LEAN_PACKAGES` to
a directory with that checkout named `mathlib`. A compatible Mathlib
cache can speed up the build. Download the [pinned Bhargava archive](https://raw.githubusercontent.com/bhargavamanjul/FormalizedProofs/03891aa8e37308339d3720334541cf3573162e16/artin_positive_proportion_lean_checked_core.zip)
and set `BHARGAVA_ARCHIVE` to its absolute path.

```sh
LEAN_BIN=/path/to/lean-4.34.1/bin \
LEAN_PACKAGES=/path/to/packages \
BHARGAVA_ARCHIVE=/path/to/artin_positive_proportion_lean_checked_core.zip \
BUILD_DIR=/path/to/new-build-directory \
./review-build.sh --build
```

The script checks the archive, applies its Mathlib API patch, and verifies
the source hashes. The remaining source snapshot is under `review-sources/`.
Omit `--build` to check source availability. Use a new build directory for
an independent build.

The final audit passed locally with the previously compiled dependencies.
A dry run of this publication package found sources for all 4,815 uncached
modules. A separate clean rebuild of the publication package is pending.

## Attribution

The proof uses Manjul Bhargava's sieve archive and Yao Xu's Lean development,
with a strengthened splitting estimate and a bridge to the dyadic bound.
It also uses kimihiro64's Bombieri–Vinogradov development and the libraries
listed in [source notices](sources/notices) and the
[hash inventory](sources/review-inventory.tsv). The exponent-1 result is
already credited to Rogerhu12 on the leaderboard.
