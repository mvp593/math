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

Use the Lean 4.34.1 toolchain in `lean-toolchain` and the
[Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
in `lake-manifest.json`. Run this from the package root with the pinned
Mathlib dependencies available.

```sh
lake build
```

Lake selects `VerifyTarget` by default. The candidate-sieve modules are in
[Artin/](Artin/). For an optional source-inventory check, use
`review-build.sh` with `LEAN_BIN`, `LEAN_PACKAGES`, and `BUILD_DIR` set.

The [Lean audit](xu-port/VerifyTarget.lean) prints the transitive axioms of
the original endpoint, the scored theorem, and both controls. The sieve
slice and submission were rebuilt with Lean 4.34.1 using cached artifacts
for Mathlib and the other upstream libraries. The audit reported only
`propext`, `Classical.choice`, and `Quot.sound` for all four results.

## Attribution

The proof combines the [candidate sieve](NOTICE.md) with Yao Xu's Lean
development and a strengthened splitting estimate.
It also uses kimihiro64's Bombieri–Vinogradov development and the libraries
listed in [source notices](sources/notices) and the
[hash inventory](sources/review-inventory.tsv). The exponent-1 result is
already credited to Rogerhu12 on the leaderboard.
