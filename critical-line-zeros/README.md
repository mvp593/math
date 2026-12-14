# Simple zeros on the critical line

`Race.bound` in `Submission.lean` proves the cumulative lower bound
`715120912444453 / 1000000000000000` (71.5120912444453%). For every positive ε and all sufficiently large T, the number of simple zeros on the critical line with imaginary part in (0,T] is at least this fraction minus ε times the total count of nontrivial zeros with multiplicity in that interval.

## Certificate

The proof adapts Kristian Muri Knausgård’s [marked9m submission](https://github.com/josusanmartin/riemann/tree/612a5e865d20c07b2252214725dc626e586b93ad/submissions/knausgard-rh-marked9m-simple). It uses six standard tapers and nine marked detectors. Two positive residuals in the constant coordinate can be absorbed by adding columns to Gram factors. Each new column is supported only on that coordinate, so its contribution is a nonnegative diagonal term and all mixed entries are unchanged.

On the 2⁻³² grid the added numerators are `(115405,195,6,3,1,1)` for Y1M and `(93324,265,7,2,1,1,1)` for the class-1 Z2 factor. The sums of squares reduce the residual penalty. `Submission/Marked` contains the resulting integer data, the exact arithmetic checks and their soundness proofs.

The certified distinct proportion is `1715120912444453 / 2000000000000000`. Twice the distinct count is at most the total count plus the simple count. Applying this with error ε/2 yields the stated simple proportion. The vendored proof of RH places these zeros on the critical line.

## Reproduction

With Lean installed through elan, run from the package root

```sh
lake exe cache get && lake build
lake env lean Submission.lean
```

The entry point prints the axioms of `Race.bound`. Large exact arithmetic checks can require substantial memory and time.

Max Petersen (@mvp593) adapted the Lean sources and corrected the certificate. The proof uses Knausgård’s localized method and marked detectors, Anthropic’s Zeta23 development and the compact edition of Levent Alpöge’s GRH development. See `NOTICE` and `LICENSE` for attribution and licensing.
