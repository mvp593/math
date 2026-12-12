# Lean 4 Mathematical Bounds

Machine-checked bounds and record proofs by [Max Petersen](https://github.com/mvp593) for [Big O Speedrun](https://bigospeedrun.com/).

## Results

{{index}}

### Other packages

| Problem | Result | Notes |
|---|---|---|
| [Primitive-root primes](primitive-roots/README.md) | Optimal exponent 1 | $\ge c_b x/\log x$ primes in $(x,2x)$ for $b \neq -1, k^2$; [matching obstruction](primitive-roots/SubmissionControls.lean). Credits Rogerhu12. |
| [Snaky](snaky/README.md) | 18 Maker moves | [1,973-card certificate](snaky/Submission.lean) lifting Nándor Sieben’s strategy to $\mathbb{Z}^2$ ([verifier](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)). |
| [Deterministic integer factoring](integer-factoring/README.md) | $2^{b^{2/3+\varepsilon}}$ steps | Single finite-alphabet TM2 computing the least prime factor of a $b$-bit integer ([Submission.lean](integer-factoring/Submission.lean)). |
| [Busy Beaver and ZFC](busy-beaver-zfc/zf191/README.md) | 191 states | ZF191 (one state fewer than James Chang’s ZF192), assuming arithmetic soundness. |
| [Integers in $\mathbb{Q}$](z-diophantine-in-q/README.md) | Conditional | Checks José Brox’s v45 quartic (257 variables, 3,679 monomials) modulo three explicit premises. |

## Progression

{{sections}}

## Build & Cite

Each directory is a self-contained Lean 4 package (see its README for the pinned toolchain, Mathlib revision, and upstream credits). Most expose the scored theorem in `Submission.lean`:

```sh
cd <problem>
lake exe cache get && lake build
```

Browse `main` for the full collection; per-problem branches exist only for verifiers that require package files at the repository root.

Original work is licensed under [Apache 2.0](LICENSE) (see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff)); upstream files retain their own licenses. Please credit Max Petersen ([@mvp593](https://github.com/mvp593)) and the upstream authors named in each package.
