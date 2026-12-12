# Mathematical bounds and Lean 4 proofs

**[Max Petersen](https://github.com/mvp593)** · [Big O Speedrun](https://bigospeedrun.com/) · [Proof index](#proof-index) · [Result histories](#result-histories) · [Reproduce and cite](#reproduce-and-cite)

**{{packages}} problems** · **{{steps}} improvements and extensions** across **{{histories}} tracked histories** · Updated {{date}}

## Highlights

- **[One sample per element](#matroid-prophet).** The matroid policy guarantees about **{{multiple}}×** the expected reward fraction of the first certificate here. Even an adversary who sees the samples, live values and random seed can choose the arrival order.
- **[Every fixed coefficient below 1/8](#van-der-waerden).** A sequence of {{vdw_steps}} refinements starting at 1/9 led to a single theorem for all real $c < 1/8$. For each such $c$, one threshold works across every number of colours.
- **[Catalan’s constant](#catalan).** The upper bound on the irrationality measure fell from **270 to {{catalan}}**. The proof also excludes rational approximations at the endpoint itself for all sufficiently large denominators.

![Cumulative milestones in the tracked histories, from {{first}} to {{date}}](docs/progress/overview.svg)

> **Browse `main` for the full collection.** Each problem branch is intended to mirror its folder on `main`. The branches exist only because some verifiers require the package files at the repository root.

## Proof index

Each problem name opens its proof package. The history links lead to dated bounds, changes and the exact commits behind them.

{{index}}

### Other proof packages

- **[Primitive-root primes](primitive-roots/README.md) · optimal exponent.** For each integer base other than −1 or a perfect square, sufficiently large intervals $(x,2x)$ contain at least $c_b x/\log x$ such primes. The [matching obstruction](primitive-roots/SubmissionControls.lean) excludes every exponent below 1. The package credits Rogerhu12 for the leaderboard result.
- **[Snaky](snaky/README.md) · 18 Maker moves.** A [1,973-card certificate](snaky/Submission.lean) carries Nándor Sieben’s strategy to the infinite square lattice. The proof handles Breaker replies outside the region used to generate the cards. [Verifier report](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)
- **[Deterministic integer factoring](integer-factoring/README.md) · one Turing machine.** A finite-alphabet TM2 machine computes the least prime factor of a binary input in at most $2^{b^{2/3+\varepsilon}}$ steps for every $\varepsilon>0$ and sufficiently large bit length $b$. [Theorem](integer-factoring/Submission.lean)
- **[Busy Beaver and ZFC](busy-beaver-zfc/zf191/README.md) · 191 states.** ZF191 removes one state from James Chang’s ZF192. The independence argument assumes arithmetic soundness. The package includes [Lean certificates](busy-beaver-zfc/zf191/kernel/BlankFrame.lean), a [machine table](busy-beaver-zfc/zf191/zf191.tm) and an independent auditor. Smaller machines are known.
- **[Integers in the rationals](z-diophantine-in-q/README.md) · conditional.** The formalization checks José Brox’s v45 quartic with **257 variables and 3,679 monomials**. The defining equivalence still depends on three explicit mathematical premises.

## Result histories

The first row of each table is the repository baseline. Each subsequent row records a new bound, a stronger certificate or a wider range. Dates come from Git commits. Repackaging, repeated scores and branch mirrors count once. The totals describe this repository’s progress, independent of leaderboard rank or verifier acceptance.

Changes compare consecutive entries in the units shown. The calculations use [exact rational values](docs/results.csv) before rounding. For example, `3e-20` means $3\times10^{-20}$. The horizontal axis in each problem chart matches the numbered rows below it. Expand the longer tables to see every date, value and commit.

{{sections}}

## Reproduce and cite

Open the package README for its pinned Lean version, dependencies, build commands and source credits. Most packages expose the scored theorem in `Submission.lean`. For a historical result, follow its commit link and use the instructions at that revision.

**Selected verifier records** · [3SUM, earlier exponent](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358) · [Catalan, 267.82628085](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843) · [30-edge grid](https://github.com/bigospeedrun/verifier/issues/257) · [Van der Waerden](https://github.com/bigospeedrun/verifier/issues/342)

Please credit **Max Petersen ([@mvp593](https://github.com/mvp593))** and the upstream authors named in each package. See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE). Original contributions are licensed under [Apache 2.0](LICENSE) unless otherwise specified. Retain the NOTICE file and applicable attribution headers in redistributions. Upstream files retain their own licences and credits.

[How this page is generated](docs/README.md) · [Back to the proof index](#proof-index)
