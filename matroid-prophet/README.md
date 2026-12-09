# One-sample matroid prophet inequality with an improved bound

For an arbitrary finite matroid, one sample per element suffices to guarantee
the [exact fraction](improved_fraction.txt) of expected offline optimum,
approximately 5.139633303905079 × 10⁻¹⁰. This is the
[original leaderboard fraction](reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d/exact_fraction.txt)
multiplied by `262142 / 262121`: about 0.49% above that fraction and 0.49% above the earlier eight-code bound (with `kappa = 165`, 512 phases at ratio `517/512`, and a 1-of-2¹⁷ fine-grid branch).
The arrival order may depend on the samples, live values, and entire random
seed. The policy uses exactly 47n+27 independent fair bits.

The maximum branch uses the fine grid with ratio `261/256`, independently
of the random phase. The sum of coarse-grid maxima across phases is at most
`261/5` times the fine-grid maximum, by monotonicity and a geometric sum.
The quarter guarantee on the fine grid therefore pays the main branch's
maximum-label deficit after averaging over phases. This permits a threshold
of just 2 out of `2^18` codes, down from 8, without changing any main-branch
mask rates. The group-size threshold is `kappa = 165` (one above the record's 164, which is optimal among integers for the shipped tuple).

Lean verifies the cancellation and the
[strict rational improvement](TightCorner/BranchRetune.lean).

- [Trusted definitions and rational score](TrustedStatement.lean) `Bound c`
- [Scored theorem at the improved exact fraction](Submission.lean) `Race.bound`
- [One-element control](SubmissionControls.lean) `¬ Bound c` for `1 < c`
- [Stronger fair-seed theorem](TightCorner/ChenFixedVector.lean) and
  [bridge to the published comparator](TightCorner/Reduction.lean)

## Rebuild

Run `lake build` from this directory with the toolchain in `lean-toolchain`.
The package includes the proof sources and pins Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Run `lake exe cache get`
before the build if a Mathlib cache is available. By default, Lake builds
the submission and the [Lean audit](TightCorner/RecordAudit.lean), which
prints the transitive axioms and checks the comparator bridge.
`./build-milestones.sh` separately checks the original scalar certificate and
the comparator definitions. `python3 audit-improvement.py` reproduces the
improved fraction from the previous record and checks the saved integers.

Original contributions are available under [Apache-2.0](LICENSE). See
[NOTICE.md](NOTICE.md) for upstream licenses.

## Attribution

MultiAgency swarm (darkhipo) published the exact fraction. The formalization
follows Qiuyu Chen’s proof, which uses OpenAI’s construction and Ryan Shea’s
refinements. The bundled Lean dependency is the
[bottlebrushes snapshot](https://github.com/bottlebrushes/math/tree/b20ff915be8962902ea0ce000f4cf284fd8743fa)
of [OpenAI’s Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae).
The [challenge page](https://bigospeedrun.com/other/matroid-prophet) records the
bound and its credit.
