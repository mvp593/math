# A one-sample matroid prophet inequality via robust rank

[Submission.lean](Submission.lean) proves `Race.bound : Bound (1 / 5000000 : ℚ)`.
The guarantee is **2 × 10⁻⁷** of the expected offline optimum for every finite
matroid, with one sample per element. The measurable arrival order may depend
on the samples, live values and the full random seed. The stronger theorem in
[ChenFixedVector](Submission/TightCorner/ChenFixedVector.lean) uses exactly
53n+27 independent fair bits. The [statement](Submission/MatroidProphetStatement.lean)
and [controls](Submission/Controls.lean) are unchanged.

## Proof idea

Keeping just one basis before thinning misses the benefit of many interchangeable
labels. Instead, for each group let z(W) denote its nominal conditional rank sum
when the labels in W are additionally excluded. Certify the minimum of
`z(W) + (4/K)|W|` over all W. The minimum lets us choose W after seeing the tests.

* [GhostLaw](Submission/TightCorner/GhostLaw.lean) and
  [GhostTail](Submission/TightCorner/GhostTail.lean) enlarge the focal guard mask
  **in the analysis only**. A set of ℓ focal deletions is covered with probability
  at least r^ℓ by the auxiliary mask. If a deletion forces a large residual error,
  this gives a tail estimate summing over sizes, not over subsets. The resulting
  geometric series has ratio at most 49/50. The nominal certificate uses the
  κ^j distinct generator choices from the preceding multiplicity argument.
* [Holes](Submission/TightCorner/Holes.lean) bounds the expected number of
  labels not spanned by the tested labels over the layer base by (1−τ)/τ times
  the expected tested rank, by pairing the two values of a single test bit.
  The base may depend on nonfocal tests.
* [SoftThinning](Submission/TightCorner/SoftThinning.lean) deletes exactly the
  union of these unspanned sets across layers. The guard and density rank cost
  is uniform over all deletions. Thus the multiplier in the transfer to final
  tested rank can be as large as `Kτ/(Kτ+4(1−τ))`, not just τ.

The physical mask rates are h=173/256, ρ=143/256 and τ=80/262144 for guards
and tests, with both suppressed on density labels. The virtual rate t=44500/262144
is not used for physical tests. With κ=378, K=3283/8, the proof uses multiplier
7900/262144. The fine-grid maximum branch runs with probability 1/2 on the first
262817 of 33554432 phases, and zero on the others. See the exact definitions in
[Parameters](Submission/TightCorner/Parameters.lean) and
[BranchRetune](Submission/TightCorner/BranchRetune.lean), which supersede older
parameter examples in inherited comments.

## Reproduction

With the pinned Lean toolchain, from this directory run:

```sh
lake exe cache get && lake build
```

The entry point prints the axioms of `Race.bound`: `propext`, `Classical.choice`,
`Quot.sound`. All scalar comparisons for the exported rational are proved in Lean.

## Attribution

This extends Max Petersen's (@mvp593) Lean development, incorporating the
parity-sensitive accounting of Mathing Lab 56 and the subsequent multiplicity
certificate. It follows Qiuyu Chen's *An exact rational certificate for one-sample
matroid prophet inequalities*, based on OpenAI's construction and Ryan Shea's
refinements, and draws on the MultiAgency swarm (darkhipo) scalar certificate.
The bundled Lean sources include the [bottlebrushes snapshot](https://github.com/bottlebrushes/math/tree/b20ff915be8962902ea0ce000f4cf284fd8743fa)
of [OpenAI's development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae).
See [NOTICE](NOTICE) and [LICENSE](LICENSE).
