# One-sample matroid prophet inequality via geometric decay of candidate overload

[Submission.lean](Submission.lean) proves `Race.bound : Bound (1 / 50000 : ℚ)`.
For every finite matroid the policy guarantees **one part in 50,000** of the expected
offline optimum. It uses one sample per element. The measurable adversarial order
may depend on the samples, all live values and the entire random seed. The stronger
[one-sample theorem](Submission/TightCorner/ChenFixedVector.lean) uses 53n+27
independent fair bits. The [statement](Submission/MatroidProphetStatement.lean)
and [controls](Submission/Controls.lean) are unchanged.

## Proof idea

Use nearly the **entire candidate weight** as the comparison, rather than
just the surviving offline greedy set. The comparison set need not be
independent. It is only used in the analysis and is not accepted by the rule.

* [FloodBasic](Submission/TightCorner/FloodBasic.lean) studies the maximum
  over flats of `|U ∩ F| − j rank(F)`, for a single level's candidates U.
  In priority order the maximum can increase only if the new label belongs
  to the largest maximizing flat for the already scanned candidates.
* [FloodDecay](Submission/TightCorner/FloodDecay.lean) balances these hits
  against observed greedy labels using the observation coin. Those observed
  labels are independent in the matroid and lie in the final maximizing flat.
  The expected maximum thus decreases by a factor at most 1−h per step in j.
* [FloodMass](Submission/TightCorner/FloodMass.lean) discards the candidates
  in the largest maximizing flat at j=57. Applying the bound at j=50 shows
  this costs at most 33/4000 of expected candidate mass. The rest have no
  baseline births even when the density mask varies. This lets the proof
  avoid the usual upper bound on candidate mass: its net coefficient is
  positive, so the lower bound from surviving greedy labels suffices.

Count labels whose birth still increases rank after contracting the focal group's
own guards. This makes it possible to pay for actual tested rank without a
separate worst-case bill for all those guards after thinning.

* [DoubleClock](Submission/TightCorner/DoubleClock.lean) and
  [DoubleRank](Submission/TightCorner/DoubleRank.lean) duplicate each guard
  update on an auxiliary clock, with the density mask empty on the duplicate.
  Every birth on the original path now corresponds to an even birth. On this
  clock use the counting certificate without competitors. Delete the labels
  that escape the preceding flat plus the focal guards; the remaining rank sum
  costs at most the size of those guards by a telescoping rank inequality.
* [Shade](Submission/TightCorner/Shade.lean) changes the density rate from
  131/256 to 82787/299875 **only on labels in the fixed trimmed
  benchmark Y**, and only in the analysis. The likelihood ratio W has mean
  one; its mean log is at least −0.12351 times the size of Y. In the new
  law a residual label has cover probability 91/250. A generator still
  costs at most its physical probability, even if it lies outside Y. See
  [ShadeRole](Submission/TightCorner/ShadeRole.lean) for the local factors.
* [ChenFocalTailM](Submission/TightCorner/ChenFocalTailM.lean) controls the
  weighted exponential moment directly. At positive multiplicity excess z,
  at least κ^j live certificates of some generator count j have excess ≥ z.
  Give each such certificate weight κ^(−j) p^(−excess) and use the affine
  intersection count to bound the expectation of the sum.
* [GhostTail](Submission/TightCorner/GhostTail.lean) and
  [ChenListedResource](Submission/TightCorner/ChenListedResource.lean) allow
  those deletions to depend on the draw. Cover a deletion set of size ℓ by
  auxiliary independent bits of rate r, at probability r^ℓ. A forced excess
  therefore gives a moment bound even for the worst adaptive deletion set,
  without a union bound over sizes. The inequality 1+x ≤ exp x applied to
  the log of the normalized weighted moment returns the estimate to the
  physical law. No extra observations or bits are used by the policy.
* [ResidualCredit](Submission/TightCorner/ResidualCredit.lean) proves that
  each deleted label survives in the residual for **every** allowed choice
  of layer witnesses: these witnesses are spanned by the preceding flat
  and the focal guards, whereas the deleted label is not. The residual needed
  for the safe statistic can be restricted to density labels, disjoint from
  the deletion set. Thus the cover costs 17/8 per label gross, but only 9/8
  net after the refund.
* [MixedReset](Submission/TightCorner/MixedReset.lean) uses the potential
  `ps − sa + (1−p)b` for nested increasing events, with reset failure
  probabilities p,s and actual failures a,b. Only the smaller event needs to
  be decided. [MixedPath](Submission/TightCorner/MixedPath.lean) and
  [MixedMiss](Submission/TightCorner/MixedMiss.lean) apply this along the
  original path to control competition jointly with the fixed extra guards.
* [LayerSwap](Submission/TightCorner/LayerSwap.lean) exchanges guard and test
  bits on a birth layer except at the label being counted. Its own test bit
  is still independent. When paid, the label is outside the span of the base
  and all other tested labels in that layer, so every spanning witness must
  contain it. [MixedTransfer](Submission/TightCorner/MixedTransfer.lean) and
  [ZenGroup](Submission/TightCorner/ZenGroup.lean) combine this with parity
  and charge later groups for the remaining path extension.
* **Sparse proxies.** [ProxyStep](Submission/TightCorner/ProxyStep.lean) and
  [ProxyPath](Submission/TightCorner/ProxyPath.lean) track the residual number
  of generators needed to span every later density update given an extra set V.
  If this number is f(V), the decreases on inserting each later density label
  sum to at least κ f(V). This holds simultaneously for the entire path.
  [ProxySelect](Submission/TightCorner/ProxySelect.lean) averages the inequality
  over the earlier guard stream **before** selecting V. Starting from the later
  guards, at most 4m/κ insertions suffice for mean residual at most m/(20κ),
  where m is the number of higher density labels. The sparse set is used only
  in the analysis. It is charged at the lower pre-transfer price, not at full
  rank. [ProxyListed](Submission/TightCorner/ProxyListed.lean) freezes the later
  guard bits; the final expectation restores their independent law. This lets
  the policy use a narrower geometric weight grid, with log base close to 5.5.

The physical density, observation and guard/test rates are respectively 131/256,
33/256 and 1080/262144. Guard and test masks exclude density labels. The cover
rate 31840/262144 is analytical only. The density threshold is 57. The maximum
branch has probability 1/2 in the first 975340 of 33554432 phases and zero in
the rest. See [Parameters](Submission/TightCorner/Parameters.lean) and
[BranchRetune](Submission/TightCorner/BranchRetune.lean) for the exact definitions,
which supersede historical examples in inherited comments.

## Reproduction

With the pinned Lean toolchain, from this directory run:

```sh
lake exe cache get && lake build
```

The entry point prints the axioms of `Race.bound`: `propext`, `Classical.choice`,
`Quot.sound`. All scalar comparisons for the exported rational are proved in Lean.

## Attribution

This extends Max Petersen's (@mvp593) Lean development, including work by
Mathing Lab 56 and the subsequent multiplicity certificate. It follows Qiuyu
Chen's *An exact rational certificate for one-sample matroid prophet inequalities*,
based on OpenAI's construction and Ryan Shea's refinements, and draws on the
MultiAgency swarm (darkhipo) scalar certificate. The bundled sources include the
[bottlebrushes snapshot](https://github.com/bottlebrushes/math/tree/b20ff915be8962902ea0ce000f4cf284fd8743fa)
of [OpenAI's development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae).
See [NOTICE](NOTICE) and [LICENSE](LICENSE).
