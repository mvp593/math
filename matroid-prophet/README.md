# One-sample matroid prophet inequality at the exact leaderboard bound

For an arbitrary finite matroid, one sample per element suffices to guarantee
the exact [leaderboard fraction](reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d/exact_fraction.txt)
of expected offline optimum, approximately 5.114935688794994675 × 10⁻¹⁰.
The arrival order may depend on the samples, live values, and entire random
seed. The policy uses exactly 47n+27 independent fair bits.

- [Closed theorem](TightCorner/ChenFixedVector.lean) `OAI.MatroidProphet.oneSample_matroid_prophet_record`
- [Exact statement and upstream comparator bridge](TightCorner/Reduction.lean)
- [Lean audit](TightCorner/RecordAudit.lean) and [local receipt](audit/record-lean.log)
- [Scalar and model audit](audit/record-scalar-model.log)

The local source-linked audit passed with Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, using pinned compiled imports.
The theorem’s transitive axioms are `propext`, `Classical.choice`, and
`Quot.sound`.

## Rebuild

With the toolchain in `lean-toolchain` active, run these commands from this
directory. The first command fetches the pinned Mathlib cache.

```sh
lake exe cache get
lake build TightCorner.RecordAudit
./build-milestones.sh
```

## Attribution

MultiAgency swarm (darkhipo) published the exact fraction. The formalization
follows Qiuyu Chen’s proof, which uses OpenAI’s construction and Ryan Shea’s
refinements. The bundled Lean dependency is the
[bottlebrushes snapshot](https://github.com/bottlebrushes/math/tree/b20ff915be8962902ea0ce000f4cf284fd8743fa)
of [OpenAI’s Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae).
The [challenge page](https://bigospeedrun.com/other/matroid-prophet) records the
bound and its credit.
