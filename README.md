# A uniform van der Waerden lower bound at coefficient 1/9

`Submission.lean` proves `OAI.QuantitativeVanDerWaerden.uniform_lower_bound_one_ninth`:
there is a single threshold `K` such that for every `k ≥ K` and every `r ≥ 2`,

```
k ^ ((1 / 9) * k * floor(log₂ r)) < W_r(k).
```

Here `W_r(k)` is the least positive interval size for which every `r`-coloring
contains a monochromatic arithmetic progression of length `k` and positive
common difference. The definitions `MonoAP`, `HasMonoAP`, `IsRamsey`, and `W`
are unchanged from OpenAI's `ProgressionColoring.Model` and match the trusted
van der Waerden challenge. The challenge's coefficient is `1/100000`; this
package proves `1/9` without importing the challenge file.

The proof constructs a two-coloring of a cyclic group that avoids monochromatic
progressions for every nonzero step. It combines a sharp outer-coloring balance
estimate with digit-rank certificate counts and probability bounds over a shared
family of descriptors. A carry-aware digit product transfers the cyclic bound
to all `r ≥ 2` with the same threshold `K`.

## Reproduce

With Git and [Elan](https://github.com/leanprover/elan) installed, run from this
directory:

```sh
lake exe cache get && lake build
```

The package pins Lean 4.34.1 and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. It builds with implicit variables
disabled and warnings treated as errors. In a separate Lean file, the following
reports only `[propext, Classical.choice, Quot.sound]`:

```lean
import Submission
#print axioms OAI.QuantitativeVanDerWaerden.uniform_lower_bound_one_ninth
```

## Attribution

The model, baseline development, and digit-product transfer are from
[OpenAI's `openai/math` formalization](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a).
The coefficient improvement formalizes and extends ideas from
[DaysSky's refinement](https://github.com/DaysSky/van-der-waerden-refinement/tree/987c96cfda59b65728ae4dcd5adc8a64ff95bab2)
and [Rohan Arun's subsequent work](https://github.com/rohanarun/van-der-waerden-refinement).
`LICENSE` is OpenAI's Apache-2.0 license file; `NOTICE` and the dependency
manifest are from the [Big O Speedrun verifier](https://github.com/bigospeedrun/verifier).
The vendored OpenAI sources are unchanged except for local import paths and
comments marking those changes.
