# A uniform van der Waerden lower bound at coefficient 1/9

`Record/OneNinth.lean` proves the unconditional theorem
`OAI.QuantitativeVanDerWaerden.uniform_lower_bound_one_ninth`: there is one
threshold `K` such that for every `k ≥ K` and every `r ≥ 2`,

```
k ^ ((1 / 9) * k * floor(log₂ r)) < W_r(k).
```

The proof combines a start-free digit-rank certificate count and a
rank-stratified probability bound over a shared descriptor family with a
sharp outer-coloring balance theorem. The all-step cyclic witness transfers
to every number of colors through the inherited digit-product construction.

## Verification

With the Lean 4.34.1 toolchain and prebuilt dependency checkouts matching
`sources/verifier/profiles/lake-manifest.json`, run:

```sh
VDW_LEAN=/path/to/lean-4.34.1/bin/lean \
VDW_PACKAGES=/path/to/.lake/packages \
python3 check.py Record.OneNinth Record.Audit
```

The checker verifies the dependency revisions, builds the source closure,
checks the final statement against the independently derived frozen model,
and audits the final theorem for only `propext`, `Classical.choice`, and
`Quot.sound`. The bundled original challenge targets 1/100000; its placeholder
proof is not imported or used. This is not an official verifier submission.

The inherited OpenAI model, baseline development, and transfer are from
[openai/math](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a).
The coefficient improvement formalizes and extends ideas from the
[DaysSky refinement](https://github.com/DaysSky/van-der-waerden-refinement/tree/987c96cfda59b65728ae4dcd5adc8a64ff95bab2)
and subsequent work in the
[Rohan Arun refinement repository](https://github.com/rohanarun/van-der-waerden-refinement).
The included upstream license files apply to the inherited source.
