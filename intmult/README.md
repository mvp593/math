# Integer multiplication with an explicit overhead above the square-root logarithm

Max Petersen (@mvp593)

One deterministic Turing machine with a fixed finite alphabet and a fixed number of one-dimensional tapes multiplies two $n$-bit integers in worst-case time

$$
O\!\left(n\sqrt{\log n}\,
\exp\!\left(C(\log\log n)^{5/6}(\log\log\log n)^{1/3}\right)\right)
$$

for some constant $C>0$, using $O(n)$ visited tape cells. For every positive input width the machine outputs exactly $2n$ bits, including leading zeros.

## Comparison

[OpenAI's November 24 theorem](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/Computability/NearSquareRoot) gives one machine with time $n(1+\log n)^{1/2+o(1)}$. The result here bounds how quickly the excess exponent tends to zero. With $x=\log(1+\log n)$, the extra term in the exponent of $1+\log n$ is at most a constant times

$$
\frac{(\log x)^{1/3}}{x^{1/6}}.
$$

This tends to zero, so the displayed time bound is little-o of $n(\log n)^{1/2+\varepsilon}$ for every fixed $\varepsilon>0$. The factor above $n\sqrt{\log n}$ still grows without bound. The comparison concerns the proven upper bounds. It gives no lower bound on the running time of the earlier machine.

## Reading the proof

[Submission.lean](Submission.lean) exports the explicit theorem as `sharp_bound` and `Race.bound`, and the previous uniform specification as `uniform_bound`.

1. [SharpSpec](intmult/SharpSpec.lean) quantifies the machine before the input length and bounds its attained worst-case halting time. [SharpRate](intmult/SharpRate.lean) defines the exact envelope, including the logarithm shifts.
2. [SharpComparison](intmult/SharpComparison.lean) compares the envelope with fixed positive excess exponents.
3. [The multiplier construction](intmult/AdaptiveMultiplierWorkDraft.lean) combines the tape permutations, arithmetic and Walsh transform. [The final assembly](intmult/AdaptiveMultiplierWorkDraftWiringTail.lean) discharges the remaining Walsh implementation requirement and proves `AdaptiveTape.MultiplierWorkDraft.adaptiveMultiplier_sharp`.

## Reproduction

From this directory with Lean 4.34.1 and the pinned Lake manifest, run

```sh
lake exe cache get
lake build
lake env lean Submission.lean
```

The last command prints the axioms of all three exports. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The package includes 5,098 Lean source files including the entry point. Allow substantial memory and time for the first build.

The original development is in `intmult/`. The imported machine model and supporting libraries are in `upstream/`. See [NOTICE](NOTICE) for source attribution and modifications.
