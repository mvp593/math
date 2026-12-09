# Uniform quantitative exact DFT

[Submission.lean](Submission.lean) exports `Race.bound`. It proves that
one fixed planner and solver in the exact scalar and index RAM model
compute the exact complex DFT at every positive length with work

$$
O\!\left(n\sqrt{\log n}\exp\!\left(C\sqrt{\log\log n}\right)\right),
$$

where the exact coefficient is

```text
38866139370731116040657864345041490035460/17605669937400451576319099152870000633309
```

The bound includes root selection, preparation, and execution. The coefficient is a
strict rational above $C_\infty = 1/(2(1-1/\sqrt2)\sqrt{F_\infty})\approx 2.2075921852974$, where
$F_\infty = 1/\log 3 - \log(17/8)/(2(\log 3)^2)$, proved in `Submission/Cube/Refinement.lean`
(`Cube.Refinement.threshold_lt`); it strictly improves the previous 40-digit coefficient
`9409002501120211902568056984452382989669/4262110802794192620739628339405243827532`
(stronger certificate: `Cube.Refinement.little_o_submitted`, work $o$ of that envelope).

The construction (`Submission/Cube`) runs the full Boolean cube of grade
rows with $m = k^{1/2-o(1)}$ queries per bank, through three edge-ordered
subset-sum passes. In the prefix-height edge order every Boolean interval
has exactly one increasing path, and each vertex has $O(\sqrt m)$ runs on
average. Fourier endpoint transforms are shared within runs. The label
layer (`Submission/Multiscale`), the scheduler stack and the all-length
compiler are reused from the earlier proofs.

## Build and check

Use Lean 4.34.1 and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build +Submission
```

The build prints the axioms of `Race.bound`. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.

Comparator accepted the exact coefficient against a separately generated
challenge built from `UniformFourier233.lean`, the target the verifier
generates for the bound below. Lean and nanoda both accepted the proof
locally.

The manifest records the bound
`sqrtloglog:38866139370731116040657864345041490035460/17605669937400451576319099152870000633309`.
The earlier $6.59550$ certificate is the parent commit.
[Earlier certificate](https://github.com/josephbebel/exact-dft-quantitative-proof/tree/43b584ea43e167c965f0c842eafaad9c66f901fe)
· [Verifier discussion](https://github.com/bigospeedrun/verifier/issues/237)

## Credits

Joseph Bebel. The proof uses the binary Walsh template, scalar and index RAM, and all-length reduction from the cited upstream contributions (Vladislav Kuznetsov's exact-RAM compiler and PR 223 infrastructure, the generic compiler from PR 222 and Gigabyte0x1337's rate-to-DFT wrapper from PR 220), whose notices are retained in the source headers.
