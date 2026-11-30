# Deterministic integer factoring

[Submission.lean](Submission.lean) exports `factoring_bound`. It proves that
one finite-alphabet Mathlib TM2 machine computes `Nat.minFac` on binary inputs
and, for every real ε > 0, runs in at most `2^(b^(2/3+ε))` steps for all
sufficiently large input bit lengths `b`.

## Reproduce the check

Use the pinned Lean toolchain, Git, Python 3.11 or newer, curl, and patch.
Run from this directory. On Linux, allow at least 1,048,576 memory mappings
per process for the large GRH imports (`vm.max_map_count`).

```sh
git clone https://github.com/leanprover-community/riemann-hypothesis.git grh
git -C grh checkout --detach 9fdaa9242f2fd98df9102392bc221a34e9bdbee7
(cd grh && lake exe cache get)
python3 prepare-upstream.py
(cd project && lake exe mathlib/cache get)
git -C project/.lake/packages/eth apply "$PWD/eth-4.37.patch"
(cd project && lake build +IntegerFactoring:olean)
python3 rebuild-upstream.py
python3 check-bridge.py --fresh
```

`prepare-upstream.py` downloads the required source files at their pinned
commits, applies the Lean 4.37 compatibility patch, and checks the resulting
SHA-256 digests. The build uses caches for external dependencies. The
`--fresh` check replays the final theorem and its transitive imports in
Lean's kernel. The expected axiom list is `propext`, `Classical.choice`, and
`Quot.sound`.

## Proof dependencies

- The combined machine construction is `IntegerFactoring.factoring_twoThirds`
  in [UpstreamDriverWithGRH.lean](project/upstream-bridge/UpstreamDriverWithGRH.lean).
- The imported factoring development is from `gldanoob/int-fac` at
  `2b406e74ae68e4df1e401a34724b6bb50148b336`, including
  `formal/cogentic/Cogentic/MissRank.lean` and
  `Cogentic.Construction.eventual_box_has_rank`. [https://github.com/gldanoob/int-fac/tree/2b406e74ae68e4df1e401a34724b6bb50148b336](https://github.com/gldanoob/int-fac/tree/2b406e74ae68e4df1e401a34724b6bb50148b336)
- The auxiliary `Development` and `Formalism` modules are from
  `CocoSgt/riemann-hypothesis-lean` at
  `7cbf7a0c32fca1badf05931879a37c3f8a2b03b4`. Their exact paths are in
  [sources.tsv](upstream/sources.tsv). [https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4](https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4)
- The critical-line theorem is `LFunction_eq_zero_re` in `src/Main.lean`
  of `leanprover-community/riemann-hypothesis` at
  `9fdaa9242f2fd98df9102392bc221a34e9bdbee7`. [https://github.com/leanprover-community/riemann-hypothesis/blob/9fdaa9242f2fd98df9102392bc221a34e9bdbee7/src/Main.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/9fdaa9242f2fd98df9102392bc221a34e9bdbee7/src/Main.lean)
- The Lake manifests pin Mathlib and the Groundwork TM compiler in
  `anthropics/formal-math`. [project/lake-manifest.json](project/lake-manifest.json)
