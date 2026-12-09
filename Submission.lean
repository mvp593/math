/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SsspStatement
import Submission.DijkstraRow

/-!
The `n·log³ n ; n·log⁴ n` row for the Big O Speedrun directed shortest paths race: one uniform
program (dispatching on `m/n` against `⌊log₂ n⌋³`: the fork's verified Bellman–Ford on dense
graphs, a binary-heap Dijkstra on sparse ones) is exact on every graph, runs within
`C·n·(log n)⁴` at `m ≤ n·⌊log₂ n⌋³` for `n ≥ 16`, and within `C·(n+1)(m+1)` on every graph.
Raised-threshold variant (wordExp = 1) of the verified `n·log n ; n·log² n` row (#158).
-/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((3 : ℚ) / 1) ((1 : ℚ) / 1) ((4 : ℚ) / 1)
      ((0 : ℚ) / 1) :=
  Submission.DijkstraRow.dijkstra_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
