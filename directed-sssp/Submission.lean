/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SsspStatement
import Submission.DijkstraRow

/-!
The `n·log⁴ n ; n·log⁵ n` row: one uniform program (dispatching on `m/n` against
`⌊log₂ n⌋⁴`, wordExp = 1) exact on every graph, `C·n·(log n)⁵` at
`m ≤ n·⌊log₂ n⌋⁴` for `n ≥ 16`, and `C·(n+1)(m+1)` on every graph.
Raised-threshold variant of the verified `n·log n ; n·log² n` row (#158).
-/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((4 : ℚ) / 1) ((1 : ℚ) / 1) ((5 : ℚ) / 1)
      ((0 : ℚ) / 1) :=
  Submission.DijkstraRow.dijkstra_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
