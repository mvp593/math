/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SsspStatement
import Submission.DijkstraRow

/-!
The `n·log⁶ n ; n·log⁷ n` row: one uniform program (dispatching on `m/n` against
`⌊log₂ n⌋⁶`, wordExp = 2) exact on every graph, `C·n·(log n)⁷` at
`m ≤ n·⌊log₂ n⌋⁶` for `n ≥ 16`, and `C·(n+1)(m+1)` on every graph.
Raised-threshold variant of the verified `n·log n ; n·log² n` row (#158).
-/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((6 : ℚ) / 1) ((1 : ℚ) / 1) ((7 : ℚ) / 1)
      ((0 : ℚ) / 1) :=
  Submission.DijkstraRow.dijkstra_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
