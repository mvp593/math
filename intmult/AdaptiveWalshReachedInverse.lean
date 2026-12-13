/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseLiftError

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- The actual reached inverse axes approximate the exact inverse sum at a
live ordinal, with the encoding error and axis rounding accounted separately.
The caller supplies the correspondence of the encoded target row with the
spectral degree row at the addressed group and spectator. -/
theorem walshReachedInverse_coord {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (y : Data s) (v : IdealRow) {e₀ : ℝ}
    (henv : Reached.childValues (a := a) (W := W) (fractionBits k) s y +
      ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herr : ‖atWidth (laneCount a W s) (meaningRow (fractionBits k) y) -
      atWidth (laneCount a W s) v‖ ≤ e₀)
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (b : NodeAddress a s → ℂ) (hb : ∀ u, v (rowPos a s g u t) = b u) :
    ‖meaningRow (fractionBits k) (Reached.applyAxes hw parent s (List.finRange (a+1)) y)
        (rowPos a s g z t) -
      ∑ u : NodeAddress a s, ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) * b u‖ ≤
      e₀ + ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) := by
  have hl : 0 < s.level := by omega
  let m := laneOrdinal (a := a) (W := W) s hl g hg z t
  have h := convertedDeviation_generic hw parent hacc hpos hd hdepth hvol width y v henv herr
  have hi := (PiLp.norm_apply_le _ m).trans h
  rw [PiLp.sub_apply] at hi
  change ‖meaningRow (fractionBits k) (Reached.applyAxes hw parent s (List.finRange (a+1)) y)
      (rowPos a s g z t) - idealChain (W := W) s (List.finRange (a+1)) v (rowPos a s g z t)‖ ≤ _ at hi
  rw [idealChain_finRange, show (∑ u : NodeAddress a s,
    ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) * v (rowPos a s g u t)) =
    ∑ u : NodeAddress a s, ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) * b u by
      exact Finset.sum_congr rfl fun u _ => by rw [hb u]] at hi
  exact hi

#print axioms walshReachedInverse_coord
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
