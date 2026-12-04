import Artin.AcceptedSieveSources
import ArtinPrimitiveRoots.TypeII.Defs

open Filter
open scoped Topology

namespace PrimitiveRootPrimes

open Artin.MarkedSource (eulerV)

theorem archived_primesLE_eq (y : ℝ) :
    Nat.primesLE ⌊y⌋₊ = ArtinPrimitiveRoots.TypeII.primesUpTo y := by
  classical
  ext p
  simp only [Nat.mem_primesLE, ArtinPrimitiveRoots.TypeII.primesUpTo, Finset.mem_filter,
    Finset.mem_range, Nat.lt_succ_iff]

theorem archived_eulerProduct_eq (y : ℝ) :
    eulerV y = ArtinPrimitiveRoots.TypeII.roughSieveProduct y := by
  simp only [eulerV, ArtinPrimitiveRoots.TypeII.roughSieveProduct, archived_primesLE_eq, one_div]

theorem archived_eulerMertens_of_metric
    (H : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, 2 < Y ∧ ∀ y : ℝ, Y ≤ y →
      |ArtinPrimitiveRoots.TypeII.roughSieveProduct y * Real.log y -
        Real.exp (-Real.eulerMascheroniConstant)| ≤ ε) :
    Artin.ClassicalSieveNormalization.ClassicalEulerMertens := by
  rw [Artin.ClassicalSieveNormalization.ClassicalEulerMertens, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, _, hY⟩ := H (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop Y] with y hy
  rw [Real.dist_eq, archived_eulerProduct_eq, mul_comm (Real.log y)]
  exact (hY y hy).trans_lt (by linarith)

theorem archived_mertensBounds_of_limit
    (h : Artin.ClassicalSieveNormalization.ClassicalEulerMertens) :
    Artin.RoughPairNormalization.ClassicalMertensUpper ∧ Artin.RoughCompanion.ClassicalMertensLower := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := Real.exp_pos _
  have hdist := (Metric.tendsto_nhds.mp h) (c / 2) (by positivity)
  have hbounds : ∀ᶠ y : ℝ in atTop, c / 2 / Real.log y ≤ eulerV y ∧ eulerV y ≤ (2 * c) / Real.log y := by
    filter_upwards [hdist, eventually_ge_atTop (2 : ℝ)] with y hy hy₂
    have hl : 0 < Real.log y := Real.log_pos (by linarith)
    change dist (Real.log y * eulerV y) c < c / 2 at hy
    rw [Real.dist_eq, abs_lt] at hy
    exact ⟨(div_le_iff₀ hl).mpr (by linarith [hy.1]), (le_div_iff₀ hl).mpr (by linarith [hy.2])⟩
  exact ⟨⟨2 * c, by positivity, hbounds.mono fun _ h' => h'.2⟩,
    ⟨c / 2, by positivity, hbounds.mono fun _ h' => h'.1⟩⟩

#print axioms archived_eulerProduct_eq
#print axioms archived_eulerMertens_of_metric
#print axioms archived_mertensBounds_of_limit

end PrimitiveRootPrimes
