/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightLocal
import Quartic.SourceSumHeightFinite

namespace Quartic

open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped BigOperators

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰] [CompleteSpace K] [CharZero K]
variable {p e : ℕ} [Fact p.Prime]

/-- Local effective sum-height estimate at a fixed target index. The
    subset is exactly the abscissas with negative valuation. -/
theorem sourceElliptic_sum_height_at_place {ι : Type*} [DecidableEq ι] [DecidableEq K]
    (hpe : p = 2 ∨ e = 1) (hrc : ResidueChar K p e)
    {A : K} (hA : 0 ≤ vK K A) {P : (shortCurve A).toAffine.Point}
    (s : Finset ι) (n : ι → ℤ) (x y : ι → K)
    (hxy : ∀ j, (shortCurve A).toAffine.Nonsingular (x j) (y j))
    (hn : ∀ j ∈ s, n j ≠ 0)
    (hP : ∀ j ∈ s, n j • P = .some (x j) (y j) (hxy j))
    {i : ι} (hi : i ∈ s) (hxi : vK K (x i) < 0) :
    let J := s.filter (fun j => vK K (x j) < 0)
    sourceFiniteHeightOrder (vK K) (x i) ≤
      sourceFiniteHeightOrder (vK K) (∑ j ∈ s, x j) +
        (vK K (sourceSumIndexNumerator J n : K)).untopD 0 := by
  classical
  let J := s.filter fun j => vK K (x j) < 0
  have hJ : J ⊆ s := Finset.filter_subset _ _
  have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi, hxi⟩
  have hw (j : ι) (hj : j ∈ J) : n j • P ∈ W1 (vK K) A := by
    rw [hP j (hJ hj)]
    exact (Finset.mem_filter.mp hj).2
  have hloc (j : ι) (hj : j ∈ J) :
      ∃ m : ℤ, 1 ≤ m ∧ vK K (x j) = (-2*m : ℤ) ∧
        vK K (ellLog (n j • P)) = m ∧
        Vge (vK K) 0 (x j - 1/(ellLog (n j • P))^2) := by
    rw [hP j (hJ hj)]
    exact sourceFormalAbscissa_principal_part hpe hrc hA (hxy j) (Finset.mem_filter.mp hj).2
  obtain ⟨m, -, hxm, hlm, -⟩ := hloc i hiJ
  have hl₀ : ellLog (n i • P) ≠ 0 := (vK K).ne_top_iff.mp (hlm ▸ WithTop.coe_ne_top)
  obtain ⟨L, hL, hl⟩ := sourceEllLog_common_scale hrc hA (hn i hi) (hw i hiJ) hl₀
  have habs (j : ι) (hj : j ∈ J) : Vge (vK K) 0 (x j - 1/((n j : K)*L)^2) := by
    obtain ⟨_, -, -, -, he⟩ := hloc j hj
    rwa [hl (n j) (hw j hj)] at he
  have hint (j : ι) (hj : j ∈ s) (hjJ : j ∉ J) : Vge (vK K) 0 (x j) :=
    le_of_not_gt fun hv => hjJ (Finset.mem_filter.mpr ⟨hj, hv⟩)
  rw [hl (n i) (hw i hiJ)] at hlm
  exact sourceFiniteHeightOrder_sum_le hJ hL (fun j hj => hn j (hJ hj)) habs hint hiJ hxm hlm

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
