import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart025
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart039

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

variable (ZD : ZeroDensityData η U HA)
variable (DE : DyadEnumeration η U)
include HA HC in
theorem zeroFreeAux_rowContribution_eq_sum (hEuler : EulerHypotheses R η)
    (T Z : ℝ) (hT : 2 ≤ T) (hZ : 2 ≤ Z) (rows : Finset U.U)
    (hrows : ∀ u ∈ rows, u ≠ U.one ∧ u ∈ frequencyDyad η U T) :
    rowContribution R sd W η U rows Z =
      ∑ u ∈ rows, rowContribution R sd W η U {u} Z := by
  obtain ⟨ZD⟩ := zeroFreeAux_zeroDensityData_nonempty (η := η) (U := U) (HA := HA)
  let A1 : ℝ := 2 / ZD.ρ
  have hA1 : 1 / ZD.ρ < A1 := by
    dsimp [A1]
    exact (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) ZD.ρ_pos)
  let κ : ℂ := (1 / (2 * Real.pi) : ℂ)
  let rightLine : ℝ → ℂ := fun t => ((1 + δ1 : ℝ) : ℂ) + t * Complex.I
  have hInts (u : U.U) (hu : u ∈ rows) :
      (∀ ξ : ℂ, ξ.re = 1 + δ1 →
        Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume)) ∧
      Integrable (fun t : ℝ => zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z
        ((1 + δ1 : ℝ) + t * Complex.I)) :=
    zeroFreeAux_rowKernel_right_integrable_of_shell (R := R) (sd := sd) (W := W) (η := η)
      (U := U) (HA := HA) (HC := HC) (ZD := ZD) hEuler 1 A1 (by norm_num) hA1
      u (hrows u hu).1 T hT (hrows u hu).2 Z hZ
  obtain ⟨Csmall, hCsmall, hsmall⟩ := zf_small_rows
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (HA := HA) (HC := HC)
    hEuler 0 ((rows.card : ℝ) + 1) 1 (by norm_num) (by positivity) (by norm_num)
  have hshift (C : Finset U.U) (hsub : C ⊆ rows) :
      rowContribution R sd W η U C Z = tripleVertical (1 + δ1) (3 / 1000) (4 / 10)
        (fun ξ w z => ∑ u ∈ C, rowKernel R sd W η U HA HC u Z ξ w z) := by
    have hcard : (C.card : ℝ) ≤ ((rows.card : ℝ) + 1) * T ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      have hle : (C.card : ℝ) ≤ rows.card := by exact_mod_cast Finset.card_le_card hsub
      linarith
    exact (hsmall T Z (by linarith) hZ C (fun u hu => hrows u (hsub hu)) hcard).1
  have hPairSum (ξ : ℂ) (hξright : ξ.re = 1 + δ1) :
      vertical (3 / 1000) (fun w => vertical (4 / 10) (fun z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z)) =
        ∑ u ∈ rows, zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z ξ := by
    have hf : ∀ u ∈ rows, Integrable (fun v : ℝ × ℝ =>
        rowKernel R sd W η U HA HC u Z ξ
          (((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I)
          (((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I)) := by
      intro u hu
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (hInts u hu).1 ξ hξright
    have hsum : Integrable (fun v : ℝ × ℝ =>
        ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ
          (((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I)
          (((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I)) :=
      integrable_finsetSum rows hf
    calc
      _ = κ ^ 2 * ∫ v : ℝ × ℝ, ∑ u ∈ rows,
          rowKernel R sd W η U HA HC u Z ξ
            (((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I)
            (((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I) :=
        zeroFreeAux_vertical_pair_eq_integral_prod (σw := 3 / 1000) (σz := 4 / 10)
          (fun w z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) hsum
      _ = ∑ u ∈ rows, κ ^ 2 * ∫ v : ℝ × ℝ,
          rowKernel R sd W η U HA HC u Z ξ
            (((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I)
            (((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I) := by
        rw [integral_finsetSum rows hf, Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        exact (zeroFreeAux_vertical_pair_eq_integral_prod (σw := 3 / 1000) (σz := 4 / 10)
          (fun w z => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ w z) (hf u hu)).symm
  have hRightInt : ∀ u ∈ rows, Integrable (fun t : ℝ =>
      zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z (rightLine t)) := by
    intro u hu
    exact (hInts u hu).2
  have hFull : rowContribution R sd W η U rows Z =
      ∑ u ∈ rows, vertical (1 + δ1) (zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z) := by
    rw [hshift rows (by intro u hu; exact hu)]
    change κ * (∫ t : ℝ, vertical (3 / 1000) (fun w => vertical (4 / 10)
      (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z (rightLine t) w z))) =
        ∑ u ∈ rows, κ * ∫ t : ℝ,
          zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z (rightLine t)
    calc
      _ = κ * ∫ t : ℝ, ∑ u ∈ rows,
          zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z (rightLine t) := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => hPairSum (rightLine t)
          (by simp [rightLine])
      _ = _ := by rw [integral_finsetSum rows hRightInt, Finset.mul_sum]
  have hsingle (u : U.U) (hu : u ∈ rows) :
      rowContribution R sd W η U {u} Z =
        vertical (1 + δ1) (zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z) := by
    rw [hshift {u} (by
      intro v hv
      rcases Finset.mem_singleton.mp hv with rfl
      exact hu)]
    simp only [Finset.sum_singleton]
    rfl
  calc
    _ = ∑ u ∈ rows, vertical (1 + δ1)
        (zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z) := hFull
    _ = _ := Finset.sum_congr rfl fun u hu => (hsingle u hu).symm

theorem zeroFreeAux_dyadic_power_small_sum (p x : ℝ) (hp : 0 < p) (hx : 1 ≤ x) :
    Summable (fun j : ℕ => if (2 : ℝ) ^ j ≤ x then ((2 : ℝ) ^ j) ^ p else 0) ∧
      (∑' j : ℕ, if (2 : ℝ) ^ j ≤ x then ((2 : ℝ) ^ j) ^ p else 0) ≤
        ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * x ^ p := by
  classical
  obtain ⟨N, hNlo, hNhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  let r : ℝ := (2 : ℝ) ^ p
  let g : ℕ → ℝ := fun j => if (2 : ℝ) ^ j ≤ x then ((2 : ℝ) ^ j) ^ p else 0
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hp
  have hpower (j : ℕ) : ((2 : ℝ) ^ j) ^ p = r ^ j :=
    (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) p j).symm
  have hcut (j : ℕ) : (2 : ℝ) ^ j ≤ x ↔ j ∈ Finset.range (N + 1) := by
    constructor
    · intro hj
      apply Finset.mem_range.mpr
      by_contra hge
      have hNj : N + 1 ≤ j := Nat.le_of_not_gt hge
      have hle : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNj
      linarith
    · intro hj
      have hJN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJN).trans hNlo
  have hzero : ∀ j ∉ Finset.range (N + 1), g j = 0 := by
    intro j hj
    have hnot : ¬ (2 : ℝ) ^ j ≤ x := mt (hcut j).mp hj
    simp [g, hnot]
  have hsum : Summable g := summable_of_ne_finset_zero hzero
  have hpartial : (∑' j, g j) = ∑ j ∈ Finset.range (N + 1), r ^ j := by
    rw [tsum_eq_sum hzero]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [g, if_pos ((hcut j).mpr hj), hpower j]
  have hpowLe : r ^ N ≤ x ^ p := by
    rw [← hpower N]
    exact Real.rpow_le_rpow (by positivity) hNlo hp.le
  refine ⟨hsum, ?_⟩
  change (∑' j, g j) ≤ (r / (r - 1)) * x ^ p
  calc
    _ = (r ^ (N + 1) - 1) / (r - 1) := by
      rw [hpartial, geom_sum_eq (ne_of_gt hr)]
    _ ≤ r ^ (N + 1) / (r - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = (r * r ^ N) / (r - 1) := by rw [pow_succ, mul_comm (r ^ N) r]
    _ ≤ (r * x ^ p) / (r - 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowLe (by linarith)) (by linarith)
    _ = _ := by ring

theorem zeroFreeAux_dyadic_power_tail_sum (p x : ℝ) (hp : p < 0) (hx : 1 ≤ x) :
    Summable (fun j : ℕ => if x < (2 : ℝ) ^ j then ((2 : ℝ) ^ j) ^ p else 0) ∧
      (∑' j : ℕ, if x < (2 : ℝ) ^ j then ((2 : ℝ) ^ j) ^ p else 0) ≤
        x ^ p / (1 - (2 : ℝ) ^ p) := by
  classical
  obtain ⟨N, hNlo, hNhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := N + 1
  let r : ℝ := (2 : ℝ) ^ p
  let g : ℕ → ℝ := fun j => if x < (2 : ℝ) ^ j then ((2 : ℝ) ^ j) ^ p else 0
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp
  have hpower (j : ℕ) : ((2 : ℝ) ^ j) ^ p = r ^ j :=
    (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) p j).symm
  have hcut (j : ℕ) : x < (2 : ℝ) ^ j ↔ J ≤ j := by
    constructor
    · intro hj
      by_contra hnot
      have hjN : j ≤ N := by dsimp [J] at hnot; omega
      have hle : (2 : ℝ) ^ j ≤ x :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjN).trans hNlo
      linarith
    · intro hj
      have hle : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      exact lt_of_lt_of_le hNhi hle
  have hshift (n : ℕ) : g (n + J) = ((2 : ℝ) ^ J) ^ p * r ^ n := by
    have hmem : x < (2 : ℝ) ^ (n + J) := (hcut (n + J)).mpr (by omega)
    simp only [g, if_pos hmem]
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity), hpower n]
    ring
  have hsumShift : Summable (fun n : ℕ => g (n + J)) := by
    exact ((summable_geometric_of_lt_one hrpos.le hr).mul_left (((2 : ℝ) ^ J) ^ p)).congr
      fun n => (hshift n).symm
  have hsum : Summable g := (summable_nat_add_iff J).mp hsumShift
  have hprefix : ∑ j ∈ Finset.range J, g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hnot : ¬ x < (2 : ℝ) ^ j := by
      rw [hcut]
      exact Nat.not_le.mpr (Finset.mem_range.mp hj)
    simp [g, hnot]
  have htsum : (∑' j, g j) = ∑' n, g (n + J) := by
    have heq := hsum.sum_add_tsum_nat_add J
    rw [hprefix, zero_add] at heq
    exact heq.symm
  have hpowLe : ((2 : ℝ) ^ J) ^ p ≤ x ^ p :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hNhi.le hp.le
  refine ⟨hsum, ?_⟩
  change (∑' j, g j) ≤ x ^ p / (1 - r)
  calc
    _ = ((2 : ℝ) ^ J) ^ p * (1 - r)⁻¹ := by
      rw [htsum]
      simp_rw [hshift]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hrpos.le hr]
    _ ≤ x ^ p * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_right hpowLe (inv_nonneg.mpr (by linarith))
    _ = _ := (div_eq_mul_inv _ _).symm


end ZeroFree

end ArtinPrimitiveRoots.A2
