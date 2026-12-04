import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart002


/-!
# P1 analytic helpers

The initial helper proves absolute convergence of the transformed ideal series. The contour and
Mellin continuation arguments are added below as they are established.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open Asymptotics
open Set
open Filter Topology
open scoped FourierTransform
open scoped Interval

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

/-- The regularized Mellin transform is differentiable away from its simple pole at zero. -/
theorem qs_p1_regularized_mellin_differentiable (h : ℝ → ℂ) (hh : IsQSWeight h)
    (δ : ℝ) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Icc (0 : ℝ) δ, h x = h 0) :
    DifferentiableOn ℂ (qsP1Mellin h δ) {s : ℂ | s ≠ 0} := by
  obtain ⟨B, hB⟩ := hh.2.1
  let c : ℝ → ℂ := fun x => if x ≤ δ then h 0 else 0
  let r : ℝ → ℂ := fun x => h x - c x
  have hcLoc : LocallyIntegrable c := by
    have hloc : LocallyIntegrable ((Set.Iic δ).indicator (fun _ : ℝ => h 0)) :=
      (locallyIntegrable_const (h 0)).indicator
        (measurableSet_Iic : MeasurableSet (Set.Iic δ))
    have hcEq : c = (Set.Iic δ).indicator (fun _ : ℝ => h 0) := by
      funext x
      by_cases hx : x ≤ δ <;> simp [c, hx, Set.mem_Iic]
    rw [hcEq]
    exact hloc
  have hrLoc : LocallyIntegrableOn r (Set.Ioi (0 : ℝ)) := by
    have hhLoc : LocallyIntegrableOn h (Set.Ioi (0 : ℝ)) :=
      hh.1.continuous.locallyIntegrable.locallyIntegrableOn (Set.Ioi (0 : ℝ))
    have hcLoc' : LocallyIntegrableOn c (Set.Ioi (0 : ℝ)) :=
      hcLoc.locallyIntegrableOn (Set.Ioi (0 : ℝ))
    exact hhLoc.sub hcLoc'
  have hrZeroTop : r =ᶠ[atTop] (fun _ : ℝ => (0 : ℂ)) := by
    let B' : ℝ := max B δ + 1
    filter_upwards [eventually_atTop.2 ⟨B', fun _ hx => hx⟩] with x hx
    have hxmax : max B δ ≤ x := by dsimp [B'] at hx; linarith
    have hxB : B ≤ x := (le_max_left B δ).trans hxmax
    have hδx : δ < x := by
      have hle : δ ≤ max B δ := le_max_right B δ
      linarith
    simp [r, c, hB x hxB, not_le.mpr hδx]
  have hrZeroBot : r =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun _ : ℝ => (0 : ℂ)) := by
    have hδevent : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < δ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Iio.mem_nhds hδ] with x hx _
      exact hx
    filter_upwards [hδevent, (eventually_mem_nhdsWithin :
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioi 0)] with x hxd hx
    have hcx : x ∈ Set.Icc (0 : ℝ) δ := ⟨hx.le, hxd.le⟩
    simp [r, c, hconst x hcx, hxd.le]
  intro s hs
  let a : ℝ := s.re + 1
  let b : ℝ := s.re - 1
  have hrTop : r =O[atTop] (fun x : ℝ => x ^ (-a)) :=
    hrZeroTop.trans_isBigO (isBigO_zero (fun x : ℝ => x ^ (-a)) atTop)
  have hrBot : r =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ => x ^ (-b)) :=
    hrZeroBot.trans_isBigO
      (isBigO_zero (fun x : ℝ => x ^ (-b)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
  have hrDiff : DifferentiableAt ℂ (mellin r) s :=
    mellin_differentiableAt_of_isBigO_rpow (a := a) (b := b) (s := s)
      hrLoc hrTop (by dsimp [a]; linarith) hrBot (by dsimp [b]; linarith)
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hterm : DifferentiableAt ℂ (fun z : ℂ => (δ : ℂ) ^ z * h 0 / z) s := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (δ : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl hδc)
    exact (hpow.mul_const (h 0)).div differentiableAt_id hs
  change DifferentiableWithinAt ℂ (fun z : ℂ =>
    mellin (fun x : ℝ => h x - (if x ≤ δ then h 0 else 0)) z +
      (δ : ℂ) ^ z * h 0 / z) {z : ℂ | z ≠ 0} s
  exact (hrDiff.add hterm).differentiableWithinAt

theorem qsP1Aux_qs_p1_transform_mellin_differentiableAt [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (qsTransform K h) s ∧
      DifferentiableAt ℂ (mellin (qsTransform K h)) s := by
  let A : ℕ := ⌈s.re⌉₊ + 2
  let η : ℝ := s.re / 4
  let b : ℝ := s.re / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hsA : s.re < (A : ℝ) := by
    have hceil : s.re ≤ (⌈s.re⌉₊ : ℝ) := Nat.le_ceil s.re
    dsimp [A]
    push_cast
    linarith
  obtain ⟨hTdiff, ⟨C, hC, hbd⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh A 0 η hη
  have htop : qsTransform K h =O[atTop] (fun x : ℝ => x ^ (-(A : ℝ))) := by
    rw [Asymptotics.isBigO_iff_eventually]
    filter_upwards [eventually_atTop.2 ⟨C, fun _ hx => hx⟩] with M hM
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hx => hx⟩] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hT := (hbd x hxpos).2 hx
    have hpow : 0 ≤ x ^ (-(A : ℝ)) := Real.rpow_nonneg hxpos.le _
    calc
      ‖qsTransform K h x‖ ≤ C * x ^ (-(A : ℝ)) := by
        simpa [iteratedDeriv_zero] using hT
      _ ≤ M * ‖x ^ (-(A : ℝ) )‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hpow]
        exact mul_le_mul_of_nonneg_right hM hpow
  have hηb : η < b := by dsimp [η, b]; linarith
  have hb : b < s.re := by dsimp [b]; linarith
  have hle : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ≤ 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx _
    exact hx.le
  have hbot : qsTransform K h =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun x : ℝ => x ^ (-b)) := by
    rw [Asymptotics.isBigO_iff_eventually]
    filter_upwards [eventually_atTop.2 ⟨C, fun _ hx => hx⟩] with M hM
    filter_upwards [hle, (eventually_mem_nhdsWithin :
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioi 0)] with x hxle hxpos
    have hT := (hbd x hxpos).1 hxle
    have hpow : x ^ (-η) ≤ x ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_ge hxpos hxle (by dsimp [η, b]; linarith)
    have hpowNonneg : 0 ≤ x ^ (-η) := Real.rpow_nonneg hxpos.le _
    have hpowBNonneg : 0 ≤ x ^ (-b) := Real.rpow_nonneg hxpos.le _
    have hM0 : 0 ≤ M := (le_of_lt hC).trans hM
    calc
      ‖qsTransform K h x‖ ≤ C * x ^ (-η) := by
        simpa [iteratedDeriv_zero] using hT
      _ ≤ M * ‖x ^ (-b)‖ := by
        calc
          C * x ^ (-η) ≤ M * x ^ (-η) := mul_le_mul_of_nonneg_right hM hpowNonneg
          _ ≤ M * x ^ (-b) := mul_le_mul_of_nonneg_left hpow hM0
          _ = M * ‖x ^ (-b)‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg hpowBNonneg]
  have hfc : LocallyIntegrableOn (qsTransform K h) (Set.Ioi 0) :=
    hTdiff.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hconv := mellinConvergent_of_isBigO_rpow hfc htop hsA hbot hb
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (a := (A : ℝ)) (b := b)
    hfc htop hsA hbot hb
  exact ⟨hconv, hdiff⟩

theorem qsP1Aux_qs_p1_prefactor_inv_differentiable [IsTotallyComplex K] :
    Differentiable ℂ (fun s : ℂ => (Hecke.dedekindPrefactor K s)⁻¹) := by
  let d : ℂ := ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    dsimp [d]
    apply Complex.ofReal_ne_zero.mpr
    apply abs_ne_zero.mpr
    exact_mod_cast NumberField.discr_ne_zero K
  have hpow : Differentiable ℂ (fun s : ℂ => d ^ (s / 2)) := by
    exact (differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hd)
  have hpowInv : Differentiable ℂ (fun s : ℂ => (d ^ (s / 2))⁻¹) := by
    apply hpow.inv
    intro s
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hd)
  have hEq : (fun s : ℂ => (Hecke.dedekindPrefactor K s)⁻¹) =
      fun s : ℂ => (d ^ (s / 2))⁻¹ * (Complex.Gammaℂ s)⁻¹ ^
        NumberField.InfinitePlace.nrComplexPlaces K := by
    funext s
    simp [d, Hecke.dedekindPrefactor, IsTotallyComplex.nrRealPlaces_eq_zero,
      mul_inv, inv_pow]
    ring
  rw [hEq]
  exact hpowInv.mul (Complex.differentiable_Gammaℂ_inv.pow _)

/-- The completed factor multiplying the Hecke L-series in the P1 functional equation. -/
def qsP1CompletedFactor [IsTotallyComplex K] (f : Ideal (𝓞 K)) (s : ℂ) : ℂ :=
  ((Ideal.absNorm f : ℝ) : ℂ) ^ (s / 2) * Hecke.dedekindPrefactor K s

/-- The analytic continuation of the raw Hecke series obtained by dividing out the completed
factor from the root-number witness. -/
def qsP1LContinuation [IsTotallyComplex K] (f : Ideal (𝓞 K)) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (qsP1CompletedFactor f s)⁻¹ * Λ s

theorem qsP1Aux_qs_p1_completedFactor_inv_differentiable [IsTotallyComplex K]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) :
    Differentiable ℂ (fun s : ℂ => (qsP1CompletedFactor f s)⁻¹) := by
  let d : ℂ := ((Ideal.absNorm f : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    dsimp [d]
    apply Complex.ofReal_ne_zero.mpr
    intro h
    have hN : Ideal.absNorm f = 0 := by exact_mod_cast h
    exact hf0 (Ideal.absNorm_eq_zero_iff.mp hN)
  have hpow : Differentiable ℂ (fun s : ℂ => d ^ (s / 2)) := by
    exact (differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hd)
  have hpowInv : Differentiable ℂ (fun s : ℂ => (d ^ (s / 2))⁻¹) := by
    apply hpow.inv
    intro s
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hd)
  have hEq : (fun s : ℂ => (qsP1CompletedFactor f s)⁻¹) =
      fun s : ℂ => (Hecke.dedekindPrefactor K s)⁻¹ * (d ^ (s / 2))⁻¹ := by
    funext s
    simp [qsP1CompletedFactor, d, mul_inv, mul_comm]
  rw [hEq]
  exact (qsP1Aux_qs_p1_prefactor_inv_differentiable (K := K)).mul hpowInv



end ArtinPrimitiveRoots.A2

end
