import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart001

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

theorem zeroFreeNodeAux_detector_mollifier_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ), 2 ≤ U →
      ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F), IsOfFinOrder ω →
        ∀ s : ℂ, 1 / 2 ≤ s.re →
          ‖mollifier U ω.idealValue s‖ ≤ C * U := by
  obtain ⟨Cpartial, hCpartial, hpartial⟩ :=
    zeroFreeNodeAux_detector_ideal_rpow_partial_sum_bound (F := F)
  refine ⟨Cpartial, hCpartial, ?_⟩
  intro U hU ω hω s hs
  classical
  let X : ℕ := ⌊U ^ 2⌋₊
  let S : Finset (Ideal (𝓞 F)) :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) X).toFinset
  have hUpos : 0 < U := by linarith
  have hXone : 1 ≤ X := by
    have hU2 : (1 : ℝ) ≤ U ^ 2 := by nlinarith
    exact (Nat.le_floor_iff (show 0 ≤ U ^ 2 by positivity)).2 (by exact_mod_cast hU2)
  have hXle : (X : ℝ) ≤ U ^ 2 := by
    dsimp [X]
    exact Nat.floor_le (by positivity)
  have hroot : Real.sqrt (X : ℝ) ≤ U := by
    have hXnonneg : 0 ≤ (X : ℝ) := by positivity
    have hsquare := Real.sq_sqrt hXnonneg
    have hUnonneg : 0 ≤ U := le_of_lt hUpos
    nlinarith
  have hterm (I : Ideal (𝓞 F)) :
      ‖(idealMoebius I : ℂ) * ω.idealValue I *
          ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖ ≤
        if I = ⊥ then 0 else Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2) := by
    by_cases hI : I = ⊥
    · simp [hI, ArtinPrimitiveRoots.A2.idealMoebius]
    · have hNnat : 0 < Ideal.absNorm I := by
        exact Ideal.absNorm_pos_of_nonZeroDivisors
          ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr (by
            simpa [Ideal.zero_eq_bot] using hI)⟩
      have hN : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast hNnat
      have hmu : ‖(idealMoebius I : ℂ)‖ ≤ 1 := by
        unfold ArtinPrimitiveRoots.A2.idealMoebius
        split_ifs <;> simp
      have hωI : ‖ω.idealValue I‖ ≤ 1 :=
        ArtinPrimitiveRoots.A2.Proofs.A2ZeroDetect.idealValue_norm_le_one_of_finOrder
          ω hω I
      have hpowNorm :
          ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖ =
            Real.rpow (Ideal.absNorm I : ℝ) (-s.re) := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hNnat)]
        simp
      have hpow :
          Real.rpow (Ideal.absNorm I : ℝ) (-s.re) ≤
            Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        linarith
      have hpowNonneg : 0 ≤ Real.rpow (Ideal.absNorm I : ℝ) (-s.re) :=
        Real.rpow_nonneg (by positivity) _
      rw [if_neg hI]
      calc
        _ = ‖(idealMoebius I : ℂ)‖ * ‖ω.idealValue I‖ *
              ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖ := by simp [norm_mul, mul_assoc]
        _ ≤ 1 * 1 * Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2) := by
          rw [hpowNorm]
          gcongr
        _ = _ := by ring
  have hsum :
      ‖mollifier U ω.idealValue s‖ ≤
        ∑ I ∈ S, if I = ⊥ then 0 else Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2) := by
    unfold mollifier
    calc
      _ ≤ ∑ I ∈ S,
            ‖(idealMoebius I : ℂ) * ω.idealValue I *
              ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun I hI => hterm I
  have hpartialU := hpartial X hXone
  have hnormB :
      (∑ I ∈ S, if I = ⊥ then 0 else Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2)) ≤
        Cpartial * U := by
    calc
      _ = (∑ I ∈ (Ideal.finite_setOfPred_absNorm_le
          (S := 𝓞 F) X).toFinset,
            if I = ⊥ then 0 else Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2)) := by rfl
      _ ≤ Cpartial * Real.sqrt X := hpartialU
      _ ≤ Cpartial * U := mul_le_mul_of_nonneg_left hroot hCpartial.le
  exact hsum.trans hnormB



end ArtinPrimitiveRoots.A2
