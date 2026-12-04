import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart005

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

theorem zeroFreeNodeAux_detector_series_summable (f : Ideal (𝓞 F) → ℂ)
    (hb : ∀ I, ‖f I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      f I.1 * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) := by
  classical
  let c : ℕ → ℂ := ArtinPrimitiveRoots.Hecke.coeff (zeroFreeNodeAux_detectorRayZeroChar (F := F))
  have hc : LSeriesSummable c (s.re : ℂ) := by
    simpa [c, LSeriesSummable] using
      ArtinPrimitiveRoots.Hecke.LSeriesSummable_coeff (zeroFreeNodeAux_detectorRayZeroChar (F := F))
        (by simpa using hs)
  have hcnorm : Summable (fun n => ‖LSeries.term c (s.re : ℂ) n‖) := hc.norm
  let N (n : ℕ) := zeroFreeNodeAux_detectorRayNormFiber (F := F) n
  let g : (Σ n, N n) → ℝ := fun p =>
    ‖if p.2.1 = ⊥ then 0 else f p.2.1 * ((Ideal.absNorm p.2.1 : ℕ) : ℂ) ^ (-s)‖
  have hfib (n : ℕ) : Summable (fun I : N n => g ⟨n, I⟩) := by
    letI : Fintype (N n) := @Fintype.ofFinite _
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n)
    exact Summable.of_finite
  have hbound (n : ℕ) : (∑' I : N n, g ⟨n, I⟩) ≤
      ‖LSeries.term c (s.re : ℂ) n‖ := by
    by_cases hn : n = 0
    · subst n
      letI : Fintype (N 0) := @Fintype.ofFinite _
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) 0)
      have hbot : ∀ I : N 0, I.1 = ⊥ := by
        intro I
        apply Ideal.absNorm_eq_zero_iff.mp
        simpa using I.2
      simp [g, hbot]
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      letI : Fintype (N n) := @Fintype.ofFinite _
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n)
      have hterm (I : N n) : g ⟨n, I⟩ ≤ Real.rpow (n : ℝ) (-s.re) := by
        have hIbot : I.1 ≠ ⊥ := by
          intro h
          have hzero : Ideal.absNorm I.1 = 0 := by rw [h]; simp
          have h0n : (0 : ℕ) = n := hzero.symm.trans I.2
          exact hn h0n.symm
        have hnormIpos : 0 < (Ideal.absNorm I.1 : ℝ) := by
          rw [I.2]
          exact hnpos
        have hpow : ‖((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)‖ =
            Real.rpow (n : ℝ) (-s.re) := by
          rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hnormIpos, I.2]
          congr 1
        change ‖if I.1 = ⊥ then 0 else
          f I.1 * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)‖ ≤ _
        rw [if_neg hIbot, norm_mul, hpow]
        simpa using mul_le_mul_of_nonneg_right (hb I.1)
          (Real.rpow_nonneg hnpos.le (-s.re))
      calc
        (∑' I : N n, g ⟨n, I⟩) = ∑ I : N n, g ⟨n, I⟩ := by rw [tsum_fintype]
        _ ≤ ∑ _I : N n, Real.rpow (n : ℝ) (-s.re) :=
          Finset.sum_le_sum fun I _ => hterm I
        _ = (Nat.card (N n) : ℝ) * Real.rpow (n : ℝ) (-s.re) := by simp
        _ = ‖LSeries.term c (s.re : ℂ) n‖ := by
          rw [LSeries.norm_term_eq, if_neg hn]
          have hcval : c n = (Nat.card (N n) : ℂ) := by
            exact zeroFreeNodeAux_detectorRayZeroCoeff_eq_card hn
          rw [hcval, Complex.norm_natCast]
          simp only [Complex.ofReal_re]
          change (Nat.card (N n) : ℝ) * Real.rpow (n : ℝ) (-s.re) =
            (Nat.card (N n) : ℝ) / Real.rpow (n : ℝ) s.re
          have hpowNeg : Real.rpow (n : ℝ) (-s.re) =
              (Real.rpow (n : ℝ) s.re)⁻¹ := Real.rpow_neg hnpos.le s.re
          rw [hpowNeg, div_eq_mul_inv]
  have houter : Summable (fun n => ∑' I : N n, g ⟨n, I⟩) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg fun I => norm_nonneg _)
      hbound hcnorm
  have hsigma : Summable g :=
    (summable_sigma_of_nonneg (fun p => norm_nonneg _)).mpr ⟨hfib, houter⟩
  let e : (Σ n, N n) ≃ Ideal (𝓞 F) := Equiv.sigmaFiberEquiv Ideal.absNorm
  let φ : Ideal (𝓞 F) → ℝ := fun I =>
    ‖if I = ⊥ then 0 else f I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖
  have hcomp : g = φ ∘ e := by funext p; rfl
  have hfullNorm : Summable (fun I : Ideal (𝓞 F) =>
      ‖if I = ⊥ then 0 else f I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)‖) :=
    e.summable_iff.mp (hcomp ▸ hsigma)
  have hfull : Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then 0 else f I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) :=
    Summable.of_norm hfullNorm
  exact (hfull.comp_injective Subtype.val_injective).congr fun I => by simp [I.property]

theorem zeroFreeNodeAux_detector_euler_uniform_bound :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F), IsOfFinOrder ω →
        ∀ (L : HeckeLContinuation ω) (s : ℂ), 4 ≤ s.re → ‖L.value s‖ ≤ M := by
  classical
  let bterm (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) : ℂ :=
    ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(2 : ℂ))
  have hbbase : Summable bterm := by
    simpa [bterm] using zeroFreeNodeAux_detector_series_summable (fun _ : Ideal (𝓞 F) => 1)
      (by intro I; simp) (s := (2 : ℂ)) (by norm_num)
  let M : ℝ := ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥}, ‖bterm J‖
  have hM : 0 ≤ M := by dsimp [M]; exact tsum_nonneg fun _ => norm_nonneg _
  refine ⟨M, hM, ?_⟩
  intro ω hω L s hs
  have hωbound : ∀ I, ‖ω.idealValue I‖ ≤ 1 := by
    intro I
    exact ArtinPrimitiveRoots.A2.Proofs.A2ZeroDetect.idealValue_norm_le_one_of_finOrder
      ω hω I
  have hseries := zeroFreeNodeAux_detector_series_summable ω.idealValue hωbound (by linarith : 1 < s.re)
  have hterm (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      ‖ω.idealValue J.1 * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖bterm J‖ := by
    have hNnat : 0 < Ideal.absNorm J.1 := by
      exact Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨J.1, mem_nonZeroDivisors_iff_ne_zero.mpr J.2⟩
    have hN : (1 : ℝ) ≤ (Ideal.absNorm J.1 : ℝ) := by exact_mod_cast hNnat
    have hsNorm : ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)‖ =
        Real.rpow (Ideal.absNorm J.1 : ℝ) (-s.re) := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hNnat)]
      simp
    have hbNorm : ‖bterm J‖ = Real.rpow (Ideal.absNorm J.1 : ℝ) (-2) := by
      dsimp [bterm]
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hNnat)]
      simp
    have hpow : Real.rpow (Ideal.absNorm J.1 : ℝ) (-s.re) ≤
        Real.rpow (Ideal.absNorm J.1 : ℝ) (-2) := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      linarith
    calc
      _ = ‖ω.idealValue J.1‖ *
            ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)‖ := by simp [norm_mul]
      _ ≤ 1 * Real.rpow (Ideal.absNorm J.1 : ℝ) (-s.re) := by
        rw [hsNorm]
        exact mul_le_mul_of_nonneg_right (hωbound J.1)
          (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := by rw [hbNorm]; simpa using hpow
  calc
    ‖L.value s‖ = ‖heckeLSeries ω s‖ := by rw [L.agrees s (by linarith)]
    _ ≤ ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          ‖ω.idealValue J.1 * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)‖ :=
      norm_tsum_le_tsum_norm hseries.norm
    _ ≤ M := by
      dsimp [M]
      exact hseries.norm.tsum_le_tsum hterm hbbase.norm

theorem zeroFreeNodeAux_detector_L_strip_growth
    (A_F ρ δ C₀ U β γ : ℝ) (hAF : 0 < A_F) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hC₀ : 0 < C₀) (hU : 2 ≤ U)
    (hβ : 996 / 1000 ≤ β) (hβone : β ≤ 1)
    (hγ : |γ| ≤ 4 * Real.rpow U ρ)
    (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (𝔣 : Ideal (𝓞 F))
    (hprim : IsPrimitiveConductor ω 𝔣) (hω : IsOfFinOrder ω) (hnon : ω ≠ 1)
    (L : HeckeLContinuation ω) (hNf : (Ideal.absNorm 𝔣 : ℝ) ≤ C₀ * U)
    (Cg Meuler : ℝ) (hCg : 0 < Cg) (hMeuler : 0 ≤ Meuler)
    (hGrowthAt : ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F), IsOfFinOrder ω → ω ≠ 1 →
      ∀ (f : Ideal (𝓞 F)), IsPrimitiveConductor ω f →
        ∀ (L : HeckeLContinuation ω) (s : ℂ),
          3 / 1000 ≤ s.re → s.re ≤ 4 →
            ‖L.value s‖ ≤ Cg * Real.rpow (Ideal.absNorm f : ℝ) (1 / 2 + δ) *
              Real.rpow (2 + |s.im|) A_F)
    (hEuler : ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F), IsOfFinOrder ω →
      ∀ (L : HeckeLContinuation ω) (s : ℂ), 4 ≤ s.re → ‖L.value s‖ ≤ Meuler)
    {c : ℝ} (hc : 1 < c) :
    ∀ z : ℂ, 1 / 2 - β ≤ z.re → z.re ≤ c →
      ‖L.value (β + γ * Complex.I + z)‖ ≤
        (Cg * Real.rpow (C₀ * U) (1 / 2 + δ) * Real.rpow 6 A_F *
          Real.rpow U (A_F * ρ) + Meuler + 1) *
            (1 + |z.im|) ^ Nat.ceil A_F := by
  classical
  let n : ℕ := Nat.ceil A_F
  let α : ℝ := 1 / 2 + δ
  let Q : ℝ := C₀ * U
  let H : ℝ := Cg * Real.rpow Q α * Real.rpow 6 A_F * Real.rpow U (A_F * ρ)
  let A : ℝ := H + Meuler + 1
  have hUone : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hAFn : A_F ≤ (n : ℝ) := by dsimp [n]; exact Nat.le_ceil A_F
  have hαnonneg : 0 ≤ α := by dsimp [α]; linarith
  have hqfpos : 0 < (Ideal.absNorm 𝔣 : ℝ) := by
    have hqnat := Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔣, mem_nonZeroDivisors_iff_ne_zero.mpr hprim.1⟩
    exact_mod_cast hqnat
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hQnorm : (Ideal.absNorm 𝔣 : ℝ) ≤ Q := by simpa [Q] using hNf
  have hUrho : 1 ≤ Real.rpow U ρ := Real.one_le_rpow hUone hρ.le
  have hgammaBound : 2 + |γ| ≤ 6 * Real.rpow U ρ := by
    have hγ' : 2 + |γ| ≤ 2 + 4 * Real.rpow U ρ := by linarith
    have hscale : 2 + 4 * Real.rpow U ρ ≤ 6 * Real.rpow U ρ := by
      nlinarith [hUrho]
    exact hγ'.trans hscale
  have hheightBound (z : ℂ) :
      Real.rpow (2 + |γ + z.im|) A_F ≤
        Real.rpow 6 A_F * Real.rpow U (A_F * ρ) * (1 + |z.im|) ^ n := by
    have habs : 2 + |γ + z.im| ≤ (2 + |γ|) * (1 + |z.im|) := by
      have habsAdd := abs_add_le γ z.im
      nlinarith [abs_nonneg γ, abs_nonneg z.im]
    have hbase : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    have htime : Real.rpow (1 + |z.im|) A_F ≤ (1 + |z.im|) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase hAFn
    have hgamma : Real.rpow (2 + |γ|) A_F ≤
        Real.rpow (6 * Real.rpow U ρ) A_F :=
      Real.rpow_le_rpow (by positivity) hgammaBound (by positivity)
    have hmul : Real.rpow (6 * Real.rpow U ρ) A_F =
        Real.rpow 6 A_F * Real.rpow (Real.rpow U ρ) A_F :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity)
    have hmulPower : Real.rpow (Real.rpow U ρ) A_F =
        Real.rpow U (ρ * A_F) :=
      (Real.rpow_mul (by positivity : 0 ≤ U) ρ A_F).symm
    calc
      _ ≤ Real.rpow ((2 + |γ|) * (1 + |z.im|)) A_F :=
        Real.rpow_le_rpow (by positivity) habs (by positivity)
      _ = Real.rpow (2 + |γ|) A_F * Real.rpow (1 + |z.im|) A_F :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ Real.rpow (6 * Real.rpow U ρ) A_F *
            Real.rpow (1 + |z.im|) A_F := by
        exact mul_le_mul_of_nonneg_right hgamma
          (Real.rpow_nonneg (by positivity) _)
      _ = Real.rpow 6 A_F * Real.rpow (Real.rpow U ρ) A_F *
            Real.rpow (1 + |z.im|) A_F := by
        exact congrArg (fun x => x * Real.rpow (1 + |z.im|) A_F) hmul
      _ = Real.rpow 6 A_F * Real.rpow U (ρ * A_F) *
            Real.rpow (1 + |z.im|) A_F := by
        exact congrArg (fun x => Real.rpow 6 A_F * x * Real.rpow (1 + |z.im|) A_F)
          hmulPower
      _ = Real.rpow 6 A_F * Real.rpow U (A_F * ρ) *
            Real.rpow (1 + |z.im|) A_F := by rw [mul_comm ρ A_F]
      _ ≤ Real.rpow 6 A_F * Real.rpow U (A_F * ρ) *
            (1 + |z.im|) ^ n := by
        have hcoef : 0 ≤ Real.rpow 6 A_F * Real.rpow U (A_F * ρ) :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by linarith) _)
        exact mul_le_mul_of_nonneg_left htime hcoef
  have hHnonneg : 0 ≤ H := by dsimp [H, Q, α]; positivity
  have hAeq : A = Cg * Real.rpow (C₀ * U) (1 / 2 + δ) *
      Real.rpow 6 A_F * Real.rpow U (A_F * ρ) + Meuler + 1 := by
    dsimp [A, H, Q, α]
  intro z hzlo hzhi
  let w : ℂ := (β : ℂ) + γ * Complex.I + z
  have hwre : w.re = β + z.re := by simp [w]
  have hwim : w.im = γ + z.im := by simp [w]
  have hwlo : 1 / 2 ≤ w.re := by rw [hwre]; linarith
  by_cases hwhi : w.re ≤ 4
  · have hconv := hGrowthAt ω hω hnon 𝔣 hprim L w
      (by linarith : 3 / 1000 ≤ w.re) hwhi
    have hcondpow :
        Real.rpow (Ideal.absNorm 𝔣 : ℝ) α ≤ Real.rpow Q α :=
      Real.rpow_le_rpow (le_of_lt hqfpos) hQnorm hαnonneg
    have hbound :
        ‖L.value w‖ ≤ Cg * Real.rpow Q α *
          Real.rpow 6 A_F * Real.rpow U (A_F * ρ) *
            (1 + |z.im|) ^ n := by
      calc
        _ ≤ Cg * Real.rpow (Ideal.absNorm 𝔣 : ℝ) α *
              Real.rpow (2 + |w.im|) A_F := hconv
        _ ≤ Cg * Real.rpow Q α * Real.rpow (2 + |w.im|) A_F := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcondpow hCg.le)
            (Real.rpow_nonneg (by positivity) _)
        _ ≤ Cg * Real.rpow Q α *
              (Real.rpow 6 A_F * Real.rpow U (A_F * ρ) *
                (1 + |z.im|) ^ n) := by
          have hcoef : 0 ≤ Cg * Real.rpow Q α :=
            mul_nonneg hCg.le (Real.rpow_nonneg (by positivity) _)
          have h := mul_le_mul_of_nonneg_left (hheightBound z) hcoef
          simpa [hwim] using h
        _ = H * (1 + |z.im|) ^ n := by dsimp [H]; ring
    calc
      ‖L.value (β + γ * Complex.I + z)‖ = ‖L.value w‖ := by simp [w]
      _ ≤ H * (1 + |z.im|) ^ n := hbound
      _ ≤ A * (1 + |z.im|) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [A]
        linarith
      _ = (Cg * Real.rpow (C₀ * U) (1 / 2 + δ) * Real.rpow 6 A_F *
            Real.rpow U (A_F * ρ) + Meuler + 1) * (1 + |z.im|) ^ n := by
        rw [hAeq]
  · have hw4 : 4 ≤ w.re := le_of_not_ge hwhi
    have hEulerBound := hEuler ω hω L w hw4
    have hbase1 : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    have hpoly : 1 ≤ (1 + |z.im|) ^ n := one_le_pow₀ hbase1
    calc
      ‖L.value (β + γ * Complex.I + z)‖ = ‖L.value w‖ := by simp [w]
      _ ≤ Meuler := hEulerBound
      _ ≤ A := by dsimp [A]; linarith
      _ ≤ A * (1 + |z.im|) ^ n :=
        le_mul_of_one_le_right (by positivity) hpoly
      _ = (Cg * Real.rpow (C₀ * U) (1 / 2 + δ) * Real.rpow 6 A_F *
            Real.rpow U (A_F * ρ) + Meuler + 1) * (1 + |z.im|) ^ n := by
        rw [hAeq]



end ArtinPrimitiveRoots.A2
