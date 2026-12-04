import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart015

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

open scoped ComplexOrder
open Metric Set Complex
open scoped Topology
set_option maxHeartbeats 1000000
theorem zeroFreeNodeAux_hk_ray_strip_growth [IsTotallyComplex F]
    {m : ClassFieldTheory.RayClassModulus F}
    (ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ) (hψ : ψ ≠ 1)
    (hp : ArtinPrimitiveRoots.Hecke.HKPrimitive ψ)
    (L Ldual : ℂ → ℂ)
    (hLdef : L = ArtinPrimitiveRoots.Hecke.hkEntireL ψ)
    (hLdualDef : Ldual = ArtinPrimitiveRoots.Hecke.hkEntireL (ψ⁻¹))
    (hLd : Differentiable ℂ L) (hLdualD : Differentiable ℂ Ldual)
    (hAgree : ∀ s : ℂ, 1 < s.re → L s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s)
    (hAgreeInv : ∀ s : ℂ, 1 < s.re →
      Ldual s = ArtinPrimitiveRoots.Hecke.LSeriesRay (ψ⁻¹) s)
    (hCeq : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ArtinPrimitiveRoots.Hecke.hkCompleted ψ s =
        ArtinPrimitiveRoots.Hecke.hkCompletedValue L m s)
    (hCdualEq : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s =
        ArtinPrimitiveRoots.Hecke.hkCompletedValue Ldual m s)
    (W : ℂ) (hW : ‖W‖ = 1)
    (hFE : ∀ s : ℂ, ArtinPrimitiveRoots.Hecke.hkCompleted ψ s =
      W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) (1 - s)) :
    ∀ a b : ℝ, a ≤ b → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖L s‖ ≤ C * Real.rpow (2 + |s.im|) A := by
  intro a b hab
  by_cases hdeg : a = b
  · subst b
    obtain ⟨C, hC, e, hline⟩ :=
      zeroFreeNodeAux_hk_ray_line_growth ψ hψ L Ldual hLd hLdualD hAgree hAgreeInv
        hCeq hCdualEq W hW hFE a
    refine ⟨C, (e : ℝ), hC, Nat.cast_nonneg _, ?_⟩
    intro s hsa hsb
    have hre : s.re = a := le_antisymm hsb hsa
    have hs : s = (a : ℂ) + s.im * Complex.I := by
      simpa [hre] using (Complex.re_add_im s).symm
    have hLval : L s = L ((a : ℂ) + s.im * Complex.I) := congrArg L hs
    have hline' : ‖L s‖ ≤ C * (2 + |s.im|) ^ e := by
      calc
        ‖L s‖ = ‖L ((a : ℂ) + s.im * Complex.I)‖ := congrArg norm hLval
        _ ≤ C * (2 + |s.im|) ^ e := hline s.im
    simpa [Real.rpow_natCast] using hline'
  · have hab' : a < b := lt_of_le_of_ne hab hdeg
    obtain ⟨Ca, hCa, ea, hla⟩ :=
      zeroFreeNodeAux_hk_ray_line_growth ψ hψ L Ldual hLd hLdualD hAgree hAgreeInv
        hCeq hCdualEq W hW hFE a
    obtain ⟨Cb, hCb, eb, hlb⟩ :=
      zeroFreeNodeAux_hk_ray_line_growth ψ hψ L Ldual hLd hLdualD hAgree hAgreeInv
        hCeq hCdualEq W hW hFE b
    let E : ℕ := max ea eb
    let B : ℝ := 2 + |a| + |b|
    let strip : Set ℂ := Complex.re ⁻¹' Set.Ioo a b
    let closedStrip : Set ℂ := Complex.re ⁻¹' Set.Icc a b
    let den : ℂ → ℂ := fun z => (B : ℂ) + z
    let G : ℂ → ℂ := fun z => L z / den z ^ E
    have hclosure : closure strip ⊆ closedStrip := by
      apply closure_minimal
      · intro z hz
        change z.re ∈ Set.Ioo a b at hz
        exact ⟨hz.1.le, hz.2.le⟩
      · exact isClosed_Icc.preimage Complex.continuous_re
    have hBleft : 2 ≤ B + a := by
      dsimp [B]
      have ha : -|a| ≤ a := neg_abs_le a
      linarith [ha, abs_nonneg b]
    have hdenRe : ∀ z ∈ closedStrip, 2 ≤ (den z).re := by
      intro z hz
      have hBa : B + a ≤ B + z.re := by linarith [hz.1]
      have hre : (den z).re = B + z.re := by simp [den]
      rw [hre]
      exact hBleft.trans hBa
    have hdenNe : ∀ z ∈ closedStrip, den z ^ E ≠ 0 := by
      intro z hz
      apply pow_ne_zero
      have h := hdenRe z hz
      intro hz0
      have hreal := congrArg Complex.re hz0
      have hzero : (den z).re = 0 := by simpa [den] using hreal
      linarith
    have hdenDiff : Differentiable ℂ (fun z : ℂ => den z ^ E) := by
      fun_prop
    have hGdiff : DifferentiableOn ℂ G (closure strip) := by
      dsimp [G]
      apply hLd.differentiableOn.div hdenDiff.differentiableOn
      intro z hz
      exact hdenNe z (hclosure hz)
    have hGdc : DiffContOnCl ℂ G strip := hGdiff.diffContOnCl
    obtain ⟨Cexp, Bexp, hCexp, hBexp, hprelim⟩ :=
      ArtinPrimitiveRoots.Hecke.hk_entire_L_preliminary_growth ψ hψ hp a b hab
    let c : ℝ := min (Real.pi / (2 * (b - a))) (1 / 2)
    have hcpos : 0 < c := by
      dsimp [c]
      exact lt_min (div_pos Real.pi_pos (by linarith)) (by norm_num)
    have hcsmall : c ≤ 1 := by
      dsimp [c]
      exact le_trans (min_le_right _ _) (by norm_num)
    have hcmargin : c < Real.pi / (b - a) := by
      dsimp [c]
      have hwidth : 0 < b - a := sub_pos.mpr hab'
      have hhalf : Real.pi / (2 * (b - a)) < Real.pi / (b - a) := by
        apply div_lt_div_of_pos_left Real.pi_pos hwidth
        nlinarith
      exact lt_of_le_of_lt (min_le_left _ _) hhalf
    have hdouble : ∃ A₀ B₀ : ℝ, c < Real.pi / (b - a) ∧
        ∀ z : ℂ, a < z.re → z.re < b →
          ‖G z‖ ≤ A₀ * Real.exp (B₀ * Real.exp (c * |z.im|)) := by
      refine ⟨Cexp, Bexp / c, hcmargin, ?_⟩
      intro z hza hzb
      have hzcl : z ∈ closedStrip := ⟨hza.le, hzb.le⟩
      have hDen : 1 ≤ ‖den z ^ E‖ := by
        rw [norm_pow]
        have hnormDen : 1 ≤ ‖den z‖ := by
          have hreal := hdenRe z hzcl
          have hnonneg : 0 ≤ (den z).re := by linarith
          calc
            1 ≤ (den z).re := by linarith
            _ = |(den z).re| := (abs_of_nonneg hnonneg).symm
            _ ≤ ‖den z‖ := Complex.abs_re_le_norm (den z)
        exact one_le_pow₀ hnormDen
      have hGle : ‖G z‖ ≤ ‖L z‖ := by
        dsimp [G]
        rw [norm_div]
        exact div_le_self (norm_nonneg _) hDen
      have hL := hprelim z hza.le hzb.le
      have hL' : ‖L z‖ ≤ Cexp * Real.exp (Bexp * (1 + |z.im|)) := by
        rw [hLdef]
        exact hL
      have hu : 1 + |z.im| ≤ c⁻¹ * Real.exp (c * |z.im|) := by
        have h1 : 1 + c * |z.im| ≤ Real.exp (c * |z.im|) := by
          simpa [add_comm] using Real.add_one_le_exp (c * |z.im|)
        have hmul : c * (1 + |z.im|) ≤ Real.exp (c * |z.im|) := by
          calc
            _ ≤ 1 + c * |z.im| := by nlinarith [hcsmall, abs_nonneg z.im]
            _ ≤ _ := h1
        calc
          1 + |z.im| = c⁻¹ * (c * (1 + |z.im|)) := by field_simp
          _ ≤ c⁻¹ * Real.exp (c * |z.im|) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcpos.le)
      have hexp : Bexp * (1 + |z.im|) ≤
          (Bexp / c) * Real.exp (c * |z.im|) := by
        have h := mul_le_mul_of_nonneg_left hu hBexp.le
        simpa [div_eq_mul_inv, mul_assoc] using h
      exact (hGle.trans hL').trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hexp) (le_of_lt hCexp))
    have hEdgeLine (x : ℝ) (Cx : ℝ) (hCx : 0 < Cx) (ex : ℕ)
        (hline : ∀ t : ℝ, ‖L ((x : ℂ) + t * Complex.I)‖ ≤
          Cx * (2 + |t|) ^ ex) (hexp : ex ≤ E) (hx : x = a ∨ x = b) :
        ∀ z : ℂ, z.re = x → ‖G z‖ ≤ Cx * 2 ^ E := by
      intro z hz
      have hzcl : z ∈ closedStrip := by
        rcases hx with hxa | hxb
        · have hzA : z.re = a := hz.trans hxa
          exact ⟨by rw [hzA], by rw [hzA]; exact hab⟩
        · have hzB : z.re = b := hz.trans hxb
          exact ⟨by rw [hzB]; exact hab, by rw [hzB]⟩
      have hlineZ : ‖L z‖ ≤ Cx * (2 + |z.im|) ^ ex := by
        have hzrepr : (x : ℂ) + z.im * Complex.I = z := by
          calc
            _ = (z.re : ℂ) + z.im * Complex.I := by rw [hz]
            _ = z := Complex.re_add_im z
        calc
          ‖L z‖ = ‖L ((x : ℂ) + z.im * Complex.I)‖ :=
            congrArg (fun w : ℂ => ‖L w‖) hzrepr.symm
          _ ≤ Cx * (2 + |z.im|) ^ ex := hline z.im
      have hdenLower : 2 ≤ ‖den z‖ := by
        have hreal := hdenRe z hzcl
        have hnonneg : 0 ≤ (den z).re := by linarith
        calc
          2 ≤ (den z).re := hreal
          _ = |(den z).re| := (abs_of_nonneg hnonneg).symm
          _ ≤ ‖den z‖ := Complex.abs_re_le_norm (den z)
      have htime : 2 + |z.im| ≤ 2 * ‖den z‖ := by
        have him := Complex.abs_im_le_norm (den z)
        have hIm : |(den z).im| = |z.im| := by simp [den]
        rw [hIm] at him
        nlinarith [hdenLower, him]
      have hpow : (2 + |z.im|) ^ ex ≤ (2 * ‖den z‖) ^ E := by
        calc
          _ ≤ (2 * ‖den z‖) ^ ex :=
            pow_le_pow_left₀ (by positivity : 0 ≤ (2 + |z.im| : ℝ)) htime ex
          _ ≤ (2 * ‖den z‖) ^ E :=
            pow_le_pow_right₀ (by linarith [hdenLower]) hexp
      have hdennorm : ‖den z ^ E‖ = ‖den z‖ ^ E := norm_pow _ _
      have hGnorm : ‖G z‖ = ‖L z‖ / ‖den z‖ ^ E := by
        simp [G, hdennorm, norm_div]
      rw [hGnorm]
      calc
        ‖L z‖ / ‖den z‖ ^ E ≤
            (Cx * (2 * ‖den z‖) ^ E) / ‖den z‖ ^ E :=
          div_le_div_of_nonneg_right
            (hlineZ.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hCx)))
            (by positivity)
        _ = Cx * 2 ^ E := by
          rw [mul_pow]
          field_simp [ne_of_gt
            (lt_of_lt_of_le (show 0 < (2 : ℝ) from by norm_num) hdenLower)] <;> ring
    let Cedge := max (Ca * 2 ^ E) (Cb * 2 ^ E) + 1
    have hEdgeA : ∀ z : ℂ, z.re = a → ‖G z‖ ≤ Cedge := by
      intro z hz
      have h := hEdgeLine a Ca hCa ea hla (Nat.le_max_left ea eb) (Or.inl rfl) z hz
      dsimp [Cedge]
      exact (le_trans h (le_max_left _ _)).trans (by linarith)
    have hEdgeB : ∀ z : ℂ, z.re = b → ‖G z‖ ≤ Cedge := by
      intro z hz
      have h := hEdgeLine b Cb hCb eb hlb (Nat.le_max_right ea eb) (Or.inr rfl) z hz
      dsimp [Cedge]
      exact (le_trans h (le_max_right _ _)).trans (by linarith)
    rcases hdouble with ⟨A₀, B₀, hc₀, hdouble₀⟩
    have hdoublePL : ∃ A₀ B₀ c₀ : ℝ, c₀ < Real.pi / (b - a) ∧
        ∀ z : ℂ, a < z.re → z.re < b →
          ‖G z‖ ≤ A₀ * Real.exp (B₀ * Real.exp (c₀ * |z.im|)) :=
      ⟨A₀, B₀, c, hc₀, hdouble₀⟩
    have hPL := ext_phragmen_lindelof (f := G) (a := a) (b := b)
      (C := Cedge) hGdc hdoublePL hEdgeA hEdgeB
    let M := max |a| |b|
    let K : ℝ := B + M + 1
    have hKpos : 0 < K := by dsimp [K, B, M]; positivity
    refine ⟨Cedge * K ^ E, (E : ℝ), by positivity, Nat.cast_nonneg _, ?_⟩
    intro s hsa hsb
    have hGbound := hPL s hsa hsb
    have hscl : s ∈ closedStrip := ⟨hsa, hsb⟩
    have habs : |s.re| ≤ M := by
      have hM₁ : |a| ≤ M := le_max_left _ _
      have hM₂ : |b| ≤ M := le_max_right _ _
      apply abs_le.mpr
      constructor
      · calc
          -M ≤ -|a| := by linarith
          _ ≤ s.re := by linarith [hscl.1, neg_abs_le a]
      · calc
          s.re ≤ b := hscl.2
          _ ≤ |b| := le_abs_self b
          _ ≤ M := hM₂
    have hnorm : ‖den s‖ ≤ K * (2 + |s.im|) := by
      have htriangle := Complex.norm_le_abs_re_add_abs_im (den s)
      have hreal : |(den s).re| ≤ B + M := by
        change |B + s.re| ≤ B + M
        calc
          |B + s.re| ≤ |B| + |s.re| := abs_add_le _ _
          _ = B + |s.re| := by rw [abs_of_nonneg (by dsimp [B]; positivity)]
          _ ≤ B + M := by nlinarith [habs]
      have hIm : |(den s).im| = |s.im| := by simp [den]
      rw [hIm] at htriangle
      calc
        ‖den s‖ ≤ B + M + |s.im| := htriangle.trans (add_le_add hreal le_rfl)
        _ ≤ K * (2 + |s.im|) := by
          dsimp [K]
          have hBM : 0 ≤ B + M := by dsimp [B, M]; positivity
          have hKM : 1 ≤ B + M + 1 := by linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr hKM) (abs_nonneg s.im)]
    have hrec : L s = G s * den s ^ E := by
      dsimp [G]
      field_simp [hdenNe s hscl]
    have hpow : ‖den s‖ ^ E ≤ K ^ E * (2 + |s.im|) ^ E := by
      calc
        _ ≤ (K * (2 + |s.im|)) ^ E :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm E
        _ = _ := by rw [mul_pow]
    have hpowEq : (2 + |s.im|) ^ E = Real.rpow (2 + |s.im|) (E : ℝ) :=
      (Real.rpow_natCast _ E).symm
    calc
      ‖L s‖ = ‖G s‖ * ‖den s‖ ^ E := by rw [hrec]; simp [norm_pow]
      _ ≤ Cedge * K ^ E * (2 + |s.im|) ^ E :=
        calc
          _ ≤ Cedge * ‖den s‖ ^ E :=
            mul_le_mul_of_nonneg_right hGbound (by positivity)
          _ ≤ Cedge * (K ^ E * (2 + |s.im|) ^ E) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      _ = Cedge * K ^ E * Real.rpow (2 + |s.im|) (E : ℝ) := by rw [hpowEq]



end ArtinPrimitiveRoots.A2
