import ArtinPrimitiveRoots.Theta.EisPart006

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- Uniform scalar height bounds over integral translates of a finite cusp and torus family. -/
theorem scalar_cusp_height_majorant
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) {ι : Type} [Fintype ι]
    (c : ι → Matrix.SpecialLinearGroup (Fin 2) F)
    (δ : ι → Fˣ) (r : P.RP) :
    ∃ z : ArtinPrimitiveRoots.A1.Spec.X F, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)),
        ‖scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL (δ i) * Matrix.SpecialLinearGroup.toGL
            (c i * ArtinPrimitiveRoots.A1.Spec.toSLF F γ)) * P.q r)‖ ≤
          C * ArtinPrimitiveRoots.A1.Spec.normHeight F
            ((c i * ArtinPrimitiveRoots.A1.Spec.toSLF F γ) • z) ^ (1 + 2 * s.re) := by
  classical
  choose Cw hCw hbound using fun w =>
    sectionC_norm_majorant s (Fs.fC w) (Fs.fC_sec w).1 (Fs.fC_sec w).2
  obtain ⟨z, hz⟩ := complex_spherical_height_product (fun w => P.compC w r)
  obtain ⟨Cf, hCf, hfbound⟩ := finite_scalar_integral_translate_bound P G Fs
    (fun i => diagGL (δ i) * Matrix.SpecialLinearGroup.toGL (c i)) r
  let t (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) :=
    c i * ArtinPrimitiveRoots.A1.Spec.toSLF F γ
  let R (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) : P.RP :=
    P.ratRP (diagGL (δ i) * Matrix.SpecialLinearGroup.toGL (t i γ)) * r
  let y (i : ι) (w : InfinitePlace F) : ℂˣ := Units.map w.embedding.toMonoidHom (δ i)
  let U (w : InfinitePlace F) (a : Matrix.SpecialLinearGroup (Fin 2) F) : PGL2 ℂ :=
    QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL
      (ArtinPrimitiveRoots.A1.Spec.toInf F a w)) * P.compC w r
  let A (i : ι) (w : InfinitePlace F) : ℝ :=
    ‖(Complex.normSq (y i w : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)‖ * Cw w
  let Ai (i : ι) : ℝ := ∏ w, A i w
  have hA (i : ι) (w : InfinitePlace F) : 0 ≤ A i w :=
    mul_nonneg (norm_nonneg _) (hCw w)
  have hAi (i : ι) : 0 ≤ Ai i := Finset.prod_nonneg fun w _ => hA i w
  have hdiag (i : ι) (w : InfinitePlace F) :
      Matrix.GeneralLinearGroup.map w.embedding (diagGL (δ i)) = diagM ℂ (y i w) := by
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.GeneralLinearGroup.map, diagGL, diagM, y]
  have hsl (w : InfinitePlace F) (a : Matrix.SpecialLinearGroup (Fin 2) F) :
      Matrix.GeneralLinearGroup.map w.embedding (Matrix.SpecialLinearGroup.toGL a) =
        Matrix.SpecialLinearGroup.toGL (ArtinPrimitiveRoots.A1.Spec.toInf F a w) := by
    apply Units.ext
    rfl
  have hcomp (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) (w : InfinitePlace F) :
      P.compC w (R i γ) = QuotientGroup.mk (diagM ℂ (y i w)) * U w (t i γ) := by
    dsimp only [R]
    rw [map_mul, P.compC_ratRP, map_mul, hdiag, hsl, QuotientGroup.mk_mul]
    exact mul_assoc _ _ _
  have hzero : upperM ℂ 0 = 1 := by
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [upperM]
  have hsec (w : InfinitePlace F) (a : ℂˣ) (k : PGL2 ℂ) :
      Fs.fC w (QuotientGroup.mk (diagM ℂ a) * k) =
        (Complex.normSq (a : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s) * Fs.fC w k := by
    simpa only [hzero, QuotientGroup.mk_one, one_mul] using (Fs.fC_sec w).1 0 a k
  have hlocal (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) (w : InfinitePlace F) :
      ‖Fs.fC w (P.compC w (R i γ))‖ ≤ A i w * ‖sphC (s.re : ℂ) (U w (t i γ))‖ := by
    rw [hcomp, hsec, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbound w (U w (t i γ))) (norm_nonneg _)).trans_eq
      (by dsimp [A]; ring)
  have hheight (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) :
      (∏ w, ‖sphC (s.re : ℂ) (U w (t i γ))‖) =
        ArtinPrimitiveRoots.A1.Spec.normHeight F ((t i γ) • z) ^ (1 + 2 * s.re) :=
    hz s.re (t i γ)
  have hheight_nonneg (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) :
      0 ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F ((t i γ) • z) ^ (1 + 2 * s.re) := by
    rw [← hheight]
    exact Finset.prod_nonneg fun w _ => norm_nonneg _
  have hinf (i : ι) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) :
      (∏ w, ‖Fs.fC w (P.compC w (R i γ))‖) ≤
        Ai i * ArtinPrimitiveRoots.A1.Spec.normHeight F ((t i γ) • z) ^ (1 + 2 * s.re) := by
    calc
      _ ≤ ∏ w, A i w * ‖sphC (s.re : ℂ) (U w (t i γ))‖ :=
        Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) (fun w _ => hlocal i γ w)
      _ = _ := by rw [Finset.prod_mul_distrib, hheight]
  refine ⟨z, Cf * ∑ i, Ai i, mul_nonneg hCf (Finset.sum_nonneg fun i _ => hAi i), ?_⟩
  intro i γ
  have hq : P.q (R i γ) =
      P.tc.rat (diagGL (δ i) * Matrix.SpecialLinearGroup.toGL (t i γ)) * P.q r := by
    simp only [R, map_mul, P.q_ratRP]
  change ‖scalarOf P G Fs.f Fs.fC
    (P.tc.rat (diagGL (δ i) * Matrix.SpecialLinearGroup.toGL (t i γ)) * P.q r)‖ ≤ _
  rw [← hq, (scalarOf_q P G Fs (R i γ)).2, norm_mul, norm_prod]
  have hf : ‖∏ᶠ v, G.lam v (Fs.f v (P.compF v (R i γ)))‖ ≤ Cf := by
    simpa only [R, t, map_mul, mul_assoc] using hfbound i γ
  calc
    _ ≤ Cf * (Ai i * ArtinPrimitiveRoots.A1.Spec.normHeight F ((t i γ) • z) ^
        (1 + 2 * s.re)) :=
      mul_le_mul hf (hinf i γ) (Finset.prod_nonneg fun w _ => norm_nonneg _) hCf
    _ = (Cf * Ai i) * ArtinPrimitiveRoots.A1.Spec.normHeight F ((t i γ) • z) ^
        (1 + 2 * s.re) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hAi a) (Finset.mem_univ i)) hCf)
      (hheight_nonneg i γ)

/-- Every nonzero scalar summand has a cusp representative in one finite torus family. -/
theorem finite_supported_cusp_representatives
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)))
    {ι : Type} [Fintype ι] (σ : ι → Matrix.SpecialLinearGroup (Fin 2) F)
    (hσ : Function.Surjective
      (fun p : (Σ i, ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ (σ i)) =>
        Quotient.mk
          (QuotientGroup.rightRel (ArtinPrimitiveRoots.A1.Spec.borelSL F))
          ((σ p.1)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
            ((p.2.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)))))
    (r : P.RP) :
    ∃ U : Set (Fˣ ⧸ G.Δ), U.Finite ∧
      ∀ β : Quotient (QuotientGroup.rightRel (Bstar G)),
        scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out β) * P.q r) ≠ 0 →
        ∃ (i : ι) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ (σ i))
          (δ : Fˣ ⧸ G.Δ), δ ∈ U ∧
            β = Quotient.mk (QuotientGroup.rightRel (Bstar G))
              (diagGL (Quotient.out δ) * Matrix.SpecialLinearGroup.toGL
                ((σ i)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
                  ((q.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)))) := by
  classical
  obtain ⟨U, hU, hsupport⟩ := finite_integral_translate_torus_support P G Fs
    (fun i => Matrix.SpecialLinearGroup.toGL ((σ i)⁻¹)) r
  have hdiag_mul (a d : Fˣ) : diagGL (a * d) = diagGL a * diagGL d := by
    apply Units.ext
    ext j l
    fin_cases j <;> fin_cases l <;>
      simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag_mem (a : Fˣ) (ha : a ∈ G.Δ) : diagGL a ∈ Bstar G := by
    change (diagGL a : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      ∃ d ∈ G.Δ, (diagGL a : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (d : F) * (diagGL a : Matrix (Fin 2) (Fin 2) F) 1 1
    exact ⟨by simp [diagGL], a, ha, by simp [diagGL]⟩
  have hcomp (a : Fˣ) (x : P.RP) (v : FinPlace F) :
      P.compF v (P.ratRP (diagGL a) * x) =
        (P.loc v).a (toLoc v a) * P.compF v x := by
    have hdiag : Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))
        (diagGL a) = diagM (v.adicCompletion F) (toLoc v a) := by
      apply Units.ext
      ext j l
      fin_cases j <;> fin_cases l <;>
        simp [Matrix.GeneralLinearGroup.map, diagGL, diagM, toLoc]
    rw [map_mul, P.compF_ratRP, hdiag, ← (P.loc v).sec_a]
  refine ⟨U, hU, ?_⟩
  intro β hβ
  obtain ⟨i, q, a, b, hb, hfactor⟩ :=
    rational_cusp_factorization P G Γ σ hσ (Quotient.out β)
  let γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F) := (q.out : Γ)
  let k : GL (Fin 2) F := Matrix.SpecialLinearGroup.toGL
    ((σ i)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F γ)
  let δ : Fˣ ⧸ G.Δ := QuotientGroup.mk a
  let d : Fˣ := Quotient.out δ
  let e : Fˣ := a * d⁻¹
  have he : e ∈ G.Δ := by
    have heq : (QuotientGroup.mk a : Fˣ ⧸ G.Δ) = QuotientGroup.mk d :=
      (QuotientGroup.out_eq' δ).symm
    simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp heq)
  let b' : GL (Fin 2) F := b * diagGL e
  have hb' : b' ∈ Bstar G := (Bstar G).mul_mem hb (hdiag_mem e he)
  have had : a = e * d := by dsimp only [e]; group
  have hfactor' : Quotient.out β = b' * (diagGL d * k) := by
    change Quotient.out β = b * diagGL a * k at hfactor
    rw [hfactor, had, hdiag_mul]
    dsimp only [b']
    group
  have hscalar :
      scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out β) * P.q r) =
        scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL d * k) * P.q r) := by
    rw [hfactor', map_mul, mul_assoc]
    exact (scalarOf_invariance P G Fs).1 b' hb' _
  let x : P.RP := P.ratRP k * r
  let y : P.RP := P.ratRP (diagGL d) * x
  have hq : P.q y = P.tc.rat (diagGL d * k) * P.q r := by
    simp only [y, x, map_mul, P.q_ratRP, mul_assoc]
  have hnonzero : scalarOf P G Fs.f Fs.fC (P.q y) ≠ 0 := by
    rw [hq]
    exact fun h => hβ (hscalar.trans h)
  rw [(scalarOf_q P G Fs y).2] at hnonzero
  have hfinite :
      (∏ᶠ v, G.lam v (Fs.f v ((P.loc v).a (toLoc v d) * P.compF v x))) ≠ 0 := by
    simpa only [y, hcomp] using (mul_ne_zero_iff.mp hnonzero).1
  have hk : k = Matrix.SpecialLinearGroup.toGL ((σ i)⁻¹) *
      Matrix.SpecialLinearGroup.toGL (ArtinPrimitiveRoots.A1.Spec.toSLF F γ) := by
    dsimp only [k]
    rw [map_mul]
  have hδ : δ ∈ U := by
    apply hsupport i γ
    change (∏ᶠ v, G.lam v (Fs.f v ((P.loc v).a (toLoc v d) *
      P.compF v (P.ratRP (Matrix.SpecialLinearGroup.toGL ((σ i)⁻¹) *
        Matrix.SpecialLinearGroup.toGL (ArtinPrimitiveRoots.A1.Spec.toSLF F γ)) * r)))) ≠ 0
    simpa only [x, hk] using hfinite
  refine ⟨i, q, δ, hδ, ?_⟩
  change β = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (diagGL d * k)
  calc
    β = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (Quotient.out β) :=
      (Quotient.out_eq β).symm
    _ = _ := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      rw [hfactor']
      simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using (Bstar G).inv_mem hb'


end Eis

end ArtinPrimitiveRoots.A1.Theta
