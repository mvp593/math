import ArtinPrimitiveRoots.Theta.EisPart008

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

/-- `κ_F = vol(F\𝔸)` for `Π_v μ_v × Lebesgue`: the covolume `2^{-r}|d_F|^{1/2}` of `O_F ⊂ ℂ^r`. -/
def κF (F : Type) [Field F] [NumberField F] : ℝ :=
  (2 : ℝ) ^ (-(numComplex F : ℤ)) * Real.sqrt |(NumberField.discr F : ℝ)|

/-- `Π_{v ∉ T0} c_v(s)` (P-RES identifies it with `ζ_F^{T0}(6s)/ζ_F^{T0}(6s+1)`). -/
def cprod (T0 : Finset (FinPlace F)) (s : ℂ) : ℂ := ∏' v : {v : FinPlace F // v ∉ T0}, cv v.1 s

/-- The spherical vector of `I(T.weyl, -s)` at `v ∉ T0` (from `spherical_section`). -/
def sphWeyl (P : CoverPackage D S H A) (G : GlobalDatum P) (v : FinPlace F) (hv : v ∉ S.Sf)
    (s : ℂ) : (P.loc v).L → (G.T v).V :=
  (spherical_section (P.loc v) (P.tame v hv) (G.T v).weyl (G.B v hv).weyl
    (fun h => hv (S.over6 v h)) (-s)).choose

/-- **def:intertwined-scalar**: `Φ^M = κ_F⁻¹ · Π_{v∉T0} c_v(s) · scalar section of
`(M_v f_v)_{v∈T0} ⊗ (f°'_v)_{v∉T0} ⊗ (M_w f_w)_w`. -/
def scalarM (P : CoverPackage D S H A) (G : GlobalDatum P) (μ : ∀ v : FinPlace F, LocHaar v)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G) : ℂ :=
  (κF F)⁻¹ * cprod Fs.T0 s *
    scalarOf P G (fun v => if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
        else sphWeyl P G v (fun h => hv (Fs.sub h)) s)
      (fun w => intertwineC (Fs.fC w)) g

/-- **def:whittaker-E**: the unfolded Whittaker coefficient
`W_E(g) = κ_F⁻¹ Σ_{δ ∈ F^×/Δ} Π_v lam_v(σ_v(a(δ)) 𝒥_v(π(g_v) f_v)) · Π_w 𝒥_w(π(g_w) f_w)`. -/
def whittakerE (P : CoverPackage D S H A) (G : GlobalDatum P) (μ : ∀ v : FinPlace F, LocHaar v)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G) : ℂ :=
  (κF F)⁻¹ * ∑' δ : Fˣ ⧸ G.Δ,
    (∏ᶠ v, G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
      (jacquet (P.loc v) A (μ v) (rtr (P.compF v (Function.surjInv P.q_surj g)) (Fs.f v))))) *
    ∏ w, jacquetC (rtr (P.compC w (Function.surjInv P.q_surj g)) (Fs.fC w))

/-- Rational Bruhat factorization with a Bstar left factor in both cells. -/
theorem rational_bruhat_factorization
    (P : CoverPackage D S H A) (G : GlobalDatum P) (g : GL (Fin 2) F) :
    (∃ (δ : Fˣ) (b : GL (Fin 2) F), b ∈ Bstar G ∧ g = b * diagGL δ) ∨
    (∃ (δ : Fˣ) (x : F) (b : GL (Fin 2) F),
      b ∈ Bstar G ∧ g = b * diagGL δ * weylGL * upperGL x) := by
  classical
  have hB (r : Fˣ) (x : F) : scalarGL r * upperGL x ∈ Bstar G := by
    change ((scalarGL r * upperGL x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      ∃ δ ∈ G.Δ, ((scalarGL r * upperGL x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (δ : F) * ((scalarGL r * upperGL x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1
    refine ⟨?_, 1, G.Δ.one_mem, ?_⟩ <;>
      simp [scalarGL, upperGL, Matrix.mul_apply, Fin.sum_univ_two]
  let a : F := g 0 0
  let b : F := g 0 1
  let c : F := g 1 0
  let d : F := g 1 1
  have hdet : a * d - b * c ≠ 0 := by
    simpa [a, b, c, d, Matrix.det_fin_two] using g.det_ne_zero
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro hd
      exact hdet (by simp [hc, hd])
    have ha : a ≠ 0 := by
      intro ha
      exact hdet (by simp [ha, hc])
    have hc0 : g 1 0 = 0 := hc
    have hd0 : g 1 1 ≠ 0 := hd
    let r : Fˣ := Units.mk0 d hd
    let δ : Fˣ := Units.mk0 (a / d) (div_ne_zero ha hd)
    let x : F := b / d
    refine Or.inl ⟨δ, scalarGL r * upperGL x, hB r x, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL, upperGL, diagGL, r, δ, x, a, b, d, hc0,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hd0]
  · let x : F := a / c
    let t : F := d / c
    let yy : F := b / c - (a / c) * (d / c)
    have hy : yy ≠ 0 := by
      intro hy
      dsimp [yy] at hy
      field_simp [hc] at hy
      have hz : a * d - b * c = 0 := by linear_combination -hy
      exact hdet hz
    have hc0 : g 1 0 ≠ 0 := hc
    let r : Fˣ := Units.mk0 c hc
    let δ : Fˣ := Units.mk0 yy hy
    refine Or.inr ⟨δ, t, scalarGL r * upperGL x, hB r x, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL, upperGL, diagGL, weylGL, r, δ, x, t, yy, a, b, c, d,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hc0] <;> ring

/-- The rational Bruhat cells give exact representatives of the Bstar left quotient. -/
theorem rational_bruhat_coset_equiv
    (P : CoverPackage D S H A) (G : GlobalDatum P) :
    ∃ e : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) ≃
        Quotient (QuotientGroup.rightRel (Bstar G)),
      (∀ δ, e (Sum.inl δ) =
        Quotient.mk (QuotientGroup.rightRel (Bstar G)) (diagGL (Quotient.out δ))) ∧
      ∀ (δ : Fˣ ⧸ G.Δ) (x : F), e (Sum.inr (δ, x)) =
        Quotient.mk (QuotientGroup.rightRel (Bstar G))
          (diagGL (Quotient.out δ) * weylGL * upperGL x) := by
  classical
  let R : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) → GL (Fin 2) F :=
    Sum.elim (fun δ => diagGL (Quotient.out δ))
      (fun p => diagGL (Quotient.out p.1) * weylGL * upperGL p.2)
  let q : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) →
      Quotient (QuotientGroup.rightRel (Bstar G)) :=
    fun u => Quotient.mk (QuotientGroup.rightRel (Bstar G)) (R u)
  have hclass (a d : Fˣ ⧸ G.Δ) (b : GL (Fin 2) F)
      (hb : b ∈ Bstar G)
      (h00 : b 0 0 * ((Quotient.out a : Fˣ) : F) = ((Quotient.out d : Fˣ) : F))
      (h11 : b 1 1 = 1) : a = d := by
    rcases hb with ⟨_, t, ht, hdiag⟩
    have hd : ((Quotient.out d : Fˣ) : F) = (t : F) * ((Quotient.out a : Fˣ) : F) := by
      rw [hdiag, h11, mul_one] at h00
      exact h00.symm
    have hu : Quotient.out d * (Quotient.out a)⁻¹ = t := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [hd, mul_assoc, mul_inv_cancel₀ (Quotient.out a).ne_zero, mul_one]
    have heq : (QuotientGroup.mk (Quotient.out d) : Fˣ ⧸ G.Δ) =
        QuotientGroup.mk (Quotient.out a) :=
      QuotientGroup.eq_iff_div_mem.mpr (by simpa only [div_eq_mul_inv, hu] using ht)
    simpa only [QuotientGroup.out_eq'] using heq.symm
  have hinj : Function.Injective q := by
    intro u v huv
    let b : GL (Fin 2) F := R v * (R u)⁻¹
    have hb : b ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact huv)
    have hb10 : b 1 0 = 0 := hb.1
    have hf : b * R u = R v := by dsimp only [b]; group
    cases u with
    | inl a =>
      cases v with
      | inl d =>
        have h00 := congrArg (fun m : GL (Fin 2) F => m 0 0) hf
        have h11 := congrArg (fun m : GL (Fin 2) F => m 1 1) hf
        simp [R, diagGL, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
        exact congrArg Sum.inl (hclass a d b hb h00 h11)
      | inr p =>
        have h10 := congrArg (fun m : GL (Fin 2) F => m 1 0) hf
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two, hb10] at h10
    | inr p =>
      cases v with
      | inl d =>
        have h10 := congrArg (fun m : GL (Fin 2) F => m 1 0) hf
        have h11 := congrArg (fun m : GL (Fin 2) F => m 1 1) hf
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two] at h10
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two, hb10, h10] at h11
      | inr r =>
        have h00 := congrArg (fun m : GL (Fin 2) F => m 0 0) hf
        have h01 := congrArg (fun m : GL (Fin 2) F => m 0 1) hf
        have h10 := congrArg (fun m : GL (Fin 2) F => m 1 0) hf
        have h11 := congrArg (fun m : GL (Fin 2) F => m 1 1) hf
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two] at h00 h10
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two, h00] at h01
        simp [R, diagGL, weylGL, upperGL, Matrix.mul_apply,
          Fin.sum_univ_two, hb10, h10] at h11
        exact congrArg Sum.inr (Prod.ext (hclass p.1 r.1 b hb h01 h10) h11)
  have hdiag_mul (a d : Fˣ) : diagGL (a * d) = diagGL a * diagGL d := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hnormal (a : Fˣ) :
      ∃ b : GL (Fin 2) F, b ∈ Bstar G ∧
        diagGL a = b * diagGL (Quotient.out (QuotientGroup.mk a : Fˣ ⧸ G.Δ)) := by
    let d : Fˣ := Quotient.out (QuotientGroup.mk a : Fˣ ⧸ G.Δ)
    let t : Fˣ := a * d⁻¹
    have ht : t ∈ G.Δ := by
      have heq : (QuotientGroup.mk a : Fˣ ⧸ G.Δ) = QuotientGroup.mk d :=
        (QuotientGroup.out_eq' _).symm
      simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp heq)
    refine ⟨diagGL t, ?_, ?_⟩
    · change (diagGL t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        ∃ z ∈ G.Δ, (diagGL t : Matrix (Fin 2) (Fin 2) F) 0 0 =
          (z : F) * (diagGL t : Matrix (Fin 2) (Fin 2) F) 1 1
      exact ⟨by simp [diagGL], t, ht, by simp [diagGL]⟩
    · change diagGL a = diagGL t * diagGL d
      rw [← hdiag_mul]
      congr 1
      dsimp only [t]
      group
  have hsurj : Function.Surjective q := by
    intro β
    obtain hsmall | hbig := rational_bruhat_factorization P G (Quotient.out β)
    · obtain ⟨a, b, hb, hf⟩ := hsmall
      obtain ⟨c, hc, hn⟩ := hnormal a
      let δ : Fˣ ⧸ G.Δ := QuotientGroup.mk a
      refine ⟨Sum.inl δ, ?_⟩
      change Quotient.mk (QuotientGroup.rightRel (Bstar G))
        (diagGL (Quotient.out δ)) = β
      calc
        _ = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (Quotient.out β) := by
          apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          rw [hf, hn]
          change b * (c * diagGL (Quotient.out δ)) * (diagGL (Quotient.out δ))⁻¹ ∈ Bstar G
          simpa only [mul_assoc, mul_inv_cancel, mul_one] using (Bstar G).mul_mem hb hc
        _ = β := Quotient.out_eq β
    · obtain ⟨a, x, b, hb, hf⟩ := hbig
      obtain ⟨c, hc, hn⟩ := hnormal a
      let δ : Fˣ ⧸ G.Δ := QuotientGroup.mk a
      refine ⟨Sum.inr (δ, x), ?_⟩
      change Quotient.mk (QuotientGroup.rightRel (Bstar G))
        (diagGL (Quotient.out δ) * weylGL * upperGL x) = β
      calc
        _ = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (Quotient.out β) := by
          apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          rw [hf, hn]
          have heq : b * (c * diagGL (Quotient.out δ)) * weylGL * upperGL x *
              (diagGL (Quotient.out δ) * weylGL * upperGL x)⁻¹ = b * c := by group
          rw [heq]
          exact (Bstar G).mul_mem hb hc
        _ = β := Quotient.out_eq β
  refine ⟨Equiv.ofBijective q ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro δ
    rfl
  · intro δ x
    rfl


end Eis

end ArtinPrimitiveRoots.A1.Theta
