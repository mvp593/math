import ArtinPrimitiveRoots.Theta.EisPart001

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

/-- `B_*(F) = {b upper triangular : b₁₁/b₂₂ ∈ Δ}`. -/
def Bstar {P : CoverPackage D S H A} (G : GlobalDatum P) : Subgroup (GL (Fin 2) F) where
  carrier := {b | (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    ∃ δ ∈ G.Δ, (b : Matrix (Fin 2) (Fin 2) F) 0 0 = (δ : F) * (b : Matrix (Fin 2) (Fin 2) F) 1 1}
  one_mem' := by
    refine ⟨by simp, 1, one_mem _, ?_⟩
    simp
  mul_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha10, δ, hδ, ha00⟩
    rcases hb with ⟨hb10, δ', hδ', hb00⟩
    refine ⟨?_, δ * δ', G.Δ.mul_mem hδ hδ', ?_⟩
    · change ((a * b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ha10, hb10]
      ring
    · change ((a * b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        ((δ * δ' : Fˣ) : F) * ((a * b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ha10, hb10, ha00, hb00]
      ring
  inv_mem' := by
    intro b hb
    rcases hb with ⟨hb10, δ, hδ, hb00⟩
    let c : GL (Fin 2) F := b⁻¹
    have hbc : (b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F) = 1 := by
      have h := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F))
        (mul_inv_cancel b)
      simpa [c] using h
    have hbc10 : ((b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) hbc
      simpa using h
    have hbc00 : ((b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F)) 0 0 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hbc
      simpa using h
    have hbc11 : ((b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F)) 1 1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) hbc
      simpa using h
    have hb11ne : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
      intro hzero
      have hprod : (b : Matrix (Fin 2) (Fin 2) F) 1 1 * (c : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hb10] using hbc11
      rw [hzero, zero_mul] at hprod
      norm_num at hprod
    have hc10 : (c : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have hprod : (b : Matrix (Fin 2) (Fin 2) F) 1 1 * (c : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hb10] using hbc10
      exact (mul_eq_zero.mp hprod).resolve_left hb11ne
    have hb00c00 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 *
        (c : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hc10] using hbc00
    have hb11c11 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 *
        (c : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hb10] using hbc11
    have hc00inv : (c : Matrix (Fin 2) (Fin 2) F) 0 0 =
        ((b : Matrix (Fin 2) (Fin 2) F) 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hb00c00)
    have hc11inv : (c : Matrix (Fin 2) (Fin 2) F) 1 1 =
        ((b : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hb11c11)
    refine ⟨hc10, δ⁻¹, G.Δ.inv_mem hδ, ?_⟩
    change (c : Matrix (Fin 2) (Fin 2) F) 0 0 =
      ((δ⁻¹ : Fˣ) : F) * (c : Matrix (Fin 2) (Fin 2) F) 1 1
    rw [hc00inv, hc11inv, hb00]
    simp [mul_inv_rev, mul_comm]

theorem eisAux_bstar_factorization {P : CoverPackage D S H A} (G : GlobalDatum P)
    (b : GL (Fin 2) F) (hb : b ∈ Bstar G) :
    ∃ c : Fˣ, ∃ δ ∈ G.Δ, ∃ x : F,
      b = scalarGL c * (upperGL x * diagGL δ) := by
  rcases hb with ⟨hb10, δ, hδ, hb00⟩
  have hb11ne : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
    let c : GL (Fin 2) F := b⁻¹
    have hbc : (b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F) = 1 := by
      have h := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F))
        (mul_inv_cancel b)
      simpa [c] using h
    have hbc11 : ((b : Matrix (Fin 2) (Fin 2) F) * (c : Matrix (Fin 2) (Fin 2) F)) 1 1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) hbc
      simpa using h
    have hprod : (b : Matrix (Fin 2) (Fin 2) F) 1 1 *
        (c : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hb10] using hbc11
    intro hz
    rw [hz, zero_mul] at hprod
    norm_num at hprod
  let c : Fˣ := Units.mk0 ((b : Matrix (Fin 2) (Fin 2) F) 1 1) hb11ne
  let x : F := (b : Matrix (Fin 2) (Fin 2) F) 0 1 /
    (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hmat : b = scalarGL c * (upperGL x * diagGL δ) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp only [Units.val_mul]
    fin_cases i <;> fin_cases j <;>
      simp [c, x, scalarGL, upperGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two,
        hb10, hb00] <;> field_simp [hb11ne] <;> ring
  exact ⟨c, δ, hδ, x, hmat⟩

theorem eisAux_scalarOf_lift_components {P : CoverPackage D S H A} {G : GlobalDatum P}
    {s : ℂ} (Fs : GlobalSection P G s) (x y : P.RP)
    (hF : ∀ v, G.lam v (Fs.f v (P.compF v x)) = G.lam v (Fs.f v (P.compF v y)))
    (hC : ∀ w, Fs.fC w (P.compC w x) = Fs.fC w (P.compC w y)) :
    scalarOf P G Fs.f Fs.fC (P.q x) = scalarOf P G Fs.f Fs.fC (P.q y) := by
  rw [(scalarOf_q P G Fs x).2, (scalarOf_q P G Fs y).2]
  congr 1
  · apply finprod_congr
    intro v
    exact hF v
  · apply Finset.prod_congr rfl
    intro w hw
    exact hC w

theorem eisAux_scalar_upperM_zero {K : Type} [Field K] : upperM K (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperM]

theorem eisAux_scalar_diagM_one {K : Type} [Field K] : diagM K (1 : Kˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagM]

theorem eisAux_scalarOf_nS_invariance (P : CoverPackage D S H A)
    (G : GlobalDatum P) {s : ℂ} (Fs : GlobalSection P G s)
    (x : S.FS) (g : P.tc.G) :
    scalarOf P G Fs.f Fs.fC (P.tc.nS (Multiplicative.ofAdd x) * g) =
      scalarOf P G Fs.f Fs.fC g := by
  classical
  obtain ⟨r, hqr, hFr, hCr⟩ := P.nS_components x
  obtain ⟨y, hqy⟩ := P.q_surj g
  have hqmul : P.q (r * y) = P.tc.nS (Multiplicative.ofAdd x) * g := by
    rw [(P.q).map_mul, hqr, hqy]
  rw [← hqmul, ← hqy]
  apply eisAux_scalarOf_lift_components Fs (r * y) y
  · intro v
    rw [(P.compF v).map_mul, hFr v]
    by_cases hv : v ∈ S.Sf
    · simp only [dif_pos hv]
      have hloc : Fs.f v ((P.loc v).n (Multiplicative.ofAdd (x.1 ⟨v, hv⟩)) *
          P.compF v y) = Fs.f v (P.compF v y) := by
        have hs := (Fs.f_sec v).1 (x.1 ⟨v, hv⟩) 1 (P.compF v y)
        simpa [(P.loc v).a_one, (G.T v).σa_one, absFin_eq_norm] using hs
      rw [hloc]
    · simp [hv]
  · intro w
    rw [(P.compC w).map_mul, hCr w]
    have hs := (Fs.fC_sec w).1 (x.2 w) 1 (P.compC w y)
    simpa [eisAux_scalar_upperM_zero, eisAux_scalar_diagM_one] using hs

theorem eisAux_scalarOf_n_invariance (P : CoverPackage D S H A)
    (G : GlobalDatum P) {s : ℂ} (Fs : GlobalSection P G s)
    (v : FinPlace F) (hv : v ∉ S.Sf) (x : Multiplicative (v.adicCompletion F))
    (g : P.tc.G) :
    scalarOf P G Fs.f Fs.fC (P.tc.n v x * g) = scalarOf P G Fs.f Fs.fC g := by
  classical
  let r : P.RP := P.incl v ((P.loc v).n x)
  obtain ⟨y, hqy⟩ := P.q_surj g
  have hqr : P.q r = P.tc.n v x := by
    dsimp [r]
    rw [P.q_incl, P.emb_n v hv]
  have hqmul : P.q (r * y) = P.tc.n v x * g := by
    rw [(P.q).map_mul, hqr, hqy]
  rw [← hqmul, ← hqy]
  apply eisAux_scalarOf_lift_components Fs (r * y) y
  · intro u
    rw [(P.compF u).map_mul]
    by_cases huv : u = v
    · subst u
      rw [P.incl_compF]
      have hs := (Fs.f_sec v).1 (Multiplicative.toAdd x) 1 (P.compF v y)
      have hloc : Fs.f v ((P.loc v).n x * P.compF v y) = Fs.f v (P.compF v y) := by
        simpa [(P.loc v).a_one, (G.T v).σa_one, absFin_eq_norm] using hs
      rw [hloc]
    · rw [P.incl_compF_other v u (Ne.symm huv)]
      simp
  · intro w
    rw [(P.compC w).map_mul, P.incl_compC]
    have hs := (Fs.fC_sec w).1 0 1 (P.compC w y)
    simpa [eisAux_scalar_upperM_zero, eisAux_scalar_diagM_one] using hs


end Eis

end ArtinPrimitiveRoots.A1.Theta
