import ArtinPrimitiveRoots.Theta.LocalIntFin18

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 5000000

/-- **int:rtr**: `M` commutes with right translation. -/
theorem intertwine_rtr (L : FinLocalCover D H v) (μ : LocHaar v) (f : L.L → V) (g : L.L) :
    intertwine L μ (rtr g f) = rtr g (intertwine L μ f) := by
  funext h
  simp [intertwine, rtr, mul_assoc]

/-- The local constant `c_v(s) = (1 - q^{-1-6s})/(1 - q^{-6s})`. -/
def cv (v : FinPlace F) (s : ℂ) : ℂ :=
  (1 - (qv v : ℂ) ^ (-1 - 6 * s)) / (1 - (qv v : ℂ) ^ (-6 * s))

theorem localIntAux_spherical_wn_formula (L : FinLocalCover D H v) (τ : TameSplitting L)
    (T : TorusRep D H v) (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (x : v.adicCompletion F) (hx : x ≠ 0)
    (hxInv : Valued.v x⁻¹ < 1) :
    f (L.w * L.n (Multiplicative.ofAdd x)) =
      ((absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) : ℂ) ^
          ((1 : ℂ) / 2 + s)) •
        T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) (f 1) := by
  let X : (v.adicCompletion F)ˣ := Units.mk0 x hx
  let y : (v.adicCompletion F)ˣ := -(X⁻¹ * X⁻¹)
  have hBruhat : L.w * L.n (Multiplicative.ofAdd x) =
      L.n (Multiplicative.ofAdd x⁻¹) * L.a y *
        L.nbar (Multiplicative.ofAdd x⁻¹) := by
    simpa [X, y] using L.lift_wn X
  have hbarK : L.nbar (Multiplicative.ofAdd x⁻¹) ∈ τ.Kmax := τ.nbar_mem x⁻¹ hxInv
  have hright : f (L.nbar (Multiplicative.ofAdd x⁻¹)) = f 1 := by
    simpa using hK 1 (L.nbar (Multiplicative.ofAdd x⁻¹)) hbarK
  calc
    f (L.w * L.n (Multiplicative.ofAdd x)) =
        f (L.n (Multiplicative.ofAdd x⁻¹) * L.a y *
          L.nbar (Multiplicative.ofAdd x⁻¹)) := by rw [hBruhat]
    _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa y (f (L.nbar (Multiplicative.ofAdd x⁻¹))) := hf.1 _ _ _
    _ = _ := by rw [hright]; rfl

theorem localIntAux_locUnit_of_valuation_one (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v (u : v.adicCompletion F) = 1) : IsLocUnit v u := by
  have hvalInv : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    rw [show Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (Valued.v (u : v.adicCompletion F))⁻¹ by simp, hu]
    simp
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v (u : v.adicCompletion F) ≤ 1
    rw [hu]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1
    rw [hvalInv]

theorem localIntAux_absFin_one_of_valuation_one (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v (u : v.adicCompletion F) = 1) :
    absFin v (u : v.adicCompletion F) = 1 := by
  rw [absFin_eq_norm]
  exact Valued.toNormedField.norm_eq_one_iff.mpr hu

theorem localIntAux_spherical_shell_pointwise_aux (L : FinLocalCover D H v)
    (τ : TameSplitting L) (T : TorusRep D H v) (B : TameTorusBasis T)
    (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f)
    (h1 : f 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (l : ℕ) (x : v.adicCompletion F) (hx : x ≠ 0)
    (hxInv : Valued.v x⁻¹ < 1) (u : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u)
    (hsplit : -((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹) =
      unifLoc v ^ (2 * (l : ℤ)) * u) :
    f (L.w * L.n (Multiplicative.ofAdd x)) =
      (((absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) : ℂ) ^
          ((1 : ℂ) / 2 + s)) *
        (localChi D v u) ^ (4 * (l : ℤ))) • B.e ((2 : ZMod 3) * (l : ZMod 3)) := by
  have hact := B.act (2 * (l : ℤ)) u hu (0 : ZMod 3)
  have hact' : T.σa (unifLoc v ^ (2 * (l : ℤ)) * u) (B.e 0) =
      (localChi D v u) ^ (4 * (l : ℤ)) • B.e ((2 : ZMod 3) * (l : ZMod 3)) := by
    have hexp : 2 * (2 * (l : ℤ)) = 4 * (l : ℤ) := by ring
    simp [ZMod.val_zero] at hact
    rw [hexp] at hact
    simpa using hact
  rw [localIntAux_spherical_wn_formula L τ T s f hf hK x hx hxInv, h1, hsplit, hact']
  simp only [smul_smul]

theorem localIntAux_spherical_shell_torus_decomp (l : ℕ) (hl : 0 < l)
    (x : v.adicCompletion F) (hx : x ≠ 0)
    (hxS : x ∈ localIntAux_jacquetShell v (-(l : ℤ))) :
    ∃ u : (v.adicCompletion F)ˣ, IsLocUnit v u ∧
      Valued.v (u : v.adicCompletion F) = 1 ∧
      -((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹) =
        unifLoc v ^ (2 * (l : ℤ)) * u := by
  let X : (v.adicCompletion F)ˣ := Units.mk0 x hx
  let y : (v.adicCompletion F)ˣ := -(X⁻¹ * X⁻¹)
  let π : (v.adicCompletion F)ˣ := unifLoc v
  let u : (v.adicCompletion F)ˣ := π ^ (-(2 * (l : ℤ))) * y
  have hxval : Valued.v x = WithZero.exp (l : ℤ) := by
    simpa using localIntAux_jacquetShell_valuation v (-(l : ℤ)) hxS
  have hyval : Valued.v (y : v.adicCompletion F) = WithZero.exp (-(2 * (l : ℤ))) := by
    have hExp : -(l : ℤ) + -(l : ℤ) = -(2 * (l : ℤ)) := by ring
    simp [y, X, hxval, ← WithZero.exp_add, hExp]
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    simpa [π] using localIntAux_jacquet_unifLoc_valuation v
  have huval : Valued.v (u : v.adicCompletion F) = 1 := by
    have hmul : Valued.v (u : v.adicCompletion F) =
        Valued.v (π : v.adicCompletion F) ^ (-(2 * (l : ℤ))) *
          Valued.v (y : v.adicCompletion F) := by simp [u]
    rw [hmul, hπval, hyval]
    calc
      WithZero.exp (-1 : ℤ) ^ (-(2 * (l : ℤ))) *
          WithZero.exp (-(2 * (l : ℤ))) =
        WithZero.exp (2 * (l : ℤ)) * WithZero.exp (-(2 * (l : ℤ))) := by
          rw [← WithZero.exp_zsmul]
          rw [show (-(2 * (l : ℤ))) • (-1 : ℤ) = 2 * (l : ℤ) by ring]
      _ = WithZero.exp (2 * (l : ℤ) + -(2 * (l : ℤ))) := by
        rw [← WithZero.exp_add]
      _ = 1 := by simp
  have hsplit : y = π ^ (2 * (l : ℤ)) * u := by
    dsimp [u]
    calc
      y = (π ^ (2 * (l : ℤ)) * π ^ (-(2 * (l : ℤ)))) * y := by simp
      _ = π ^ (2 * (l : ℤ)) * (π ^ (-(2 * (l : ℤ))) * y) := by group
  refine ⟨u, localIntAux_locUnit_of_valuation_one u huval, huval, ?_⟩
  simpa [X, y, π] using hsplit

theorem localIntAux_spherical_shell_pointwise (L : FinLocalCover D H v)
    (τ : TameSplitting L) (T : TorusRep D H v) (B : TameTorusBasis T)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ) (f : L.L → T.V)
    (hf : IsSection L T s f) (h1 : f 1 = B.e 0)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (l : ℕ) (hl : 0 < l) (x : v.adicCompletion F) (hx : x ≠ 0)
    (hxS : x ∈ localIntAux_jacquetShell v (-(l : ℤ))) :
    (3 ∣ l → f (L.w * L.n (Multiplicative.ofAdd x)) =
      ((absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) : ℂ) ^
        ((1 : ℂ) / 2 + s)) • B.e 0) ∧
    (¬ 3 ∣ l → ∃ c : ℂ,
      f (L.w * L.n (Multiplicative.ofAdd x)) =
        c • B.e ((2 : ZMod 3) * (l : ZMod 3))) := by
  obtain ⟨u, hu, huval, hsplit⟩ := localIntAux_spherical_shell_torus_decomp l hl x hx hxS
  have hxInv : Valued.v x⁻¹ < 1 := by
    rw [show Valued.v x⁻¹ = (Valued.v x)⁻¹ by simp,
      localIntAux_jacquetShell_valuation v (-(l : ℤ)) hxS]
    rw [← WithZero.exp_zero, ← WithZero.exp_neg, WithZero.exp_lt_exp]
    have hlZ : 0 < (l : ℤ) := by exact_mod_cast hl
    omega
  have hpoint := localIntAux_spherical_shell_pointwise_aux L τ T B s f hf h1 hK
    l x hx hxInv u hu hsplit
  constructor
  · intro hdiv
    have hlmod : (l : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff l 3).2 hdiv
    obtain ⟨j, hj⟩ := hdiv
    rcases localChi_basic (D := D) (v := v) hv with ⟨_, _, _, hχ6, _⟩
    have hχpow : (localChi D v u) ^ (4 * (l : ℤ)) = 1 := by
      have hexp : 4 * (l : ℤ) = 6 * (2 * (j : ℤ)) := by omega
      rw [hexp, zpow_mul]
      simp [hχ6 u hu]
    have hidx : (2 : ZMod 3) * (l : ZMod 3) = 0 := by rw [hlmod]; simp
    rw [hpoint, hχpow, hidx]
    simp
  · intro hndiv
    refine ⟨((absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) : ℂ) ^
      ((1 : ℂ) / 2 + s)) * (localChi D v u) ^ (4 * (l : ℤ)), ?_⟩
    exact hpoint


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
