import ArtinPrimitiveRoots.Theta.LocalIntFin42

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

attribute [local instance] localResidueMaximal localResidueField

/-- **jq:negative** (10:458–468): `J_e = 0` for `e < 0`. -/
theorem jacquet_spherical_neg (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (s : ℂ) (f0 : L.L → T.V)
    (hf0 : IsSection L T s f0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g) (e : ℤ) (he : e < 0) :
    jacquet L A μ (rtr (L.a (unifLoc v ^ e)) f0) = 0 := by
  let y := unifLoc v ^ e
  obtain ⟨t, ht, hψt⟩ := psi_conductor_unramified A v hd
  have htval : Valued.v t ≤ WithZero.exp (1 : ℤ) := by
    simpa [ball] using ht
  have hπval : Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    have hπcoerce : (unifLoc v : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (unif v) := by
      simp [unifLoc, toLoc]
    rw [hπcoerce]
    change Valued.v ((unif v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hyinvval : Valued.v ((y⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp e := by
    dsimp [y]
    rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    rw [map_inv₀, map_zpow₀, hπval, ← WithZero.exp_zsmul]
    simp
  let b := t * ((y⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
  have hbval : Valued.v b ≤ 1 := by
    dsimp [b]
    rw [map_mul, hyinvval]
    calc
      Valued.v t * WithZero.exp e ≤ WithZero.exp (1 : ℤ) * WithZero.exp e :=
        by gcongr
      _ = WithZero.exp (1 + e) := by rw [← WithZero.exp_add]
      _ ≤ 1 := by
        rw [← WithZero.exp_zero]
        exact (WithZero.exp_le_exp).2 (by omega)
  have hbO : b ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hbval
  have hlift : L.n (Multiplicative.ofAdd t) * L.a y =
      L.a y * L.n (Multiplicative.ofAdd b) := by
    simpa [b] using L.lift_na t y
  have hfix : rtr (L.n (Multiplicative.ofAdd t)) (rtr (L.a y) f0) = rtr (L.a y) f0 := by
    funext g
    change f0 ((g * L.n (Multiplicative.ofAdd t)) * L.a y) = f0 (g * L.a y)
    rw [mul_assoc, hlift, ← mul_assoc]
    exact hK (g * L.a y) (L.n (Multiplicative.ofAdd b)) (τ.n_mem b hbO)
  have hcov := (jacquet_equiv L T A μ s (rtr (L.a y) f0)
    (IsSection.rtr hf0 (L.a y))).1 t
  have hJ : jacquet L A μ (rtr (L.a y) f0) =
      A.ψ v t • jacquet L A μ (rtr (L.a y) f0) := by
    exact (congrArg (fun f => jacquet L A μ f) hfix).symm.trans hcov
  have hscalar : A.ψ v t - 1 ≠ 0 := sub_ne_zero.mpr hψt
  have hzero : (A.ψ v t - 1) • jacquet L A μ (rtr (L.a y) f0) = 0 := by
    calc
      (A.ψ v t - 1) • jacquet L A μ (rtr (L.a y) f0) =
          A.ψ v t • jacquet L A μ (rtr (L.a y) f0) -
            jacquet L A μ (rtr (L.a y) f0) := by rw [sub_smul, one_smul]
      _ = 0 := by rw [← hJ, sub_self]
  have hJy : jacquet L A μ (rtr (L.a y) f0) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hscalar
  simpa [y] using hJy

/-- **jq:unit-rule** (eq:app-unit-rule, 10:469–482). -/
theorem jacquet_spherical_unit (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ) (f0 : L.L → T.V)
    (hf0 : IsSection L T s f0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g) (e : ℤ)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    jacquet L A μ (rtr (L.a (unifLoc v ^ e * u)) f0) =
      localChi D v u ^ (2 * e) • jacquet L A μ (rtr (L.a (unifLoc v ^ e)) f0) := by
  let y := unifLoc v ^ e
  let ζ := muThree D (H.hilb v y u)
  have hζ := muThree_hilb_unif_unit (D := D) (H := H) (v := v) hv e u hu
  have hamul : L.a y * L.a u = L.z ζ * L.a (y * u) := by
    simpa [ζ] using L.a_mul y u
  have hζinv : (L.z ζ)⁻¹ = L.z (ζ⁻¹) := by
    simpa using (map_inv L.z ζ)
  have ha : L.a (y * u) = L.z (ζ⁻¹) * L.a y * L.a u := by
    calc
      L.a (y * u) = (L.z ζ)⁻¹ * L.z ζ * L.a (y * u) := by group
      _ = (L.z ζ)⁻¹ * (L.z ζ * L.a (y * u)) := by group
      _ = (L.z ζ)⁻¹ * (L.a y * L.a u) := by rw [hamul.symm]
      _ = L.z (ζ⁻¹) * L.a y * L.a u := by rw [hζinv]; group
  have hKu : L.a u ∈ τ.Kmax := τ.a_mem u hu.1 hu.2
  have huFix : rtr (L.a u) f0 = f0 := by
    funext g
    exact hK g (L.a u) hKu
  have hnew : rtr (L.a (y * u)) f0 = rtr (L.z (ζ⁻¹)) (rtr (L.a y) f0) := by
    calc
      rtr (L.a (y * u)) f0 = rtr (L.z (ζ⁻¹) * L.a y * L.a u) f0 := by rw [ha]
      _ = rtr (L.z (ζ⁻¹)) (rtr (L.a y) (rtr (L.a u) f0)) := by
        funext g
        simp [rtr, mul_assoc]
      _ = rtr (L.z (ζ⁻¹)) (rtr (L.a y) f0) := by rw [huFix]
  have hequiv := (jacquet_equiv L T A μ s (rtr (L.a y) f0)
    (IsSection.rtr hf0 (L.a y))).2 (ζ⁻¹)
  have hscalar : (((ζ⁻¹ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) = localChi D v u ^ (2 * e) := by
    calc
      (((ζ⁻¹ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) =
          ((((ζ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ)⁻¹) := by simp
      _ = (localChi D v u ^ (-(2 * e)))⁻¹ := by rw [hζ]
      _ = localChi D v u ^ (2 * e) := by simp [zpow_neg]
  calc
    jacquet L A μ (rtr (L.a (y * u)) f0) =
        jacquet L A μ (rtr (L.z (ζ⁻¹)) (rtr (L.a y) f0)) := by rw [hnew]
    _ = (((ζ⁻¹ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) • jacquet L A μ (rtr (L.a y) f0) := by
      exact hequiv
    _ = localChi D v u ^ (2 * e) • jacquet L A μ (rtr (L.a y) f0) := by rw [hscalar]

/-- The shell vector `u = e₀ + q^{-1/6} g_{-2} e₂` (eq:app-J-values). -/
def shellVec (D : FieldData F) (A : AddCharData F) {T : TorusRep D H v} (B : TameTorusBasis T) : T.V :=
  B.e 0 + ((qv v : ℂ) ^ (-(1 / 6 : ℂ)) * gaussLoc D A v (-2)) • B.e 2

theorem localIntAux_chiPow_add_six (D : FieldData F) (v : FinPlace F) (x : F) (j k : ℤ) :
    chiPow D v x (j + 6 * k) = chiPow D v x j := by
  by_cases hx : residue v x = 0
  · simp [chiPow, hx]
  · have hroot : chi D v x ^ 6 = 1 := by
      have hχ : ((chiAlg v x : (𝓞 F)ˣ) : 𝓞 F) ^ 6 = 1 := by
        have hp := (chiAlg v x).property
        exact congrArg (fun u : (𝓞 F)ˣ => (u : 𝓞 F)) hp
      unfold chi
      rw [if_neg hx]
      calc
        (D.σ0 (algebraMap (𝓞 F) F ((chiAlg v x : (𝓞 F)ˣ) : 𝓞 F))) ^ 6 =
            D.σ0 (algebraMap (𝓞 F) F (((chiAlg v x : (𝓞 F)ˣ) : 𝓞 F) ^ 6)) := by
          rw [map_pow, map_pow]
        _ = 1 := by rw [hχ]; simp
    have hne : chi D v x ≠ 0 := by
      intro hz
      simp [hz] at hroot
    unfold chiPow
    rw [if_neg hx, if_neg hx, zpow_add₀ hne j (6 * k), zpow_mul]
    simp [hroot]

theorem localIntAux_gaussLoc_add_six (D : FieldData F) (A : AddCharData F) (v : FinPlace F)
    (j k : ℤ) : gaussLoc D A v (j + 6 * k) = gaussLoc D A v j := by
  unfold gaussLoc
  congr 1
  apply finsum_congr
  intro x
  rw [localIntAux_chiPow_add_six D v (algebraMap (𝓞 F) F x.out) j k]

theorem localIntAux_finiteGeo (q : ℂ) (hq : q ≠ 0) (k : ℕ) :
    1 + (1 - q⁻¹) * ∑ j ∈ Finset.Icc 1 k, q ^ j = q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), pow_succ]
      calc
        1 + (1 - q⁻¹) * (q ^ k * q + ∑ j ∈ Finset.Icc 1 k, q ^ j) =
            (1 + (1 - q⁻¹) * ∑ j ∈ Finset.Icc 1 k, q ^ j) +
              (1 - q⁻¹) * (q ^ k * q) := by ring
        _ = q ^ k + (1 - q⁻¹) * (q ^ k * q) := by rw [ih]
        _ = q ^ k * q := by field_simp [hq] <;> ring


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
