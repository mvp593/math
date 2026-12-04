import ArtinPrimitiveRoots.Theta.LocalIntFin15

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

/-- The rotated Whittaker coordinate `y ↦ c(𝒥(π(a(y)w) f_φ))`, extended by `0` at `y = 0`. -/
def rotatedCoord (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (φ : v.adicCompletion F → T.V) (c : T.V →ₗ[ℂ] ℂ)
    (y : v.adicCompletion F) : ℂ :=
  if h : y ≠ 0 then c (jacquet L A μ (rtr (L.a (Units.mk0 y h) * L.w) (bigCell L T s φ))) else 0

theorem localIntAux_section_nbar_relative_invariance_depth (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f)
    (m : ℕ) (hm : L.m0 ≤ m) (hK : ∀ g, ∀ k ∈ L.Kc m, f (g * k) = f g) :
    ∃ M : ℕ, 0 < M ∧ m ≤ M ∧ ∀ c b : v.adicCompletion F, c ≠ 0 →
      b * c⁻¹ ∈ ball v (M : ℤ) →
        f (L.nbar (Multiplicative.ofAdd (c + b))) =
            f (L.nbar (Multiplicative.ofAdd c)) ∧
          absFin v (c + b) = absFin v c := by
  classical
  let K := v.adicCompletion F
  obtain ⟨m6, hsix⟩ := localIntAux_exists_near_one_sixth_power v
  let M := max 1 (max m m6)
  have hMpos : 0 < M := lt_of_lt_of_le (by omega) (le_max_left 1 (max m m6))
  have hMm : m ≤ M := le_trans (le_max_left m m6) (le_max_right 1 (max m m6))
  have hM6 : m6 ≤ M := le_trans (le_max_right m m6) (le_max_right 1 (max m m6))
  refine ⟨M, hMpos, hMm, ?_⟩
  intro c b hc hrel
  have hdelta : Valued.v (b * c⁻¹) < 1 := by
    have hball : Valued.v (b * c⁻¹) ≤ WithZero.exp (-(M : ℤ)) := by
      simpa [ball] using hrel
    have hlt : WithZero.exp (-(M : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact neg_lt_zero.mpr (show (0 : ℤ) < (M : ℤ) by exact_mod_cast hMpos)
    exact lt_of_le_of_lt hball hlt
  let uVal : K := 1 + b * c⁻¹
  have huval : Valued.v uVal = 1 := by
    have h := Valuation.map_add_eq_of_lt_right
      (v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ))))
      (x := b * c⁻¹) (y := (1 : K)) (by simpa using hdelta)
    simpa [uVal, add_comm] using h
  have huValNe : uVal ≠ 0 := by
    intro h0
    have h := congrArg Valued.v h0
    rw [huval] at h
    simp at h
  let u : Kˣ := Units.mk0 uVal huValNe
  have huval' : Valued.v (u : K) = 1 := by simpa [u] using huval
  have huabs : absFin v u = 1 := by
    rw [absFin_eq_norm, FinitePlace.norm_def, huval']
    simp
  have huNear : ((u : K) - 1) ∈ ball v (m6 : ℤ) := by
    have hidentity : (u : K) - 1 = b * c⁻¹ := by
      dsimp [u, uVal]
      ring
    rw [hidentity]
    exact localIntAux_ballNat_mono hM6 hrel
  have huMinusOne : (u : K) - 1 = b * c⁻¹ := by
    dsimp [u, uVal]
    ring
  obtain ⟨a, ha⟩ := hsix u huNear
  have huInvSix : ∃ a' : Kˣ, u⁻¹ = a' ^ 6 := by
    refine ⟨a⁻¹, ?_⟩
    rw [ha]
    group
  have hhilb : H.hilb v u u⁻¹ = 1 :=
    H.sixth_power v u u⁻¹ ⟨a, ha⟩
  have hhilbInv : H.hilb v u⁻¹ u = 1 :=
    H.sixth_power v u⁻¹ u huInvSix
  have hmuOne : muThree D (1 : rootsOfUnity 6 F) = 1 := by
    apply rootsOfUnity.coe_injective
    simp [muThree]
  have haMul : L.a u * L.a u⁻¹ = 1 := by
    calc
      L.a u * L.a u⁻¹ = L.z (muThree D (H.hilb v u u⁻¹)) * L.a (u * u⁻¹) :=
        L.a_mul u u⁻¹
      _ = 1 := by rw [hhilb, mul_inv_cancel, L.a_one, hmuOne]; simp
  have haMulInv : L.a u⁻¹ * L.a u = 1 := by
    calc
      L.a u⁻¹ * L.a u = L.z (muThree D (H.hilb v u⁻¹ u)) * L.a (u⁻¹ * u) :=
        L.a_mul u⁻¹ u
      _ = 1 := by rw [hhilbInv, inv_mul_cancel, L.a_one, hmuOne]; simp
  have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
  have hwa (z : Kˣ) : L.a z⁻¹ * L.w = L.w * L.a z := by
    calc
      L.a z⁻¹ * L.w = (L.w * L.a z * L.w⁻¹) * L.w := by rw [← L.lift_wa]
      _ = L.w * L.a z := by simp [mul_assoc, hwInv, L.w_sq]
  have hAw : L.a u * L.w * L.a u = L.w := by
    have hleft : L.a u * L.w = L.w * L.a u⁻¹ := by simpa using hwa u⁻¹
    calc
      L.a u * L.w * L.a u = L.w * L.a u⁻¹ * L.a u := by rw [hleft]
      _ = L.w := by
        calc
          L.w * L.a u⁻¹ * L.a u = L.w * (L.a u⁻¹ * L.a u) := by group
          _ = L.w := by rw [haMulInv]; simp
  have hna : L.a u * L.n (Multiplicative.ofAdd c) =
      L.n (Multiplicative.ofAdd (c * (u : K))) * L.a u := by
    have h := L.lift_na (c * (u : K)) u
    have harg : c * (u : K) * (u : K)⁻¹ = c := by field_simp
    simpa [harg, mul_assoc] using h.symm
  have hconj : L.a u⁻¹ * L.nbar (Multiplicative.ofAdd c) * L.a u =
      L.nbar (Multiplicative.ofAdd (c * (u : K))) := by
    calc
      L.a u⁻¹ * L.nbar (Multiplicative.ofAdd c) * L.a u =
          (L.a u⁻¹ * L.w) * L.n (Multiplicative.ofAdd c) *
            (L.w * L.a u) := by rw [← L.w_n_w]; group
      _ = (L.w * L.a u) * L.n (Multiplicative.ofAdd c) *
            (L.w * L.a u) := by rw [hwa u]
      _ = L.w * (L.a u * L.n (Multiplicative.ofAdd c)) * L.w * L.a u := by group
      _ = L.w * (L.n (Multiplicative.ofAdd (c * (u : K))) * L.a u) *
            L.w * L.a u := by rw [hna]
      _ = L.w * L.n (Multiplicative.ofAdd (c * (u : K))) *
            (L.a u * L.w * L.a u) := by group
      _ = L.nbar (Multiplicative.ofAdd (c * (u : K))) := by rw [hAw, L.w_n_w]
  have hplus : c + b = c * (u : K) := by
    dsimp [u, uVal]
    field_simp [hc] <;> ring
  have huK : L.a u ∈ L.Kc m :=
    L.a_Kc m hm u (localIntAux_ballNat_mono hMm (by rw [huMinusOne]; exact hrel))
  have hleft : f (L.a u⁻¹ * L.nbar (Multiplicative.ofAdd c) * L.a u) =
      f (L.nbar (Multiplicative.ofAdd c) * L.a u) := by
    have h := hf.1 0 u⁻¹ (L.nbar (Multiplicative.ofAdd c) * L.a u)
    have huInvAbs : absFin v u⁻¹ = 1 := by
      have hprod : absFin v u * absFin v u⁻¹ = 1 := by
        calc
          absFin v u * absFin v u⁻¹ = absFin v (u * u⁻¹) := (absFin_mul v u u⁻¹).symm
          _ = absFin v (1 : K) := by congr 1; simp
          _ = 1 := by unfold absFin; rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v)]; simp
      simpa [huabs] using eq_inv_of_mul_eq_one_left hprod
    have hσ : T.σa u⁻¹ = LinearMap.id := by
      have hcube : u⁻¹ = ((a⁻¹) ^ 2) ^ 3 := by rw [ha]; group
      rw [hcube]
      exact T.σa_cube ((a⁻¹) ^ 2)
    simpa [huInvAbs, hσ, mul_assoc] using h
  have hright : f (L.nbar (Multiplicative.ofAdd c) * L.a u) =
      f (L.nbar (Multiplicative.ofAdd c)) := hK _ _ huK
  constructor
  · calc
      f (L.nbar (Multiplicative.ofAdd (c + b))) =
          f (L.nbar (Multiplicative.ofAdd (c * (u : K)))) := by rw [hplus]
      _ = f (L.a u⁻¹ * L.nbar (Multiplicative.ofAdd c) * L.a u) := by rw [hconj]
      _ = f (L.nbar (Multiplicative.ofAdd c) * L.a u) := hleft
      _ = f (L.nbar (Multiplicative.ofAdd c)) := hright
  · have huNorm : ‖(u : K)‖ = 1 := by simpa [absFin_eq_norm] using huabs
    calc
      absFin v (c + b) = absFin v (c * (u : K)) := by rw [hplus]
      _ = ‖c * (u : K)‖ := absFin_eq_norm v _
      _ = ‖c‖ := by rw [norm_mul, huNorm, mul_one]
      _ = absFin v c := (absFin_eq_norm v c).symm

theorem localIntAux_ball_mono_int {m n : ℤ} (hmn : m ≤ n) :
    ball v n ⊆ ball v m := by
  intro x hx
  change Valued.v x ≤ WithZero.exp (-n) at hx
  change Valued.v x ≤ WithZero.exp (-m)
  exact hx.trans (WithZero.exp_le_exp.mpr (by omega))

theorem localIntAux_integral_fourier_shell_zero (μ : LocHaar v) (A : AddCharData F)
    (y b : v.adicCompletion F) (S : Set (v.adicCompletion F))
    (hS : MeasurableSet S) (hpre : (MeasurableEquiv.addLeft b) ⁻¹' S = S)
    (F0 : v.adicCompletion F → V)
    (hshift : ∀ x, x ∈ S → F0 (b + x) = F0 x)
    (hnontriv : A.ψ v (-(y * b)) ≠ 1) :
    ∫ x in S, A.ψ v (-(y * x)) • F0 x ∂μ.μ = 0 := by
  let ker : v.adicCompletion F → V := fun x => A.ψ v (-(y * x)) • F0 x
  let I : V := ∫ x in S, ker x ∂μ.μ
  have hphase (x : v.adicCompletion F) :
      A.ψ v (-(y * (b + x))) = A.ψ v (-(y * b)) * A.ψ v (-(y * x)) := by
    have harg : -(y * (b + x)) = -(y * b) + -(y * x) := by ring
    rw [harg, AddChar.map_add_eq_mul]
  have hpoint (x : v.adicCompletion F) (hx : x ∈ S) :
      ker (b + x) = A.ψ v (-(y * b)) • ker x := by
    dsimp [ker]
    rw [hphase, hshift x hx]
    simp [smul_smul]
  have hfix : I = A.ψ v (-(y * b)) • I := by
    dsimp [I]
    calc
      (∫ x in S, ker x ∂μ.μ) = ∫ x in S, ker (b + x) ∂μ.μ :=
        (localIntAux_jacquet_integral_comp_addLeft_set μ b S hS hpre ker).symm
      _ = ∫ x in S, A.ψ v (-(y * b)) • ker x ∂μ.μ := by
        apply setIntegral_congr_fun hS
        intro x hx
        exact hpoint x hx
      _ = A.ψ v (-(y * b)) • I := by rw [integral_smul]
  have hmul : (1 - A.ψ v (-(y * b))) • I = 0 := by
    calc
      (1 - A.ψ v (-(y * b))) • I = I - A.ψ v (-(y * b)) • I := by
        rw [sub_smul, one_smul]
      _ = 0 := by rw [← hfix]; simp
  have hcoef : 1 - A.ψ v (-(y * b)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hnontriv)
  exact (smul_eq_zero.mp hmul).resolve_left hcoef


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
