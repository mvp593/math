import ArtinPrimitiveRoots.Theta.LocalIntFin39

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

noncomputable def localIntAux_sphericalScaledIntegrand (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (e : ℕ) (f0 : L.L → T.V) :
    v.adicCompletion F → T.V := fun x =>
  A.ψ v (-(((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x)) •
    f0 (L.w * L.n (Multiplicative.ofAdd
      (((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x)) *
        L.a (unifLoc v ^ (e : ℤ)))

theorem localIntAux_sphericalScaledIntegrand_locallyConstant (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (s : ℂ) (e : ℕ) (f0 : L.L → T.V)
    (hf0 : IsSection L T s f0) :
    IsLocallyConstant (localIntAux_sphericalScaledIntegrand L T A e f0) := by
  apply (IsLocallyConstant.iff_eventually_eq (localIntAux_sphericalScaledIntegrand L T A e f0)).2
  intro x
  obtain ⟨m, hm0, hKc⟩ := hf0.2.2
  let n : ℕ := max m (max L.m0 1)
  have hmle : m ≤ n := Nat.le_max_left _ _
  have hm0n : L.m0 ≤ n := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h1n : 1 ≤ n := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let U : Set (v.adicCompletion F) :=
    {y | y - x ∈ ball v (n : ℤ)}
  have hballopen : IsOpen (ball v (n : ℤ)) := by
    change IsOpen {z : v.adicCompletion F | Valued.v z ≤ WithZero.exp (-(n : ℤ))}
    exact v.isOpen_setOf_valued_le (K := F) (by simp)
  have hUopen : IsOpen U := by
    change IsOpen ((fun y : v.adicCompletion F => y - x) ⁻¹' ball v (n : ℤ))
    exact hballopen.preimage (continuous_id.sub continuous_const)
  have hxU : x ∈ U := by
    change x - x ∈ ball v (n : ℤ)
    simp [ball]
  filter_upwards [hUopen.mem_nhds hxU] with y hy
  let δ : v.adicCompletion F := y - x
  have hδball : δ ∈ ball v (n : ℤ) := by simpa [δ, U] using hy
  have hyEq : y = x + δ := by dsimp [δ]; abel
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (e : ℤ)
  have haVal : Valued.v (a : v.adicCompletion F) = WithZero.exp (-(e : ℤ)) := by
    simpa [a] using localIntAux_unifLoc_zpow_valuation (v := v) (e : ℤ)
  have hδVal : Valued.v δ ≤ WithZero.exp (-(n : ℤ)) := by
    simpa [ball] using hδball
  have haδO : (a : v.adicCompletion F) * δ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, haVal]
    calc
      WithZero.exp (-(e : ℤ)) * Valued.v δ ≤
          WithZero.exp (-(e : ℤ)) * WithZero.exp (-(n : ℤ)) := by gcongr
      _ = WithZero.exp (-(e : ℤ) - (n : ℤ)) := by
        rw [← WithZero.exp_add]
        congr 1
      _ ≤ 1 := by
        rw [← WithZero.exp_zero]
        exact (WithZero.exp_le_exp).mpr (by omega)
  have hψδ : A.ψ v (-((a : v.adicCompletion F) * δ)) = 1 := by
    exact A.integral v _ ((v.adicCompletionIntegers F).neg_mem _ haδO)
  have hphaseArg : -((a : v.adicCompletion F) * (x + δ)) =
      -((a : v.adicCompletion F) * x) + -((a : v.adicCompletion F) * δ) := by ring
  have hphase : A.ψ v (-((a : v.adicCompletion F) * (x + δ))) =
      A.ψ v (-((a : v.adicCompletion F) * x)) := by
    rw [hphaseArg, (A.ψ v).map_add_eq_mul, hψδ, mul_one]
  have hnadd (x₁ x₂ : v.adicCompletion F) :
      L.n (Multiplicative.ofAdd (x₁ + x₂)) =
        L.n (Multiplicative.ofAdd x₁) * L.n (Multiplicative.ofAdd x₂) := by
    simpa using map_mul L.n (Multiplicative.ofAdd x₁) (Multiplicative.ofAdd x₂)
  have hcancel :
      (a : v.adicCompletion F) * δ * ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = δ := by
    calc
      _ = δ * ((a : v.adicCompletion F) * ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by ring
      _ = δ := by simp
  have hcomm : L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * δ)) * L.a a =
      L.a a * L.n (Multiplicative.ofAdd δ) := by
    calc
      _ = L.a a * L.n (Multiplicative.ofAdd
          ((a : v.adicCompletion F) * δ *
            ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F))) :=
        L.lift_na ((a : v.adicCompletion F) * δ) a
      _ = _ := by rw [hcancel]
  have hgroup :
      L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * (x + δ))) * L.a a =
        (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a) *
          L.n (Multiplicative.ofAdd δ) := by
    calc
      _ = L.w * (L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) *
            L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * δ))) * L.a a := by
          rw [show (a : v.adicCompletion F) * (x + δ) =
            (a : v.adicCompletion F) * x + (a : v.adicCompletion F) * δ by ring,
            hnadd ((a : v.adicCompletion F) * x) ((a : v.adicCompletion F) * δ)]
      _ = L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) *
            (L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * δ)) * L.a a) := by group
      _ = L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) *
            (L.a a * L.n (Multiplicative.ofAdd δ)) := by rw [hcomm]
      _ = _ := by group
  have hk : L.n (Multiplicative.ofAdd δ) ∈ L.Kc m := by
    apply (L.Kc_anti m n hm0 hmle)
    exact L.n_Kc n hm0n δ hδball
  have hvector :
      f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * (x + δ))) * L.a a) =
        f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a) := by
    rw [hgroup]
    exact hKc _ _ hk
  change A.ψ v (-((a : v.adicCompletion F) * y)) •
      f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * y)) * L.a a) =
    A.ψ v (-((a : v.adicCompletion F) * x)) •
      f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a)
  rw [hyEq, hphase, hvector]

theorem localIntAux_sphericalScaledIntegrand_on_integers (L : FinLocalCover D H v)
    (τ : TameSplitting L) (T : TorusRep D H v) (B : TameTorusBasis T)
    (A : AddCharData F) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ)
    (f0 : L.L → T.V) (hf0 : IsSection L T s f0)
    (h1 : f0 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g)
    (e : ℕ) (x : v.adicCompletion F) (hxO : x ∈ v.adicCompletionIntegers F) :
    localIntAux_sphericalScaledIntegrand L T A e f0 x =
      (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) •
        B.e (-(e : ZMod 3)) := by
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (e : ℤ)
  let b : ℂ := (1 : ℂ) / 2 + s
  have haVal : Valued.v (a : v.adicCompletion F) = WithZero.exp (-(e : ℤ)) := by
    simpa [a] using localIntAux_unifLoc_zpow_valuation (v := v) (e : ℤ)
  have haO : (a : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, haVal, ← WithZero.exp_zero]
    exact (WithZero.exp_le_exp).mpr (by omega)
  have haxO : (a : v.adicCompletion F) * x ∈ v.adicCompletionIntegers F :=
    (v.adicCompletionIntegers F).mul_mem _ _ haO hxO
  have hψ : A.ψ v (-((a : v.adicCompletion F) * x)) = 1 := by
    exact A.integral v _ ((v.adicCompletionIntegers F).neg_mem _ haxO)
  have hcancel : (a : v.adicCompletion F) * x *
      ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = x := by
    calc
      _ = x * ((a : v.adicCompletion F) *
          ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by ring
      _ = x := by simp
  have hna : L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a =
      L.a a * L.n (Multiplicative.ofAdd x) := by
    calc
      _ = L.a a * L.n (Multiplicative.ofAdd
          ((a : v.adicCompletion F) * x *
            ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F))) :=
        L.lift_na ((a : v.adicCompletion F) * x) a
      _ = _ := by rw [hcancel]
  have hvec : f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a) =
      f0 (L.w * L.a a) := by
    rw [show L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a =
      (L.w * L.a a) * L.n (Multiplicative.ofAdd x) by rw [mul_assoc, hna]; group]
    exact hK (L.w * L.a a) (L.n (Multiplicative.ofAdd x)) (τ.n_mem x hxO)
  have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
  have hwa0 := L.lift_wa a
  rw [hwInv] at hwa0
  have hwa : L.w * L.a a = L.a a⁻¹ * L.w := by
    calc
      L.w * L.a a = L.w * L.a a * (L.w * L.w) := by rw [L.w_sq]; simp
      _ = (L.w * L.a a * L.w) * L.w := by group
      _ = L.a a⁻¹ * L.w := by rw [hwa0]
  have hw1 : f0 L.w = B.e 0 := by
    calc
      f0 L.w = f0 (1 * L.w) := by simp
      _ = f0 1 := hK 1 L.w τ.w_mem
      _ = B.e 0 := h1
  have hcov := hf0.1 0 a⁻¹ L.w
  have hn0 : L.n (Multiplicative.ofAdd (0 : v.adicCompletion F)) = 1 := by simp
  rw [hn0, one_mul] at hcov
  have hvalue : f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * x)) * L.a a) =
      (((absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℝ) : ℂ) ^ b) •
        T.σa a⁻¹ (B.e 0) := by
    calc
      _ = f0 (L.w * L.a a) := hvec
      _ = f0 (L.a a⁻¹ * L.w) := congrArg f0 hwa
      _ = (((absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℝ) : ℂ) ^ b) •
            T.σa a⁻¹ (f0 L.w) := hcov
      _ = _ := by rw [hw1]
  have houterUnit : a⁻¹ = unifLoc v ^ (-(e : ℤ)) := by dsimp [a]; group
  have hOuterAbs : absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (qv v) ^ (e : ℤ) := by
    rw [houterUnit, localIntAux_absFin_zpow, localIntAux_absFin_unifLoc, inv_zpow']
    simp
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hOuterReal : absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (qv v) ^ ((e : ℤ) : ℝ) := by
    rw [hOuterAbs]
    exact (Real.rpow_intCast (qv v) (e : ℤ)).symm
  have hOuterComplex :
      (absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℂ) =
        (qv v : ℂ) ^ (e : ℂ) := by
    rw [hOuterReal, Complex.ofReal_cpow hqpos.le]
    congr 1 <;> norm_cast
  have hOuterPow :
      ((absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℝ) : ℂ) ^ b =
        (qv v : ℂ) ^ ((e : ℂ) * b) := by
    rw [hOuterComplex]
    exact localIntAux_qv_cpow_int_mul (v := v) (e : ℤ) b
  have hAct : T.σa a⁻¹ (B.e 0) = B.e (-(e : ZMod 3)) := by
    have h := localIntAux_tameBasis_unif_action D H v T B hv (-(e : ℤ)) (0 : ZMod 3)
    simpa [a] using h
  rw [localIntAux_sphericalScaledIntegrand, hψ, hvalue, hAct, hOuterPow]
  simp only [one_smul]
  rw [show (e : ℂ) * b = (e : ℂ) * ((1 : ℂ) / 2 + s) by dsimp [b]]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
