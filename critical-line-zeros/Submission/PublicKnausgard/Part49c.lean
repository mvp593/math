/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49b
section Src_Distinct67_DetectorMoments
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace Distinct67
theorem detector_gram (hRH : RiemannHypothesis) (w : BHB.Weight) (P R : Polynomial ℝ) (hP : P.eval 0 = 0)
    (hR : R.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re) (Dgram P R θ) :=
  WPC.gram hRH w P R hP hR hθ hθ'
end Distinct67
end
end Src_Distinct67_DetectorMoments
section Src_Distinct67_WPD_Defs
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
def varpi (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * Real.log d
def ckn (T : ℝ) (k n : ℕ) : ℝ :=
  let k' := k / Nat.gcd k n
  let n' := n / Nat.gcd k n
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0
def MM (T : ℝ) (x a : ℕ → ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ 2 * ∑' k : ℕ, ∑' n : ℕ, x k * a n / n * ckn T k n
def Xpoly (a : ℕ → ℝ) (s : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)
structure CondN (h : ℝ) (R : ℕ) (M T : ℝ) (a : ℕ → ℝ) : Prop where
  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card ≤ R
  bdd : ∀ n, |a n| ≤ M * ∏ p ∈ n.primeFactors, un T p
  bv : ∀ m, 1 ≤ m → ∃ wm : ℝ → ℝ, (∀ t, 0 ≤ t → |wm t| ≤ M) ∧
    eVariationOn wm (Set.Ici 0) ≤ ENNReal.ofReal M ∧
    ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * wm (un T p)
def molCoef (P : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k)
def kernCoef (d : ℕ) (K : (Fin d → ℝ) → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ n.primeFactors.card = d then
    (∏ p ∈ n.primeFactors, un T p) * K (fun i => un T ((n.primeFactors.sort (· ≤ ·)).getD i 0))
  else 0
open LowBand BHB BHB.Red
def diagCoef (L : LowBand.Data) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange L.θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k = n then L.b T k * dco (Xtr T) m else 0
def forwCoef (L : LowBand.Data) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange L.θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then L.b T k * dco (Xtr T) m * Λ (n / (m * k)) else 0
def Zcross (L : LowBand.Data) (w : BHB.Weight) (T : ℝ) (A : ℂ → ℂ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * BmolP L.P L.θ T s * (starRingEnd ℂ) (A s))
structure NData where
  L : LowBand.Data
  hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |L.P x| ≤ 1
  S : ℝ → Finset ℕ
  v : ℝ → ℕ → ℝ
  h : ℝ
  hh : 0 < h
  hh₁ : h < 1
  hS : ∀ T, 2 ≤ T → S T ⊆ Krange h T
  hv : ∀ T n, n ∉ S T → v T n = 0
  M : ℝ
  hM : 0 ≤ M ∧ ∀ T, 2 ≤ T → ∀ n, |v T n| ≤ M
  hτ : ∃ (c : ℕ) (Cτ : ℝ), ∀ T, 2 ≤ T → ∀ n ∈ S T, (n.divisors.card : ℝ) ≤ Cτ * (1 + Real.log T) ^ c
  hsum : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |v T n| / n ≤ C
namespace NData
variable (D : NData)
def V (T : ℝ) (s : ℂ) : ℂ := D9.dirPoly (D.S T) (D.v T) s
def ZV (w : BHB.Weight) (T : ℝ) : ℂ := Zcross D.L w T (D.V T)
def LinVp (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k n M : ℂ) * wtwo w.h T ((M : ℝ) * n / k)
def AV (T : ℝ) (k u : ℕ) : ℝ := ∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0
def LinV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
def MainV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)
def Gdiag (w : BHB.Weight) (T : ℝ) : ℂ :=
  Gam w T 1 * ((∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n : ℝ) : ℂ)
def Forw (w : BHB.Weight) (T : ℝ) : ℂ :=
  ((T : ℂ) * w.k 0) * ((∑ n ∈ D.S T, D.v T n / n * forwCoef D.L T n : ℝ) : ℂ)
def PhiSum (β : Betas) (T : ℝ) : ℝ := ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
end NData
def thetaP (θ h : ℝ) : ℝ := max θ (h - 1 / 2)
def cutθ (θ h : ℝ) : ℝ := (1 + 2 * thetaP θ h) / 4
theorem thetaP_lt {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : thetaP θ h < 1 / 2 :=
  max_lt hθ (by linarith)
theorem le_thetaP (θ h : ℝ) : θ ≤ thetaP θ h := le_max_left _ _
theorem lt_cutθ {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : θ < cutθ θ h := by
  have h1 := le_thetaP θ h
  have h2 := thetaP_lt hθ hh
  unfold cutθ
  linarith
theorem cutθ_lt {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : cutθ θ h < 1 / 2 := by
  have h2 := thetaP_lt hθ hh
  unfold cutθ
  linarith
end Distinct67.WPD
end
end Src_Distinct67_WPD_Defs
section Src_Distinct67_WPD_Short_Split
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace ShortRed
variable (D : NData)
def cc (T : ℝ) (k m n : ℕ) : ℝ := bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n
def tri (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), F k m n
def ccs (T : ℝ) (k m n : ℕ) : ℂ := ((cc D T k m n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
def ZD (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
def Zp (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
def ZE (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
def PoleV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  (cc D T k m n : ℂ) * (Hc w (I / (2 * T)) / (n : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))
def GamV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Gam w T ((m : ℝ) * k / n)
def GoffV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  if m * k = n then 0 else ccs D T k m n * Gam w T ((m : ℝ) * k / n)
def PsV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Pside w T ((m : ℝ) * k / n)
def ReflV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))
def pois (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
    ∑' ℓ : ℕ, (Λ ℓ : ℂ) * F k (ℓ * n)
def J0V (w : Weight) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0
def JneV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j
def LsumV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j
theorem exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ M ∧ |deriv D.L.P x| ≤ M :=
  D.L.exists_MP
theorem abs_b_le' {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange D.L.θ T) : |bcoefP D.L.P D.L.θ T k| ≤ M :=
  abs_b_le D.L hM hT hk
theorem norm_B_le' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖BmolP D.L.P D.L.θ T (1/2 + t*I)‖ ≤ C * T ^ (D.L.θ/2) :=
  norm_B_le D.L
theorem sums_k' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ C * T ^ D.L.θ ∧
    ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k ≤ C * Real.log T :=
  sums_k D.L
theorem mem_S {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h := by
  have h := D.hS T hT hn
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange (by linarith) h⟩
theorem norm_V_le {T : ℝ} (hT : 2 ≤ T) (t : ℝ) : ‖D.V T (1/2 + t*I)‖ ≤ 2 * D.M * T ^ (D.h/2) := by
  show ‖∑ n ∈ D.S T, (D.v T n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ _
  exact BoundsAux.norm_sum_le_of_subset (by linarith) D.hM.1 (D.hS T hT) (D.v T)
    (fun n _ => D.hM.2 T hT n) t
theorem sums_v (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| / n ≤ C ∧ ∑ n ∈ D.S T, |D.v T n| * (n:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ n ∈ D.S T, |D.v T n| ≤ C * T ^ D.h := by
  obtain ⟨C, T₀, hC⟩ := D.hsum
  have hM0 := D.hM.1
  refine ⟨max C D.M, max T₀ 2, le_max_of_le_right hM0, le_max_right _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h1 : ∑ n ∈ D.S T, |D.v T n| / n ≤ max C D.M := (hC T hTT).trans (le_max_left _ _)
  refine ⟨h1, le_trans (Finset.sum_le_sum fun n hn => ?_) h1, ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_S D hT2 hn).1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have hc : ((D.S T).card : ℝ) ≤ T ^ D.h :=
      (Nat.cast_le.mpr (Finset.card_le_card (D.hS T hT2))).trans (BHB.Red.BD.card_Krange_le hT0.le)
    calc ∑ n ∈ D.S T, |D.v T n| ≤ ∑ n ∈ D.S T, D.M := Finset.sum_le_sum fun n _ => D.hM.2 T hT2 n
      _ = (D.S T).card * D.M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.h * D.M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ max C D.M * T ^ D.h := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT0.le _)
theorem norm_BV_le (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((D.L.θ + D.h) / 2) := by
  obtain ⟨CB, hCB⟩ := (norm_B_le' D)
  have hM0 := D.hM.1
  refine ⟨|CB| * (2 * D.M), mul_nonneg (abs_nonneg _) (by linarith), fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := norm_V_le D hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖BmolP D.L.P D.L.θ T ρ‖ ≤ |CB| * T ^ (D.L.θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  have hV0 : 0 ≤ 2 * D.M * T ^ (D.h / 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hT0.le _)
  calc ‖BmolP D.L.P D.L.θ T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (D.L.θ / 2)) * (2 * D.M * T ^ (D.h / 2)) :=
        mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    _ = |CB| * (2 * D.M) * T ^ ((D.L.θ + D.h) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring
theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le D hRH
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((D.L.θ + D.h) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((D.L.θ + D.h) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((D.L.θ + D.h) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((D.L.θ + D.h) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((D.L.θ + D.h) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring
theorem DBV_eq (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)) := by
    simp only [NData.V, D9.dirPoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
      = (∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  unfold cc
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring
theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.ZV w T = -ZD D w T + Zp D w T + ZE D w T := by
  obtain ⟨h1, h2, h3⟩ := summable_pieces D hRH w hT
  unfold NData.ZV WPD.Zcross ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring
theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp D w T‖ ≤ C * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((D.L.θ + D.h) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => K / (1 + |s.im|) ^ 4) (ρ : ℂ) := by
    intro ρ
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    have h' : ‖ptr (Xtr T) ρ‖
        ≤ |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
      refine h.trans ?_
      gcongr
      exact le_abs_self C
    dsimp only
    rw [mul_assoc, norm_mul]
    calc ‖ptr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((D.L.θ + D.h) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w
    (F := fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => K / (1 + |s.im|) ^ 4) hF hsumm).2
  have h2 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)
        = K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  unfold Zp
  refine h1.trans ?_
  rw [h2]
  calc K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
      ≤ K * (|Z| / T ^ 2) :=
        mul_le_mul_of_nonneg_left (hle.trans (div_le_div_of_nonneg_right (le_abs_self Z) (by positivity)))
          hK0
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp
theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE D w T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((D.L.θ + D.h) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((D.L.θ + D.h) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.L.hθ', D.hh₁])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
      rw [hu]
      exact hM T hT ρ
    dsimp only
    rw [mul_assoc, norm_mul]
    by_cases hγ : T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im|
    · have h := hC₂ T hT (ρ : ℂ).im
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₂| * (1 + |(ρ : ℂ).im|) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      rw [if_pos hγ, mul_one]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₁| / T ^ 3) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = a := by rw [ha]; ring
  have hs0 := (hD₀ T hT).1
  have hs2 := (hD₂ T hT).1
  have hs3 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs2
    · have := w.h_nonneg ((ρ : ℂ).im / T)
      split_ifs <;> positivity
    · have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T) :=
        mul_nonneg (by positivity) (w.h_nonneg _)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h1
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)
        = a * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T))
          + b * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    intro ρ
    rw [pow_zero]
    ring
  have hsA := hs0.mul_left a
  have hsB := hs3.mul_left b
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)) :=
    (hsA.add hsB).congr fun ρ => (heq ρ).symm
  have h1 := (norm_zsum_le w
    (F := fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
      * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) hF hsumm).2
  rw [tsum_congr heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left] at h1
  have h0 := (hD₀ T hT).2
  have h3 := hD₃ T hT
  have hT3 : 0 < T ^ 3 := by positivity
  have hA : a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ M * (|C₁| * |D₀|) := by
    have e : D₀ * T ^ (0 + 1) * Real.log T ≤ |D₀| * T * Real.log T := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D₀) hT0.le) hlog0
    have huL : u * Real.log T ≤ T * T := mul_le_mul huT hlogT hlog0 hT0.le
    calc a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ a * (|D₀| * T * Real.log T) := mul_le_mul_of_nonneg_left (h0.trans e) ha0
      _ = M * (|C₁| * |D₀|) * ((u * Real.log T) / (T * T)) := by
          rw [ha]
          field_simp
      _ ≤ M * (|C₁| * |D₀|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact huL
      _ = M * (|C₁| * |D₀|) := mul_one _
  have hBd : b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ M * (|C₂| * |D₃|) := by
    have e : D₃ / T ^ 1 ≤ |D₃| / T := by
      rw [pow_one]
      exact div_le_div_of_nonneg_right (le_abs_self D₃) hT0.le
    calc b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ b * (|D₃| / T) := mul_le_mul_of_nonneg_left (h3.trans e) hb0
      _ = M * (|C₂| * |D₃|) * (u / T) := by rw [hb]; ring
      _ ≤ M * (|C₂| * |D₃|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hT0]
          exact huT
      _ = M * (|C₂| * |D₃|) := mul_one _
  unfold ZE
  exact h1.trans (add_le_add hA hBd)
theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = tri D T fun k m n => ccs D T k m n * Kx w.h T ((m:ℝ) * k / n) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), (mem_S D hT hp).1⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)))
    (fun i => (cc D T i.2.1 i.2.2 i.1 : ℂ))
    (fun i s => ((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s)))
    (fun i hi => (zsum_cpow_mul_conj hRH w hT0 (hN i hi).1 (hN i hi).2).1)]
  unfold tri
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
  have hN' := hN (p, (k, m)) (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hk, hm⟩⟩)
  have hmk : 1 ≤ m * k := hN'.1
  have hp1 : 1 ≤ p := hN'.2
  dsimp only
  rw [(zsum_cpow_mul_conj hRH w hT0 hmk hp1).2]
  unfold ccs
  push_cast
  ring
theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = PoleV D w T + GamV D w T - PsV D w T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri D hRH w hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT hp).1
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 0 < (m : ℝ) * k / p := by positivity
  dsimp only
  rw [Kx_eq hRH w hT0 hx]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((m : ℝ) * k / p) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx
  have hss : s * s * p = (m : ℝ) * k := by
    rw [hs, Real.mul_self_sqrt hx.le]
    field_simp
  have ha : Real.sqrt ((m : ℝ) * k * p) = s * p := by
    rw [show (m : ℝ) * k * p = (s * p) * (s * p) by rw [← hss]; ring]
    exact Real.sqrt_mul_self (by positivity)
  rw [← hs]
  unfold ccs
  rw [ha]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hp0.ne')
  have hssC : (m : ℂ) * k = (s : ℂ) * s * p := by exact_mod_cast hss.symm
  have e1 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (I / (2 * T)) * (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ)) := by
    push_cast
    field_simp
  have e2 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (-I / (2 * T)) / (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (-I / (2 * T)) / ((m : ℂ) * k)) := by
    rw [hssC]
    push_cast
    field_simp
  linear_combination e1 + e2
end ShortRed
end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Split
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
