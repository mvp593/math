/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
public import Submission.CatalanMeasure.GenD.Signed.ShiftedKeyhole
public import Submission.CatalanMeasure.GenD.Analytic.ShiftedBounds
public import Submission.CatalanMeasure.GenD.Signed.RouteI.TerminalC

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedWeights

open Analytic Set Finset Polynomial Filter OAI.InternalCatalan CatalanMeasure.Parametric
open ShiftedContour IntervalNodesData TerminalC

noncomputable section

def psi : ℝ := 47828 / 1000

private theorem log_cap : Real.log (columnCap : ℝ) + 8263/250 < psi := by
  let chk : Bool := match LogEval.logQ 14 columnCap with
    | some (v,e) => decide (v+e+8263/250 < 47828/1000)
    | none => false
  have h : chk = true := by decide +kernel
  unfold chk at h
  split at h
  · rename_i v e he
    have hu := (LogEval.logQ_spec he).2.le_upper
    have hn := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    change Real.log (columnCap : ℝ) ≤ ((v+e : ℚ) : ℝ) at hu
    push_cast at hn hu
    unfold psi
    linarith
  · contradiction

private theorem unit_log_cap_26630 : Real.log (unitCap : ℝ) < 1346 / 100 := by
  let chk : Bool := match LogEval.logQ 14 unitCap with
    | some (v,e) => decide (v+e < 1346/100)
    | none => false
  have h : chk = true := by decide +kernel
  unfold chk at h
  split at h
  · rename_i v e he
    have hu := (LogEval.logQ_spec he).2.le_upper
    have hn := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    change Real.log (unitCap : ℝ) ≤ ((v+e : ℚ) : ℝ) at hu
    push_cast at hn hu
    linarith
  · contradiction

theorem unit_effective_log_cap_upper :
    Real.log (unitCap : ℝ) - 5 / 4 < 12692 / 1000 := by
  let chk : Bool := match LogEval.logQ 14 unitCap with
    | some (v,e) => decide (v+e-5/4 < 12692/1000)
    | none => false
  have h : chk = true := by decide +kernel
  unfold chk at h
  split at h
  · rename_i v e he
    have hu := (LogEval.logQ_spec he).2.le_upper
    have hn := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    change Real.log (unitCap : ℝ) ≤ ((v+e : ℚ) : ℝ) at hu
    push_cast at hn hu
    linarith
  · contradiction

theorem unit_rho_upper :
    58 * costC + 8263 / 250 + Real.log (unitCap : ℝ) < 137388487 / 500000 := by
  calc
    _ < 58 * costC + 8263 / 250 + 1346 / 100 := by linarith [unit_log_cap_26630]
    _ = 137388487 / 500000 := by norm_num [costC, sigmaC]

theorem stepped_rho_eq :
    58 * costC + 8263 / 250 + 12692 / 1000 = 137004487 / 500000 := by
  norm_num [costC, sigmaC]

private abbrev pot := ivlL ivlLo ivlHi
abbrev nodes := tauI ivlLo ivlHi
abbrev P := dc58.toParameters

private theorem factor {z : ℂ}
    (h : ‖z-1‖^24 * Real.exp (4*pot z) * max 1 (‖z-1/4‖^232) ≤ (columnCap:ℝ)^4 * ‖z‖^192) :
    ‖z-1‖^6 * Real.exp (pot z) * (max 1 ‖z-1/4‖)^58 ≤ (columnCap:ℝ) * ‖z‖^48 := by
  have hc : 0 ≤ (columnCap : ℝ) := by norm_num [columnCap]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  simp only [mul_pow, ← pow_mul]
  rw [← Real.exp_nat_mul]
  have hmax : (max 1 ‖z-1/4‖)^232 = max 1 (‖z-1/4‖^232) := by
    rcases le_total ‖z-1/4‖ 1 with h1 | h1
    · rw [max_eq_left h1, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h1)]
    · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
  norm_num only [Nat.reduceMul, Nat.cast_ofNat]
  rw [hmax]
  exact h

private theorem numerator {N : ℕ} (hN : 0 < N) (k : Fin (P.n N)) (a : Fin (53*N))
    (C : ℝ) (hC : 0 ≤ C)
    (hcard : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖((quadBasis (nodes N) a).map (algebraMap ℝ ℂ)).eval z‖ ≤
        C*N*Real.exp ((N:ℝ)*(pot z-pot (nodes N a)))) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hf : ‖z-1‖^6 * Real.exp (pot z) * (max 1 ‖z-1/4‖)^58 ≤ (columnCap:ℝ)*‖z‖^48) :
    ‖(((rowCommonFactor P N * quadBasis (nodes N) a * (X-1)^(P.q N)) *
      (X-Polynomial.C (1/4))^(P.n N-1-k)).map (algebraMap ℝ ℂ)).eval z‖ ≤
      (C*N*Real.exp ((N:ℝ)*(Real.log columnCap-pot (nodes N a)))) * ‖z‖^(P.b N+P.q N+(P.n N-1)) := by
  let v := ‖z-1/4‖
  have hc' : 0 < (columnCap:ℝ) := by norm_num [columnCap]
  have hk : P.n N-1-k ≤ 58*N := by change 58*N-1-k ≤ _; omega
  have hv : v^(P.n N-1-k) ≤ (max 1 v)^(58*N) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 v) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  let B := C*N*Real.exp (-(N:ℝ)*pot (nodes N a))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg := hcard z hz
  have hsplit (w : ℝ) : C*N*Real.exp ((N:ℝ)*(w-pot (nodes N a))) = B * (Real.exp w)^N := by
    rw [← Real.exp_nat_mul]
    dsimp [B]
    rw [mul_assoc (C*N), ← Real.exp_add]
    congr 2
    ring
  rw [hsplit] at hg ⊢
  rw [Real.exp_log hc']
  have hpow := pow_le_pow_left₀ (by positivity) hf N
  simp only [mul_pow, ← pow_mul] at hpow
  have hI : P.b N+P.q N+(P.n N-1) ≤ 70*N := by change 9*N+3*N+(58*N-1) ≤ _; omega
  have ht := pow_le_pow_of_le_one (norm_nonneg z) hz hI
  simp only [rowCommonFactor, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C, eval_mul, eval_pow, eval_X,
    eval_one, eval_sub, eval_C, norm_mul, norm_pow, map_div₀, map_one, map_ofNat]
  rw [norm_sub_rev 1 z]
  change ‖z‖^(9*N+3*N+2*(5*N)) * ‖z-1‖^(3*N) * _ * ‖z-1‖^(3*N) * v^(P.n N-1-k) ≤ _
  calc
    _ ≤ ‖z‖^(9*N+3*N+2*(5*N)) * ‖z-1‖^(3*N) * (B*(Real.exp (pot z))^N) *
        ‖z-1‖^(3*N) * (max 1 v)^(58*N) := by gcongr
    _ = (B*‖z‖^(22*N)) * (‖z-1‖^(6*N) * (Real.exp (pot z))^N * (max 1 v)^(58*N)) := by
      rw [show 9*N+3*N+2*(5*N)=22*N by omega, show 6*N=3*N+3*N by omega, pow_add]
      ring
    _ ≤ (B*‖z‖^(22*N)) * ((columnCap:ℝ)^N*‖z‖^(48*N)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (B*(columnCap:ℝ)^N) * ‖z‖^(70*N) := by rw [show 70*N=22*N+48*N by omega, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem weights : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k < P.n N → ∀ a : Fin (53*N),
    |(rowCommonFactor P N).eval (nodes N a)| * |shiftedWeight P N k (nodes N) a| ≤
      1 * (N:ℝ) * Real.exp ((psi+δc (nodes N a))*N) := by
  obtain ⟨C,hC,hcard⟩ := quadBasis_tauI_le ivlLo ivlHi ivlLo_lt ivl_disj ivl_lo_ge ivl_hi_le
  let slack := psi - (Real.log columnCap+8263/250)
  have hslack : 0 < slack := sub_pos.mpr log_cap
  filter_upwards [eventually_mul_pow_le_exp (4*71*C) 1 hslack, eventually_gt_atTop (0:ℕ)]
    with N hn hN k hk a
  let t := nodes N a
  let Q := ((rowCommonFactor P N * quadBasis (nodes N) a * (X-1)^(P.q N)) *
    (X-Polynomial.C (1/4))^(P.n N-1-k))
  let I := P.b N+P.q N+(P.n N-1)
  let M := C*N*Real.exp ((N:ℝ)*(Real.log columnCap-pot t))
  have hw := Keyhole.restrictedWeight_shiftedColumns P N (1/4) (⟨k,hk⟩ : Fin (P.n N)) (nodes N) a
    (general_common_basis_coeff_zero P (by decide) N (tauI_injective_data N) a)
  have hvalue : shiftedWeight P N k (nodes N) a =
      Keyhole.keyholeFunctional I Q / (rowCommonFactor P N).eval t := by
    rw [shiftedWeight, dif_pos hk]
    exact hw
  have hkey := Keyhole.keyhole_bound Q I I (by simp) (r := 225/256) (M := M) (B := M)
    (by norm_num) (by norm_num)
  have hloc := numerator hN (⟨k,hk⟩ : Fin (P.n N)) a C hC (hcard N a)
  have hcircle (z : ℂ) (hz : ‖z‖=225/256) := hloc z (by linarith) (factor (by rw [hz]; exact circle hz))
  have hseg (x : ℝ) (hl : 225/256 ≤ |x|) (hr : |x| ≤ 1) := hloc (x:ℂ) (by simpa using hr)
    (factor (by simpa only [Complex.norm_real, Real.norm_eq_abs] using segment hl hr))
  have hcirc : ∀ z : ℂ, ‖z‖=225/256 → ‖(Q.map (algebraMap ℝ ℂ)).eval z‖ ≤ M*(225/256)^I := by
    intro z hz
    simpa only [hz] using hcircle z hz
  have hline : ∀ x : ℝ, 225/256 ≤ |x| → |x| ≤ 1 → |Q.eval x| ≤ M*|x|^I := by
    intro x hl hr
    have hh := hseg x hl hr
    change ‖(Q.map (algebraMap ℝ ℂ)).eval (x:ℂ)‖ ≤ M*‖(x:ℂ)‖^I at hh
    simpa only [Keyhole.norm_eval_map_real, Complex.norm_real, Real.norm_eq_abs] using hh
  have hb := hkey hcirc hline
  rw [max_self] at hb
  have hs : 1+(I:ℝ) ≤ 71*N := by
    have : 1+I ≤ 71*N := by change 1+(9*N+3*N+(58*N-1)) ≤ _; omega
    exact_mod_cast this
  have hbase : |(rowCommonFactor P N).eval t| * |shiftedWeight P N k (nodes N) a| ≤
      (4*71*C*(N:ℝ)^1) * (N*Real.exp ((N:ℝ)*(Real.log columnCap-pot t))) := by
    rw [hvalue, abs_div]
    by_cases hh : (rowCommonFactor P N).eval t = 0
    · rw [hh, abs_zero, zero_mul]; positivity
    rw [mul_comm |(rowCommonFactor P N).eval t|, div_mul_cancel₀ _ (abs_ne_zero.mpr hh)]
    refine hb.trans ?_
    dsimp [M]
    calc _ ≤ 4*(71*(N:ℝ))*(C*N*Real.exp ((N:ℝ)*(Real.log columnCap-pot t))) := by gcongr
         _ = _ := by ring
  have ht := hC0_d N a
  change -pot t ≤ _ at ht
  refine hbase.trans ?_
  calc
    _ ≤ Real.exp (slack*N) * (N*Real.exp ((N:ℝ)*(Real.log columnCap-pot t))) := by
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (N:ℝ)*Real.exp (slack*N+(N:ℝ)*(Real.log columnCap-pot t)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      dsimp [slack]
      nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N)]

end
end CatalanMeasure.GenD.Signed.RouteI.ShiftedWeights
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
