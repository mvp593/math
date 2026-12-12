/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Pair
import Submission.Astra.PairCircle
import Submission.Astra.UnitWeight
import Mathlib.Order.Interval.Finset.Fin
namespace Astra.PairBasis
open Polynomial OAI.InternalCatalan Set Finset Filter CatalanMeasure.Parametric
open CatalanMeasure.GenD CatalanMeasure.GenD.Analytic CatalanMeasure.GenD.Signed
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData TerminalC ShiftedContour
noncomputable section

def pairCap : ℕ := 156260
def fee : ℝ := 8263/250 + 11960/1000

theorem cap_log : Real.log (pairCap:ℝ) + 8263/250 < fee := by
  let chk : Bool := match LogEval.logQ 14 pairCap with
    | some (v,e) => decide (v+e < 11960/1000)
    | none => false
  have h : chk = true := by decide +kernel
  unfold chk at h
  split at h
  · rename_i v e he
    have hu := (LogEval.logQ_spec he).2.le_upper
    have hn := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    change Real.log (pairCap : ℝ) ≤ ((v+e : ℚ) : ℝ) at hu
    push_cast at hn hu
    unfold fee; linarith
  · contradiction

theorem pair_num {N p m : ℕ} (h : p+m=P.n N) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (i : Fin m) (hi : 2*N ≤ i.val) (a : Fin (53*N)) (C : ℝ) (hC : 0 ≤ C)
    (hcard : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖((quadBasis (nodes N) a).map (algebraMap ℝ ℂ)).eval z‖ ≤
        C*N*Real.exp ((N:ℝ)*(pot z-pot (nodes N a)))) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((numerator N a (van s * B (11/32) 1 N i)).map (algebraMap ℝ ℂ)).eval z‖ ≤
      phys s * (C*N*Real.exp ((N:ℝ)*(Real.log pairCap-pot (nodes N a)))) := by
  have hg := hcard z hz.le
  have hp := phys_nn hs
  have hc' : 0 < (pairCap : ℝ) := by norm_num [pairCap]
  let B := C*N*Real.exp (-(N:ℝ)*pot (nodes N a))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsplit (w : ℝ) : C*N*Real.exp ((N:ℝ)*(w-pot (nodes N a))) = B * (Real.exp w)^N := by
    rw [← Real.exp_nat_mul]
    dsimp [B]; rw [mul_assoc (C*N), ← Real.exp_add]; congr 2; ring
  rw [hsplit] at hg ⊢
  rw [Real.exp_log hc']
  have hfactor : ‖z-1‖^6 * Real.exp (pot z) * profile z ^ 58 * |11/32 + 2*z.re| ≤ pairCap := circle z hz
  have hp0 : 0 ≤ profile z := le_trans zero_le_one (le_max_left _ _)
  have hpow := pow_le_pow_left₀ (by positivity) hfactor N
  simp only [mul_pow, ← pow_mul] at hpow
  have hr : ‖((rev (P.n N) (van s * PairBasis.B (11/32) 1 N i)).map (algebraMap ℝ ℂ)).eval z‖ ≤
      phys s * profile z ^ (P.n N) * |11/32 + 2*z.re|^N := by
    rw [rev_pair s h _ _ _ _ hi (norm_pos_iff.mp (by rw [hz]; norm_num)),
      on_circle (b := 1) (by rw [hz];norm_num),hz,mul_one,mul_one]
    exact mul_le_mul_of_nonneg_right (rev_bound h s hs i hz) (by positivity)
  simp only [numerator,rowCommonFactor,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sub,Polynomial.map_one,eval_mul,eval_pow,eval_X,eval_one,eval_sub,norm_mul,norm_pow,hz,one_pow,one_mul]
  rw [norm_sub_rev 1 z]
  change ‖z-1‖^(3*N) * _ * ‖z-1‖^(3*N) * _ ≤ _
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (by positivity)) (by positivity)) hr (norm_nonneg _) (by positivity)) ?_
  rw [show P.n N = 58*N from rfl]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB) hp)
  rw [show 6*N = 3*N + 3*N by omega,pow_add]; ring

theorem pair_weights : ∀ᶠ N : ℕ in atTop, ∀ p m, p+m=P.n N →
    ∀ (s : Fin p → ℝ), (∀ j, s j ∈ Ioo (0:ℝ) 1) → ∀ (a : Fin m → Fin (J P N)) (j i : Fin m),
      2*N ≤ i.val → |(rowCommonFactor P N).eval (nodes N (a j))| *
        ((m:ℝ) * |residualB s (nodesW P nodes N a) (B (11/32) 1 N) j i|) ≤
          phys s * ((N:ℝ) * Real.exp ((fee + δc (nodes N (a j))) * N)) := by
  obtain ⟨C,hC,hcard⟩ := quadBasis_tauI_le ivlLo ivlHi ivlLo_lt ivl_disj ivl_lo_ge ivl_hi_le
  let slack := fee - (Real.log pairCap+8263/250)
  have hslack : 0 < slack := sub_pos.mpr cap_log
  filter_upwards [eventually_mul_pow_le_exp (58*4*71*C) 2 hslack, eventually_gt_atTop (0:ℕ)]
    with N hn hN p m h s hs av j i hi
  let a := av j
  let t := nodes N a
  let R := van s * B (11/32) 1 N i
  let Q := numerator N a R
  let I := P.b N+P.q N+(P.n N-1)
  let M := phys s * (C*N*Real.exp ((N:ℝ)*(Real.log pairCap-pot t)))
  have hp := phys_nn hs
  have hvalue : residualB s (nodesW P nodes N av) (B (11/32) 1 N) j i =
      Keyhole.keyholeFunctional I Q / (rowCommonFactor P N).eval t :=
    weight_rev P N (P.n N) (nodes N) a
      (general_common_basis_coeff_zero P (by decide) N (tauI_injective_data N) a) R
  have hkey := Keyhole.keyhole_bound Q I I (by simp) (r := 1) (M := M) (B := M)
    (by norm_num) (by norm_num)
  have hcirc : ∀ z : ℂ, ‖z‖=1 → ‖(Q.map (algebraMap ℝ ℂ)).eval z‖ ≤ M*1^I := by
    intro z hz; rw [one_pow,mul_one]; exact pair_num h s hs i hi a C hC (hcard N a) z hz
  have hline : ∀ x : ℝ, 1 ≤ |x| → |x| ≤ 1 → |Q.eval x| ≤ M*|x|^I := by
    intro x hl hr
    have hx := le_antisymm hr hl
    rw [hx,← Keyhole.norm_eval_map_real]
    exact hcirc x (by simpa)
  have hb := hkey hcirc hline
  rw [max_self] at hb
  have hI : 1+(I:ℝ) ≤ 71*N := by
    have : 1+I ≤ 71*N := by change 1+(9*N+3*N+(58*N-1)) ≤ _; omega
    exact_mod_cast this
  have hm : (m:ℝ) ≤ 58*N := by
    have : m ≤ 58*N := by change p+m=58*N at h; omega
    exact_mod_cast this
  have ht := hC0_d N a
  change -pot t ≤ _ at ht
  change |(rowCommonFactor P N).eval t| * ((m:ℝ) * |residualB s (nodesW P nodes N av) (B (11/32) 1 N) j i|) ≤
      phys s * ((N:ℝ)*Real.exp ((fee+δc t)*N))
  rw [hvalue,abs_div,mul_left_comm]
  by_cases hh : (rowCommonFactor P N).eval t = 0
  · rw [hh,abs_zero,zero_mul,mul_zero]; positivity
  rw [mul_comm |(rowCommonFactor P N).eval t|, div_mul_cancel₀ _ (abs_ne_zero.mpr hh)]
  calc
    _ ≤ (58*N:ℝ) * (4*(71*N)*M) := by
      refine (mul_le_mul hm hb (abs_nonneg _) (by positivity)).trans ?_
      dsimp [M]; gcongr
    _ = phys s * ((58*4*71*C*(N:ℝ)^2) * (N*Real.exp ((N:ℝ)*(Real.log pairCap-pot t)))) := by dsimp [M]; ring
    _ ≤ phys s * (Real.exp (slack*N) * (N*Real.exp ((N:ℝ)*(Real.log pairCap-pot t)))) := by gcongr
    _ = phys s * ((N:ℝ)*Real.exp (slack*N+(N:ℝ)*(Real.log pairCap-pot t))) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      dsimp [slack,t]
      nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N)]
end
end Astra.PairBasis
#print axioms Astra.PairBasis.pair_weights
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
