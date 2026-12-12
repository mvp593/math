/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriRev
import Submission.Astra.UnitWeight
namespace Astra.Tri
open Polynomial OAI.InternalCatalan Set Finset Filter CatalanMeasure.Parametric
open CatalanMeasure.GenD CatalanMeasure.GenD.Analytic CatalanMeasure.GenD.Signed
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData TerminalC ShiftedContour
noncomputable section

def price (ι : Mode) : ℝ := 8263/250 + rate ι

theorem cap_log (ι : Mode) : Real.log (M ι:ℝ) + 8263/250 < price ι := by
  let chk : Bool := match LogEval.logQ 14 (M ι) with
    | some (v,e) => decide (v+e < rate ι)
    | none => false
  have h : chk = true := by cases ι <;> decide +kernel
  unfold chk at h
  split at h
  · rename_i v e he
    have hu := (LogEval.logQ_spec he).2.le_upper
    have hn := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    change Real.log ((M ι:ℚ):ℝ) ≤ ((v+e : ℚ) : ℝ) at hu
    push_cast at hn hu
    unfold price; linarith
  · contradiction

theorem num (ι : Mode) {N p m : ℕ} (h : p+m=P.n N) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (i : Fin m) (a : Fin (53*N)) (C : ℝ) (hC : 0 ≤ C)
    (hcard : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖((quadBasis (nodes N) a).map (algebraMap ℝ ℂ)).eval z‖ ≤
        C*N*Real.exp ((N:ℝ)*(pot z-pot (nodes N a)))) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (hf : ‖z-1‖^6 * Real.exp (pot z) * u ≤ (M ι:ℝ)*‖z‖^48)
    (hr : ‖((rev (P.n N) (van s * X^(i:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ 2*wt i*(phys s * u ^ N)) :
    ‖((numerator N a (van s * X^(i:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤
      (2*wt i*(phys s * (C*N*Real.exp ((N:ℝ)*(Real.log (M ι)-pot (nodes N a)))))) * ‖z‖^(P.b N+P.q N+(P.n N-1)) := by
  have hw := wt_pos i
  have hp := phys_nn hs
  have hc' := Mpos ι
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
  simp only [numerator,rowCommonFactor, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C, eval_mul, eval_pow, eval_X,
    eval_one, eval_sub, eval_C, norm_mul, norm_pow, map_div₀, map_one, map_ofNat]
  rw [norm_sub_rev 1 z]
  change ‖z‖^(9*N+3*N+2*(5*N)) * ‖z-1‖^(3*N) * _ * ‖z-1‖^(3*N) * ‖((rev (P.n N) (van s * X^(i:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ _
  have hpow2 : ‖z-1‖^(6*N) * (Real.exp (pot z))^N * u^N ≤ (M ι:ℝ)^N * ‖z‖^(48*N) := hpow
  rw [show 6*N=3*N+3*N by omega, pow_add] at hpow2
  calc
    _ ≤ ‖z‖^(9*N+3*N+2*(5*N)) * ‖z-1‖^(3*N) * (B*(Real.exp (pot z))^N) *
        ‖z-1‖^(3*N) * (2*wt i*(phys s * u^N)) := by gcongr
    _ = (2*wt i*phys s*B*‖z‖^(22*N)) * (‖z-1‖^(3*N)*‖z-1‖^(3*N) * (Real.exp (pot z))^N * u^N) := by
      rw [show 9*N+3*N+2*(5*N)=22*N by omega]; ring
    _ ≤ (2*wt i*phys s*B*‖z‖^(22*N)) * ((M ι:ℝ)^N * ‖z‖^(48*N)) := by gcongr
    _ = (2*wt i*(phys s*(B*(M ι:ℝ)^N))) * ‖z‖^(70*N) := by rw [show 70*N=22*N+48*N by omega, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem weights (ι : Mode) : ∀ᶠ N : ℕ in atTop, ∀ p m, p+m=P.n N → m ≤ 6*N → 
    ∀ (s : Fin p → ℝ), (∀ i, s i ∈ Ioo (0:ℝ) 1) → threshold ι*p ≤ ∑ i, F (s i) →
    ∀ (a : Fin m → Fin (53*N)) (j i : Fin m),
      |(rowCommonFactor P N).eval (nodes N (a j))| *
        ((m:ℝ) * |residual s (nodesW P nodes N a) j i|) ≤
          wt i * (phys s * ((N:ℝ) * Real.exp ((price ι + δc (nodes N (a j))) * N))) := by
  obtain ⟨C,hC,hcard⟩ := quadBasis_tauI_le ivlLo ivlHi ivlLo_lt ivl_disj ivl_lo_ge ivl_hi_le
  let slack := price ι - (Real.log (Tri.M ι)+8263/250)
  have hslack : 0 < slack := sub_pos.mpr (cap_log ι)
  filter_upwards [eventually_mul_pow_le_exp (2*58*4*71*C) 2 hslack, eventually_gt_atTop (0:ℕ)]
    with N hn hN p m h hm6 s hs hav av j i
  let a := av j
  let t := nodes N a
  let R := van s * X^(i:ℕ)
  let Q := numerator N a R
  let I := P.b N+P.q N+(P.n N-1)
  let M := 2*wt i*(phys s * (C*N*Real.exp ((N:ℝ)*(Real.log (Tri.M ι)-pot t))))
  have hw := wt_pos i
  have hp := phys_nn hs
  have hvalue : residual s (nodesW P nodes N av) j i =
      Keyhole.keyholeFunctional I Q / (rowCommonFactor P N).eval t :=
    weight_rev P N (P.n N) (nodes N) a
      (general_common_basis_coeff_zero P (by decide) N (tauI_injective_data N) a) R
  have hkey := Keyhole.keyhole_bound Q I I (by simp) (r := 51/64) (M := M) (B := M)
    (by norm_num) (by norm_num)
  have hloc := num ι h s hs i a C hC (hcard N a)
  have hcirc : ∀ z : ℂ, ‖z‖=51/64 → ‖(Q.map (algebraMap ℝ ℂ)).eval z‖ ≤ M*(51/64)^I := by
    intro z hz
    have aux := hloc z (by linarith) _ (field_nn ι z) (circle_factor ι z hz) (rev_circle ι h s hs hav i hz)
    simpa only [hz] using aux
  have hline : ∀ x : ℝ, 51/64 ≤ |x| → |x| ≤ 1 → |Q.eval x| ≤ M*|x|^I := by
    intro x hl hr
    have hz : ‖(x:ℂ)‖ ≤ 1 := by simpa using hr
    have hz0 : 0 < ‖(x:ℂ)‖ := by simpa using (show 0 < |x| by linarith)
    have hh := hloc x hz _ (by unfold profile; positivity : 0 ≤ profile (x:ℂ)^58 * (1000/893)^6) (line_factor ι hl hr)
      (rev_line hm6 h s hs i hz0 hz)
    change ‖(Q.map (algebraMap ℝ ℂ)).eval (x:ℂ)‖ ≤ M*‖(x:ℂ)‖^I at hh
    simpa only [Keyhole.norm_eval_map_real, Complex.norm_real, Real.norm_eq_abs] using hh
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
  change |(rowCommonFactor P N).eval t| * ((m:ℝ) * |residual s (nodesW P nodes N av) j i|) ≤
      wt i * (phys s * ((N:ℝ)*Real.exp ((price ι+δc t)*N)))
  rw [hvalue,abs_div,mul_left_comm]
  by_cases hh : (rowCommonFactor P N).eval t = 0
  · rw [hh,abs_zero,zero_mul,mul_zero]; positivity
  rw [mul_comm |(rowCommonFactor P N).eval t|, div_mul_cancel₀ _ (abs_ne_zero.mpr hh)]
  calc
    _ ≤ (58*N:ℝ) * (4*(71*N)*M) := by
      refine (mul_le_mul hm hb (abs_nonneg _) (by positivity)).trans ?_
      dsimp [M]; gcongr
    _ = wt i * (phys s * ((2*58*4*71*C*(N:ℝ)^2) * (N*Real.exp ((N:ℝ)*(Real.log (Tri.M ι)-pot t))))) := by dsimp [M]; ring
    _ ≤ wt i * (phys s * (Real.exp (slack*N) * (N*Real.exp ((N:ℝ)*(Real.log (Tri.M ι)-pot t))))) := by gcongr
    _ = wt i * (phys s * ((N:ℝ)*Real.exp (slack*N+(N:ℝ)*(Real.log (Tri.M ι)-pot t)))) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      apply mul_le_mul_of_nonneg_left _ hp
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      dsimp [slack,t]
      nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N)]
end
end Astra.Tri
#print axioms Astra.Tri.weights
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
