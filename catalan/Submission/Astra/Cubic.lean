/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.Parametric.MixedLogs
import Submission.OAI.NumberTheory.Catalan.Estimates.RealEnergySupDual
import Submission.CatalanMeasure.GenD.Signed.LogEval
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Astra.Cubic
open Real Set Finset OAI.InternalCatalan CatalanMeasure.Parametric CatalanMeasure.GenD.Signed
noncomputable section
variable {p N m : ℕ}

set_option maxHeartbeats 1600000
/-- A rational displacement; the pair kernel separates into a sum and a rank-one product. -/
def V (s : ℝ) := 1/(1+3/4*s)
def T (s : ℝ) := (1-s)*V s+1/20
def f (s : ℝ) := s + s*(1-s)*T s/10
def D (s t : ℝ) := 4/3*(s+t)-40/9+49/9*V s*V t+1/20*(1-s-t)
def B (s : ℝ) := 965/1000*(8/3*s-40/9+49/9*(19/25)*(2*V s-19/25)+1/20*(1-2*s))-17076/1000000
def W (s : ℝ) := 147/1000*((1-s)*T s)-78/1000*(s*T s)
def K (s : ℝ) := s*(1-s)*T s/(1+s)
def G (s : ℝ) := B s + W s - K s

theorem Tbounds {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < T s ∧ T s ≤ 21/20 ∧ s*T s ≤ 3/10 := by
  have := hs.1
  have h : V s ≤ 1 := by unfold V; rw [div_le_iff₀ (by positivity)]; linarith
  have h' := mul_le_of_le_one_right (sub_nonneg.mpr hs.2.le) h
  unfold T
  refine ⟨by have h1 := sub_pos.mpr hs.2; unfold V; positivity, by linarith, ?_⟩
  nlinarith [sq_nonneg (s-1/2),hs.2]

private theorem diag (s : ℝ) (h : 0 ≤ s) :
    0 ≤ (8/3*s-40/9+1/20*(1-2*s)+3/10)*(1+3/4*s)^2 + 49/9 := by
  nlinarith only [mul_nonneg h (sq_nonneg (s-3/5)),sq_nonneg (s-3/5),sq_nonneg (s-13/20)]

theorem DD {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    -3/10 ≤ D s t ∧ D s t ≤ 21/20 := by
  have hs0 := hs.1; have ht0 := ht.1
  let z := (s+t)/2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hp : (1+3/4*s)*(1+3/4*t) ≤ (1+3/4*z)^2 := by dsimp [z]; nlinarith [sq_nonneg (s-t)]
  have hn : 8/3*z-40/9+1/20*(1-2*z)+3/10 ≤ 0 := by dsimp [z]; linarith [hs.2,ht.2]
  have hb := (diag z hz).trans (add_le_add_left (mul_le_mul_of_nonpos_left hp hn) _)
  dsimp [z] at hb
  unfold D V
  constructor
  · field_simp; linarith only [hb]
  · have ha : 1/((1+3/4*s)*(1+3/4*t)) ≤ 1/(1+3/4*(s+t)) := by
      gcongr; nlinarith
    have he : 1/(1+3/4*(s+t)) ≤ 1-(s+t)/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ s+t by positivity) (show 0 ≤ 2-(s+t) by linarith [hs.2,ht.2])]
    rw [mul_assoc (49/9:ℝ),div_mul_div_comm,one_mul]
    linarith [ha.trans he]

theorem diff {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    f t - f s = (1+D s t/10)*(t-s) := by
  have := hs.1; have := ht.1; unfold f T D V; field_simp; ring

theorem inc {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ≤ f s := by
  have := (Tbounds hs).1; have := hs.1; have := sub_pos.mpr hs.2
  unfold f; exact le_add_of_nonneg_right (by positivity)

theorem mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : f s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_lt_of_le hs.1 (inc hs), ?_⟩
  unfold f
  nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0 < 1-s*T s/10 by linarith [(Tbounds hs).2.2])]

theorem inj {s : Fin p → ℝ} (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective s) :
    Function.Injective (f ∘ s) := by
  intro i j he
  have hd := diff (hs j) (hs i)
  change f (s i) = f (s j) at he
  rw [he,sub_self] at hd
  have hp : 0 < 1+D (s j) (s i)/10 := by linarith [(DD (hs j) (hs i)).1]
  exact hi (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hp.ne'))

private def checkLog (x a : ℚ) := match LogEval.logQ 12 x with
  | some (v,e) => decide (a ≤ v-e)
  | none => false
private theorem lower {x a : ℚ} (h : checkLog x a = true) : (a:ℝ) ≤ log x := by
  unfold checkLog at h
  split at h
  · rename_i v e he
    exact (Rat.cast_le.mpr (of_decide_eq_true h)).trans (LogEval.logQ_spec he).2.ge_lower
  · contradiction
private theorem lpos : 998/10000 ≤ log (221/200) := by
  simpa using lower (x:=221/200) (a:=998/10000) (by decide +kernel)
private theorem lneg : -305/10000 ≤ log (97/100) := by
  simpa using lower (x:=97/100) (a:=-305/10000) (by decide +kernel)

theorem logpair1 {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hne : t ≠ s) :
    (965/1000*D s t-17076/1000000)/10 ≤ log |f t-f s| - log |t-s| := by
  obtain ⟨hl,hu⟩ := DD hs ht
  let a := (21-20*D s t)/27
  let b := (6+20*D s t)/27
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (97/100:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show (221/200:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) ha hb (by dsimp [a,b]; ring)
  simp only [smul_eq_mul] at h
  rw [show a*(97/100)+b*(221/200) = 1+D s t/10 by dsimp [a,b]; ring] at h
  rw [diff hs ht,abs_mul,abs_of_pos (show 0 < 1+D s t/10 by linarith),
    log_mul (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hne)).ne']
  have hh := (add_le_add (mul_le_mul_of_nonneg_left lneg ha) (mul_le_mul_of_nonneg_left lpos hb)).trans h
  dsimp [a,b] at hh
  linarith

theorem logpair (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective s) :
    ((p:ℝ)*(∑ i, B (s i))-p)/10 ≤
      2*(∑ i, ∑ j ∈ Ioi i,log |(f ∘ s) j-(f ∘ s) i|) - 2*(∑ i, ∑ j ∈ Ioi i,log |s j-s i|) := by
  let g := fun i j => (965/1000*D (s i) (s j)-17076/1000000)/10
  have he := energy_sum_pairs_of_symmetric p g (fun i j => by unfold g D; ring)
  have hd : (∑ i, g i i) ≤ p/10 := by
    apply (sum_le_sum (s:=univ) fun i _ => show g i i ≤ 1/10 by dsimp [g]; linarith [(DD (hs i) (hs i)).2]).trans
    simp; linarith
  have ha : (p:ℝ)*(∑ i, B (s i))/10 ≤ ∑ i, ∑ j, g i j := by
    have eq (i j) : g i j = (B (s i)+B (s j))/20+(965/10000*49/9)*((V (s i)-19/25)*(V (s j)-19/25)) := by
      unfold g B D; ring
    simp_rw [eq]
    simp only [sum_add_distrib, ← sum_div, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    nlinarith only [sq_nonneg (∑ i, (V (s i)-19/25))]
  refine le_trans (b := 2 * ∑ i, ∑ j ∈ Ioi i, g i j) (by linarith) ?_
  rw [← mul_sub,← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro i _; rw [← sum_sub_distrib]
  exact sum_le_sum fun j hj => logpair1 (hs i) (hs j) (hi.ne (mem_Ioi.mp hj).ne')

theorem logweight (hp : 40*N ≤ p) (hu : p ≤ 58*N) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    p * W s/10 ≤ (9*N*log (f s)+3*N*log (1-f s)) - (9*N*log s+3*N*log (1-s)) := by
  obtain ⟨ht,hh,hk⟩ := Tbounds hs
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  let b := 20/21*((1-s)*T s)
  have ha : 0 ≤ 1-b := by dsimp [b]; nlinarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show (221/200:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) ha hb (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,mul_zero,zero_add,
    show (1-b)*1+b*(221/200) = 1+(1-s)*T s/10 by dsimp [b]; ring] at h
  have h1 := (mul_le_mul_of_nonneg_left lpos hb).trans h
  have hx : 97/100 ≤ 1-s*T s/10 := by linarith
  have hx0 : 0 < 1-s*T s/10 := by linarith
  have h2 : -(104/1000)*(s*T s) ≤ log (1-s*T s/10) := by
    have ht' := log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [log_inv] at ht'
    have hw : (1-s*T s/10)⁻¹ ≤ 1+104/1000*(s*T s) := by
      rw [inv_le_iff_one_le_mul₀ hx0]
      nlinarith only [mul_le_mul_of_nonneg_left hx (mul_pos hs0 ht).le,mul_pos hs0 ht]
    linarith
  rw [show f s = s*(1+(1-s)*T s/10) by unfold f; ring,
    show 1-s*(1+(1-s)*T s/10) = (1-s)*(1-s*T s/10) by ring,
    log_mul hs.1.ne' (by positivity), log_mul hs1.ne' hx0.ne']
  have hp' : (40:ℝ)*N ≤ p := by exact_mod_cast hp
  have hu' : (p:ℝ) ≤ 58*N := by exact_mod_cast hu
  have hn := Nat.cast_nonneg (α:=ℝ) N
  unfold W; dsimp [b] at h1
  nlinarith only [mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonneg_left h2 hn,
    mul_le_mul_of_nonneg_right hp' (mul_pos hs0 ht).le,mul_le_mul_of_nonneg_right hu' (mul_pos hs1 ht).le,
    mul_nonneg hn (mul_pos hs1 ht).le]

theorem kernel_pos (x : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < 1-2*x*s+x^2 := by
  nlinarith [sq_nonneg (x-s),hs.1,hs.2]

theorem logkernel (x : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    log (1-2*x*f s+x^2)-log (1-2*x*s+x^2) ≤ K s/10 := by
  have hk := kernel_pos x hs
  have h0 := hs.1
  have := (Tbounds hs).1; have := sub_pos.mpr hs.2
  have hK : 0 ≤ K s := by unfold K; positivity
  have hh : -2*x*(1+s) ≤ 1-2*x*s+x^2 := by nlinarith [sq_nonneg (x+1)]
  have hd : f s-s = (1+s)*K s/10 := by unfold f K; field_simp; ring
  have ha : 1-2*x*f s+x^2 ≤ (1-2*x*s+x^2)*(1+K s/10) := by
    nlinarith only [mul_le_mul_of_nonneg_right hh hK,congrArg (fun a => x*a) hd]
  have hc := log_le_log (kernel_pos x (mem hs)) ha
  rw [log_mul hk.ne' (by positivity)] at hc
  linarith [log_le_sub_one_of_pos (show 0 < 1+K s/10 by positivity)]
end
end Astra.Cubic
#print axioms Astra.Cubic.logpair
#print axioms Astra.Cubic.logweight
#print axioms Astra.Cubic.logkernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
