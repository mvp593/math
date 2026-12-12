/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Cubic
import Submission.Astra.RadCert
namespace Astra.Rad
open Real Set Finset OAI.InternalCatalan CatalanMeasure.Parametric Astra.Cubic Band
noncomputable section
variable {p N m : ℕ}

def q (b : Band) : ℝ := (8479-(C b:ℝ))/10000
def gain : Band → ℝ | near => 256/1000 | bridge => 3322/1000 | middle => 202/100

theorem pay (b : Band) (hN : 1000 ≤ N) (hp : 2*k b*N ≤ p) (hm : p+m=58*N) (ht : (m:ℝ) ≤ 87/5*N) :
    gain b * (N:ℝ)*m ≤ (p*(q b*p)-(p:ℝ))/10 := by
  have hpn : (p:ℝ)+m = 58*N := by exact_mod_cast hm
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) ≤ N := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hp' : 2*(k b:ℝ)*N ≤ p := by exact_mod_cast hp
  cases b <;> norm_num [q,C,k,gain] at hp' ⊢ <;>
    nlinarith only [mul_le_mul_of_nonneg_right hp' h0,
      mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) p),congrArg (fun u => u*(N:ℝ)) hpn,
      mul_nonneg h0 hm0,sq_nonneg (N:ℝ),mul_le_mul_of_nonneg_left ht h0]

theorem growth {P : Parameters} (hP : Admissible P) (hN : 1000 ≤ N)
    (hb : P.b N = 9*N) (hq : P.q N = 3*N) (b : Band) (hp : 2*k b*N ≤ p) (hm : p+m=58*N) (ht : (m:ℝ) ≤ 87/5*N)
    (x s : Fin p → ℝ) (hx : ∀ i, x i ∈ Ioo (-1:ℝ) 1) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (hx0 : ∀ i, x i ≠ 0) (hxi : Function.Injective x) (hsi : Function.Injective s)
    (hsmall : q b*p ≤ ∑ i, G (s i)) :
    paramPinPrincipal P N x s * exp (gain b*N*m) ≤ paramPinPrincipal P N x (f ∘ s) := by
  have hp0 : 40*N ≤ p := by cases b <;> norm_num [k] at hp <;> omega
  have hu : p ≤ 58*N := by omega
  have hn : 0 < N := by omega
  have hs' := fun i => mem (hs i)
  have hi' := inj hs hsi
  apply (log_le_log_iff (mul_pos (paramPinPrincipal_pos hP hn x s hx hs hx0 hxi hsi) (exp_pos _))
    (paramPinPrincipal_pos hP hn x (f ∘ s) hx hs' hx0 hxi hi')).mp
  rw [log_mul (paramPinPrincipal_pos hP hn x s hx hs hx0 hxi hsi).ne' (exp_pos _).ne',log_exp,
    log_paramPinPrincipal hP hn x s hx hs hx0 hxi hsi,
    log_paramPinPrincipal hP hn x (f ∘ s) hx hs' hx0 hxi hi',hb,hq]
  have hw := sum_le_sum (s:=univ) fun i _ => logweight hp0 hu (hs i)
  have hk := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => logkernel (x i) (hs j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, sum_sub_distrib,← mul_sum,← sum_div] at hw hk
  have hd := logpair s hs hsi
  simp only [Function.comp_apply] at hd ⊢
  simp only [G,sum_sub_distrib,sum_add_distrib] at hsmall
  push_cast
  linarith only [pay b hN hp hm ht, mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) p), hw,hk,hd]
end
end Astra.Rad
#print axioms Astra.Rad.growth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
