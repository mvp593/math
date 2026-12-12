/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Growth
namespace Astra.Rad
open Real Set Finset OAI.InternalCatalan CatalanMeasure.Parametric Astra.Cubic Band
noncomputable section
variable {p N m : ℕ}

theorem pay_tiny (b : Band) (hN : 1000 ≤ N) (hp : 57*N ≤ p) (hm : p+m=58*N) :
    (gain b + 58/100) * (N:ℝ)*m ≤ (p*(q b*p)-(p:ℝ))/10 := by
  have hpn : (p:ℝ)+m = 58*N := by exact_mod_cast hm
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) ≤ N := by positivity
  have hp' : 57*(N:ℝ) ≤ p := by exact_mod_cast hp
  cases b <;> norm_num [q,C,gain] <;>
    nlinarith only [mul_le_mul_of_nonneg_right hp' h0,
      mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) p),congrArg (fun u => u*(N:ℝ)) hpn,
      sq_nonneg (N:ℝ)]

def middleCharge : ℝ := 8263/250 + 111645/10000
def pairCharge (N m : ℕ) : ℝ := 8263/250 + (if m ≤ 11*N then 125045/10000 else 122845/10000)
def farCharge : ℝ := 8263/250 + 122445/10000

theorem pay_pair (hN : 1000 ≤ N) (hp : 45*N ≤ p) (hm : m ≤ 13*N) :
    (pairCharge N m - middleCharge) * (N:ℝ)*m ≤ (p*(q bridge*p)-(p:ℝ))/10 := by
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) ≤ N := by positivity
  have hp' : 45*(N:ℝ) ≤ p := by exact_mod_cast hp
  have h1 := mul_le_mul_of_nonneg_right hp' h0
  have h2 := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) p)
  have h3 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) p)
  norm_num [q,C,pairCharge,middleCharge]
  split
  · rename_i h
    have h4 : (m:ℝ) ≤ 11*N := by exact_mod_cast h
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 h0,sq_nonneg (N:ℝ)]
  · have h4 : (m:ℝ) ≤ 13*N := by exact_mod_cast hm
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 h0,sq_nonneg (N:ℝ)]

theorem growth_bonus {P : Parameters} (hP : Admissible P) (hN : 1000 ≤ N)
    (hb : P.b N = 9*N) (hq : P.q N = 3*N) (b : Band) (hp0 : 40*N ≤ p) (hm : p+m=58*N) (r : ℝ)
    (hpay : r * (N:ℝ)*m ≤ (p*(q b*p)-(p:ℝ))/10)
    (x s : Fin p → ℝ) (hx : ∀ i, x i ∈ Ioo (-1:ℝ) 1) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (hx0 : ∀ i, x i ≠ 0) (hxi : Function.Injective x) (hsi : Function.Injective s)
    (hsmall : q b*p ≤ ∑ i, G (s i)) :
    paramPinPrincipal P N x s * exp (r*N*m) ≤ paramPinPrincipal P N x (f ∘ s) := by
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
  linarith only [hpay, mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) p), hw,hk,hd]
end
end Astra.Rad
#print axioms Astra.Rad.growth_bonus
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
