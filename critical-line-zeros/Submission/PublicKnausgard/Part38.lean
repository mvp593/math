/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part37
section Src_PairMoments_Basic
noncomputable section
open Complex Real Filter Topology FejerPrimeMoments
open scoped BigOperators ArithmeticFunction
namespace PairMoments
def kzero (w : TMA.HeightWeight) (T : ℝ) (n m : ℕ) : ℝ :=
  (if n = m then T*(w.kap1/(2*π))*Real.log (T/(2*π)) else 0) -
    T*(w.kap1/(2*π))*divisorMass (TMA.Nmax T 1) n m
theorem hermitian_two (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ (S S' : Finset ℕ), S ⊆ BHB.Krange s T → S' ⊆ BHB.Krange s T →
    ∀ a b : ℕ → ℝ, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
      (polynomial S a T 1 z * (starRingEnd ℂ) (polynomial S' b T 1 z)).re) v ∧
    |v - ∑ n ∈ S, ∑ m ∈ S', a n*b m*kzero w T n m| ≤ D*T*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2) := by
  obtain ⟨D,hD,h⟩ := absolute_gram_error hRH w (b := 1) zero_lt_one le_rfl
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h,eventual_sample w hs hs',eventually_gt_atTop (1:ℝ)] with T he hκ hT
  intro S S' hS hS' a b
  have hT₀ : 0 < T := by linarith
  have hsub : BHB.Krange s T ⊆ BHB.Krange 1 T := Finset.Icc_subset_Icc_right
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le hs'.le))
  refine ⟨_,PrimeVariance.hermitian_at_zeros hRH w hT₀ S S' a b,?_⟩
  let J := S ∪ S'
  let e (n : ℕ) : ℝ := (if n ∈ S then |a n| else 0) + (if n ∈ S' then |b n| else 0)
  let X (n m : ℕ) : ℝ := ‖(TMA.Kfull w.h T 1 - TMA.K0 w.k T 1) (TMA.lamOf T 1 n-TMA.lamOf T 1 m)‖
  have hX (n m : ℕ) : 0 ≤ X n m := norm_nonneg _
  have he0 (n : ℕ) : 0 ≤ e n := by
    dsimp only [e]; split_ifs <;> positivity
  have hea (n : ℕ) (hn : n ∈ S) : |a n| ≤ e n := by
    dsimp only [e]; rw [if_pos hn]; split_ifs <;> linarith [abs_nonneg (b n)]
  have heb (n : ℕ) (hn : n ∈ S') : |b n| ≤ e n := by
    dsimp only [e]; rw [if_pos hn]; split_ifs <;> linarith [abs_nonneg (a n)]
  have hpt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S') :
      |a n*b m*(TMA.Kfull w.h T 1 (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).re - a n*b m*kzero w T n m| ≤
        |e n*e m| * X n m := by
    have hk := sampled_real w hT zero_lt_one (Finset.mem_Icc.mp (hS hn)).1
      (Finset.mem_Icc.mp (hS' hm)).1 (hκ _ (hS hn)) (hκ _ (hS' hm))
    rw [kzero,← hk,← mul_sub,← Complex.sub_re,abs_mul]
    apply mul_le_mul _ (Complex.abs_re_le_norm _) (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((hea n hn).trans (le_abs_self _)) ((heb m hm).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have hsum : |(∑ n ∈ S, ∑ m ∈ S', a n*b m*(TMA.Kfull w.h T 1 (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).re) -
      ∑ n ∈ S, ∑ m ∈ S', a n*b m*kzero w T n m| ≤ ∑ n ∈ J, ∑ m ∈ J, |e n*e m| * X n m := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ n ∈ S, ∑ m ∈ S', |e n*e m| * X n m :=
        Finset.sum_le_sum fun n hn => (Finset.abs_sum_le_sum_abs ..).trans
          (Finset.sum_le_sum fun m hm => hpt n hn m hm)
      _ ≤ ∑ n ∈ S, ∑ m ∈ J, |e n*e m| * X n m :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun m _ _ => mul_nonneg (abs_nonneg _) (hX n m))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun n _ _ => Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hX n m))
  have hJ : J ⊆ BHB.Krange 1 T := Finset.union_subset (hS.trans hsub) (hS'.trans hsub)
  have herr := he J hJ e
  have hen : ∑ n ∈ J, e n^2 ≤ 2*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2) := by
    have hpt2 (n : ℕ) : e n^2 ≤ 2*((if n ∈ S then a n^2 else 0) + (if n ∈ S' then b n^2 else 0)) := by
      dsimp only [e]
      split_ifs <;> nlinarith [sq_abs (a n),sq_abs (b n),sq_nonneg (|a n| - |b n|)]
    apply (Finset.sum_le_sum fun n _ => hpt2 n).trans_eq
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_ite_mem,
      Finset.union_inter_cancel_left,Finset.union_inter_cancel_right]
  have hDT : 0 ≤ D*T := mul_nonneg hD hT₀.le
  calc
    _ ≤ D*T*∑ n ∈ J, e n^2 := hsum.trans herr
    _ ≤ D*T*(2*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2)) := mul_le_mul_of_nonneg_left hen hDT
    _ = _ := by ring
def pairSet (S : Finset ℕ) : Finset ℕ := (S ×ˢ S).image (fun x => x.1*x.2)
def pairCoeff (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), a x.1*a x.2
theorem pair_sum (S : Finset ℕ) (a : ℕ → ℝ) (G : ℕ → ℝ) :
    ∑ n ∈ pairSet S, pairCoeff S a n*G n = ∑ p ∈ S, ∑ q ∈ S, a p*a q*G (p*q) := by
  have h : ∀ n ∈ pairSet S, pairCoeff S a n*G n =
      ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), a x.1*a x.2*G (x.1*x.2) := by
    intro n _
    rw [pairCoeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h,Finset.sum_fiberwise_of_maps_to (t := pairSet S) (g := fun x : ℕ × ℕ => x.1*x.2)
    (fun x hx => Finset.mem_image_of_mem _ hx),Finset.sum_product]
theorem pair_sum_complex (S : Finset ℕ) (a : ℕ → ℝ) (G : ℕ → ℂ) :
    ∑ n ∈ pairSet S, (pairCoeff S a n:ℂ)*G n = ∑ p ∈ S, ∑ q ∈ S, (a p:ℂ)*a q*G (p*q) := by
  have h : ∀ n ∈ pairSet S, (pairCoeff S a n:ℂ)*G n =
      ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), (a x.1:ℂ)*a x.2*G (x.1*x.2) := by
    intro n _
    rw [pairCoeff,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2,Complex.ofReal_mul]
  rw [Finset.sum_congr rfl h,Finset.sum_fiberwise_of_maps_to (t := pairSet S) (g := fun x : ℕ × ℕ => x.1*x.2)
    (fun x hx => Finset.mem_image_of_mem _ hx),Finset.sum_product]
theorem pair_double (S S' : Finset ℕ) (a c : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ S', pairCoeff S a n*c m*F n m =
      ∑ p ∈ S, ∑ q ∈ S, a p*a q*∑ m ∈ S', c m*F (p*q) m := by
  rw [← pair_sum S a (fun n => ∑ m ∈ S', c m*F n m)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring
theorem pair_quad (S : Finset ℕ) (a : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ pairSet S, pairCoeff S a n*pairCoeff S a m*F n m =
      ∑ p ∈ S, ∑ q ∈ S, a p*a q*∑ r ∈ S, ∑ t ∈ S, a r*a t*F (p*q) (r*t) := by
  rw [pair_double]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [pair_sum S a (fun m => F (p*q) m)]
theorem phase_mul {T : ℝ} (z : ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    TMA.phase T 1 z (TMA.lamOf T 1 (n*m)) =
      TMA.phase T 1 z (TMA.lamOf T 1 n)*TMA.phase T 1 z (TMA.lamOf T 1 m) := by
  unfold TMA.phase TMA.lamOf
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem pair_polynomial (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℝ) (T : ℝ) (z : ℂ) :
    polynomial (pairSet S) (pairCoeff S a) T 1 z = (polynomial S a T 1 z)^2 := by
  unfold polynomial
  rw [pair_sum_complex,sq,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [phase_mul z (hS p hp) (hS q hq)]
  ring
theorem omega_semi {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ArithmeticFunction.cardFactors (p*q) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]
theorem semi_eq_iff {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p*q = r*t ↔ (r = p ∧ t = q) ∨ (r = q ∧ t = p) := by
  constructor
  · intro h
    have hdvd : r ∣ p*q := ⟨t,h⟩
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with hd | hd
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
      subst he
      exact Or.inl ⟨rfl,(Nat.eq_of_mul_eq_mul_left hr.pos h).symm⟩
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
      subst he
      exact Or.inr ⟨rfl,(Nat.eq_of_mul_eq_mul_left hr.pos (by rw [← h,mul_comm])).symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact mul_comm _ _
theorem semi_ne_mul {p q r t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hk : 2 ≤ k) : p*q ≠ r*t*k := by
  intro h
  have h₁ := omega_semi hp hq
  rw [h,ArithmeticFunction.cardFactors_mul (Nat.mul_ne_zero hr.ne_zero ht.ne_zero) (by omega),
    omega_semi hr ht] at h₁
  have h₂ := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < k by omega)
  omega
def rest (S' : Finset ℕ) (c : ℕ → ℝ) (K n : ℕ) : ℝ :=
  ∑ m ∈ S', c m*∑ k ∈ Finset.Icc 2 K, TMA.lamCoeff k*(if m = n*k then (1:ℝ) else 0)
end PairMoments
end
end Src_PairMoments_Basic
section Src_MultiplicityProbe
noncomputable section
open Filter
open scoped BigOperators Real
namespace MultiplicityProbe
abbrev theta : ℝ := 499/1000
abbrev width : ℝ := 99/100
abbrev slope : ℝ := 43/100
abbrev scale : ℝ := 5/12
def detector (T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * BHB.Bmol theta T s / (Real.log T : ℂ)
def probeThrough (b T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange b T,
    (((ArithmeticFunction.vonMangoldt n / Real.log T) *
      (1-Real.log n/(width*Real.log T))/width : ℝ) : ℂ) * (n : ℂ)^(-s)
abbrev probe := probeThrough width
abbrev shortProbe := probeThrough (7/10)
def tail (T : ℝ) (s : ℂ) : ℂ := probe T s - shortProbe T s
def sq (z : ℂ) : ℝ := z.re^2+z.im^2
open Zeta23 in
abbrev count (T : ℝ) : ℝ := Zeta23.Ncount T (2*T)
abbrev lam : ℝ := 143/1000
abbrev ma : ℝ := 9493/12000
namespace Reflected
abbrev c : ℝ := 1219/2500
abbrev d : ℝ := 11/50
abbrev a : ℝ := 429/1000
abbrev h : ℝ := 999/1000
def value (z w : ℂ) : ℝ := 1-(c-2*d*w.re-a*z.re)^2-(-2*d*w.im-a*z.im)^2
end Reflected
namespace PrimePair
abbrev center : ℝ := 59/50
abbrev arch : ℝ := 100/99+1/100000
abbrev coeff : ℝ := 1/(2*(2-center)^2)
def value (w : ℂ) : ℝ := 1-coeff*(arch-2*w.re-center)^2
abbrev Bin := Fin 12
def upper : Bin → ℚ :=
  ![7696339,7354570,6937915,6451720,5900500,5288140,
    4618050,3893318,3116915,2292210,1425221,549888]
def ratio (k : Bin) : ℚ := upper (Fin.rev k)/upper k
def step (k : Bin) : ℚ := ratio k -
  if k.val=0 then 0 else ratio ⟨k.val-1,by omega⟩
def pairWeight (i j : Bin) : ℚ :=
  1 - ∑ k : Bin, if k ≤ i ∧ j ≤ Fin.rev k then step k*ratio j else 0
theorem pairWeight_eq (i j : Bin) : pairWeight i j =
    if 11 ≤ i.val+j.val then 0 else 1-ratio i*ratio j := by
  revert i j
  decide +kernel
theorem support (i j : Bin) (hc : pairWeight i j ≠ 0) :
    (9*((i.val:ℚ)+11)/200)+(9*((j.val:ℚ)+11)/200) ≤ 36/25 := by
  have hh : ¬ 11 ≤ i.val+j.val := by
    intro h
    exact hc (by rw [pairWeight_eq, if_pos h])
  have hs : (i.val:ℚ)+(j.val:ℚ) ≤ 10 := by exact_mod_cast (show i.val+j.val ≤ 10 by omega)
  linarith
end PrimePair
end MultiplicityProbe
end
end Src_MultiplicityProbe
section Src_ShortProbe
noncomputable section
open Filter MultiplicityProbe
open scoped BigOperators
namespace ShortProbe
def band (u v T : ℝ) (z : ℂ) : ℂ := probeThrough v T z-probeThrough u T z
def Dyadic (κ : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
  (κ-ε)*(Zeta23.Ncount T (2*T):ℝ) ≤ Zeta23.N0star T (2*T)
def Cumulative (κ : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
  (κ-ε)*(Zeta23.Ncount 0 T:ℝ) ≤ Zeta23.N0star 0 T
theorem intervals {κ : ℝ} (h : ∀ᶠ T in atTop, κ*count T ≤ (Zeta23.N0star T (2*T):ℝ)) :
    Dyadic κ ∧ Cumulative κ := by
  have hd : Dyadic κ := by
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [h] with T hT
    change (κ-ε)*count T ≤ _
    linarith only [hT,mul_nonneg hε.le (show 0 ≤ count T from Nat.cast_nonneg _)]
  exact ⟨hd,Zeta23.cumulative_of_dyadic Zeta23.zetaSeam Zeta23.riemannVonMangoldt_zeta
    (fun _ _ _ => Zeta23.N0star_add' Zeta23.zetaSeam) hd⟩
namespace RealResidual
def value (a w : ℂ) : ℂ :=
  ⟨0.44238-0.530*w.re-0.398*a.re, -0.530*w.im-0.398*a.im⟩
abbrev lengthExponent : ℝ := 4999999/10000000
def mollified (T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s / (Real.log T : ℂ) * ∑ k ∈ BHB.Krange lengthExponent T,
    let y := BHB.ymol lengthExponent T
    let v := Real.log (y/k)/Real.log y
    (((ArithmeticFunction.moebius k : ℝ)*(1.78*v-0.78*v^2) : ℝ) : ℂ) * (k:ℂ)^(-s)
def shortPrimes (T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ (BHB.Krange lengthExponent T).filter Nat.Prime,
    let x := Real.log k/Real.log T
    ((x*(1-x/5-9*x^2/20) : ℝ) : ℂ)*(k:ℂ)^(-s)
def centerU : ℝ := -lengthExponent^2/2+lengthExponent^3/15+9*lengthExponent^4/80
def centerY : ℝ :=
  0.44238+0.530*0.999/6-0.398*(1/2+lengthExponent*(1/2+0.78/6))
end RealResidual
end ShortProbe
end
end Src_ShortProbe
section Src_ReflectedVariance
noncomputable section
open Complex Real Filter Topology MeasureTheory MultiplicityProbe FejerPrimeMoments ShortProbe
open scoped BigOperators
namespace ShortProbe
namespace RealResidual
def shortSet (T : ℝ) := (BHB.Krange lengthExponent T).filter Nat.Prime
def shortWeight (x : ℝ) := x*(1-x/5-9*x^2/20)
def shortCoeff (T : ℝ) (n : ℕ) :=
  shortWeight (Real.log n/Real.log T)*(Real.sqrt n)⁻¹
def profile (x : ℝ) := 1-x/5-9*x^2/20
def energyU : ℝ :=
  let t := lengthExponent
  t^2/2-2*t^3/15-(43/50)*t^4/4+(9/50)*t^5/5+(81/400)*t^6/6
theorem short_indices (T : ℝ) :
    shortSet T = (indices (T^lengthExponent)).filter Nat.Prime := by
  ext n
  simp only [shortSet,Finset.mem_filter,indices,BHB.Krange,BHB.ymol,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,h⟩,hp⟩; exact ⟨⟨hp.two_le,h⟩,hp⟩
  · rintro ⟨⟨_,h⟩,hp⟩; exact ⟨⟨hp.one_le,h⟩,hp⟩
theorem profile_bounds {x : ℝ} (hx : x ∈ Set.Icc 0 lengthExponent) :
    profile x ∈ Set.Icc 0 1 := by
  have hx₀ := hx.1
  have hx₁ : x ≤ 1 := hx.2.trans (by norm_num [lengthExponent])
  have hu : x^2 ≤ 1 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
  unfold profile
  constructor <;> nlinarith [sq_nonneg x]
theorem short_coeff_limits :
    Tendsto (fun T => (∑ n ∈ shortSet T, shortCoeff T n*TMA.lamCoeff n)/Real.log T) atTop (𝓝 (-centerU)) ∧
    Tendsto (fun T => ∑ n ∈ shortSet T, shortCoeff T n^2) atTop (𝓝 energyU) := by
  have hprofile : ContDiff ℝ 1 profile := by unfold profile; fun_prop
  have hlo := PrimeVariance.prime_diagonal_limit profile hprofile (r := lengthExponent)
    (by norm_num [lengthExponent]) zero_le_one (fun x hx => by
      rw [abs_of_nonneg (profile_bounds hx).1]; exact (profile_bounds hx).2)
  have hhi := PrimeVariance.prime_diagonal_limit (fun x => profile x^2) (hprofile.pow 2)
    (r := lengthExponent) (by norm_num [lengthExponent]) zero_le_one (fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (pow_le_pow_left₀ (profile_bounds hx).1
        (profile_bounds hx).2 2).trans_eq (one_pow _))
  have hI : (∫ x in (0:ℝ)..lengthExponent, x*profile x) = -centerU := by
    let F := fun x : ℝ => x^2/2-x^3/15-9*x^4/80
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := lengthExponent) (f := F)
      (f' := fun x => x*profile x) (fun x _ => by
        convert! ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 15)).sub
          (((hasDerivAt_pow 4 x).const_mul 9).div_const 80)) using 1
        dsimp [F,profile]
        ring)
      ((continuous_id.mul hprofile.continuous).intervalIntegrable ..)
    rw [h]; dsimp [F,centerU]; ring
  have hJ : (∫ x in (0:ℝ)..lengthExponent, x*profile x^2) = energyU := by
    let F := fun x : ℝ => x^2/2-2*x^3/15-(43/50)*x^4/4+(9/50)*x^5/5+(81/400)*x^6/6
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := lengthExponent) (f := F)
      (f' := fun x => x*profile x^2) (fun x _ => by
        convert! ((((((hasDerivAt_pow 2 x).div_const 2).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 15)).sub
          (((hasDerivAt_pow 4 x).const_mul (43/50)).div_const 4)).add
          (((hasDerivAt_pow 5 x).const_mul (9/50)).div_const 5)).add
          (((hasDerivAt_pow 6 x).const_mul (81/400)).div_const 6)) using 1
        dsimp [F,profile]
        ring)
      ((continuous_id.mul (hprofile.continuous.pow 2)).intervalIntegrable ..)
    simpa [energyU,F] using h
  rw [hI] at hlo
  rw [hJ] at hhi
  have ham (T : ℝ) {n : ℕ} (hp : n.Prime) :
      shortCoeff T n=TMA.lamCoeff n*profile (Real.log n/Real.log T)/Real.log T := by
    simp only [shortCoeff,shortWeight,profile,TMA.lamCoeff,ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  have hs (n : ℕ) : TMA.lamCoeff n^2=ArithmeticFunction.vonMangoldt n^2/n := by
    simp [TMA.lamCoeff,div_pow,Real.sq_sqrt]
  constructor
  · apply hlo.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [← short_indices,Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2
    rw [ham T hp,← hs]
    ring
  · apply hhi.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [← short_indices,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2
    rw [ham T hp,← hs]
    ring
theorem short_on_line {T : ℝ} (hT : 1 < T) {z : ℂ} (hz : z.re=1/2) :
    (starRingEnd ℂ) (shortPrimes T z) = polynomial (shortSet T) (shortCoeff T) T 1 z := by
  unfold shortPrimes polynomial shortSet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnp := (Finset.mem_filter.mp hn).2.pos
  rw [FejerMultiplicity.on_line_power hz hnp,map_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,← Complex.exp_conj]
  have hp : TMA.phase T 1 z (TMA.lamOf T 1 n) =
      Complex.exp ((starRingEnd ℂ) (-I*(z.im:ℂ)*(Real.log n:ℂ))) := by
    unfold TMA.phase TMA.lamOf
    congr 1
    simp only [map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
    push_cast
    field_simp [(Real.log_pos hT).ne']
  rw [hp,← mul_assoc]
  congr 1
  simp only [shortCoeff,shortWeight,Complex.ofReal_mul]
end RealResidual
end ShortProbe
end
end Src_ReflectedVariance
section Src_ReflectedPrincipal
noncomputable section
open Real MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace ReflectedPrincipal
def below (x : ℝ) := Finset.Ioc 0 ⌊x⌋₊
def partialSum (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ below x, f n
theorem mem_below {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ below x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  simp only [below,Finset.mem_Ioc,Nat.le_floor_iff hx]
theorem extend {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hzx : z ≤ x) (u : ℕ → ℝ) :
    (∑ n ∈ below z, u n) = ∑ n ∈ below x, if (n:ℝ) ≤ z then u n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter,mem_below hx,mem_below hz]
  exact ⟨fun h => ⟨⟨h.1,h.2.trans hzx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
theorem row (f g : ℕ → ℝ) {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hzx : z ≤ x) :
    (∑ d ∈ below z, f d*partialSum g (x/d)) =
      ∑ d ∈ below x, ∑ m ∈ below x,
        if (d:ℝ) ≤ z ∧ (d:ℝ)*m ≤ x then f d*g m else 0 := by
  rw [extend hx.le hz hzx]
  apply Finset.sum_congr rfl
  intro d hd
  have hn := ((mem_below hx.le).mp hd).1
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hn
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hn
  by_cases hdz : (d:ℝ) ≤ z
  · simp only [hdz,true_and,partialSum,if_true]
    rw [extend hx.le (div_nonneg hx.le hdpos.le) (div_le_self hx.le hd1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : (m:ℝ) ≤ x/d
    · have ht : (d:ℝ)*m ≤ x := by simpa only [mul_comm] using (le_div_iff₀ hdpos).mp h
      simp [h,ht]
    · have ht : ¬(d:ℝ)*m ≤ x := by simpa only [le_div_iff₀ hdpos,mul_comm (m:ℝ) d] using h
      simp [h,ht]
  · simp [hdz]
theorem hyperbola (f g : ArithmeticFunction ℝ) {x z : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
    partialSum (fun n => (f*g : ArithmeticFunction ℝ) n) x = (∑ d ∈ below z, f d*partialSum g (x/d)) +
      ∑ m ∈ below (x/z), g m*(partialSum f (x/m)-partialSum f z) := by
  have hx : 0 < x := by linarith
  have hzpos : 0 < z := by linarith
  have hY := div_nonneg hx.le hzpos.le
  have hYx := div_le_self hx.le hz
  have hall : partialSum (fun n => (f*g : ArithmeticFunction ℝ) n) x = ∑ d ∈ below x, ∑ m ∈ below x,
      if (d:ℝ)*m ≤ x then f d*g m else 0 := by
    unfold partialSum below
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    simp only [Nat.le_floor_iff hx.le,Nat.cast_mul]
  rw [hall,row f g hx hzpos.le hzx]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [row g f hx hY hYx]
  have hrect (m : ℕ) : g m*partialSum f z =
      ∑ d ∈ below x, if (d:ℝ) ≤ z then g m*f d else 0 := by
    rw [partialSum,extend hx.le hzpos.le hzx,Finset.mul_sum]
    simp_rw [mul_ite,mul_zero]
  have hrectangle : (∑ m ∈ below (x/z), g m*partialSum f z) =
      ∑ m ∈ below x, ∑ d ∈ below x, if (m:ℝ) ≤ x/z ∧ (d:ℝ) ≤ z then g m*f d else 0 := by
    rw [extend hx.le hY hYx]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : (m:ℝ) ≤ x/z <;> simp [hm,hrect]
  rw [hrectangle]
  rw [Finset.sum_comm (s:=below x) (t:=below x) (f:=fun m d =>
    if (m:ℝ) ≤ x/z ∧ (m:ℝ)*d ≤ x then g m*f d else 0)]
  rw [Finset.sum_comm (s:=below x) (t:=below x) (f:=fun m d =>
    if (m:ℝ) ≤ x/z ∧ (d:ℝ) ≤ z then g m*f d else 0)]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast ((mem_below hx.le).mp hd).1
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast ((mem_below hx.le).mp hm).1
  simp only [mul_comm (g m) (f d),mul_comm (m:ℝ) d,le_div_iff₀ hzpos]
  by_cases hd' : (d:ℝ) ≤ z <;> by_cases hm' : (m:ℝ)*z ≤ x
  · have hdm : (d:ℝ)*m ≤ x := (mul_comm (d:ℝ) m) ▸ (mul_le_mul_of_nonneg_left hd' hmpos.le).trans hm'
    simp [hd',hm',hdm]
  · simp [hd',hm']
  · simp [hd',hm']
  · have hdm : ¬(d:ℝ)*m ≤ x := by nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hd')) hmpos]
    simp [hd',hm',hdm]
def logPrim (x : ℝ) := x*Real.log x-x
theorem logPrim_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)*Real.log a ≤ logPrim b-logPrim a ∧ logPrim b-logPrim a ≤ (b-a)*Real.log b := by
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [Real.log_div ha.ne' hb.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hb.ne',mul_one] at hu
  rw [Real.log_div hb.ne' ha.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at hl
  unfold logPrim
  constructor <;> linarith only [hl,hu]
theorem log_nat_sum (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim n-1 ∧
    (∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim n-1 ≤ Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [logPrim]
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h := logPrim_increment hn' (show 0 < (n:ℝ)+1 by positivity)
    rw [Finset.sum_Ioc_succ_top (by omega : 0≤n),Nat.cast_succ]
    constructor <;> linarith only [h.1,h.2,ih.1,ih.2]
theorem log_sum {x : ℝ} (hx : 1 ≤ x) :
    |partialSum (fun n => Real.log n) x-(x*Real.log x-x)| ≤ 1+Real.log x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have h := log_nat_sum n hn
  have hd := logPrim_increment hn₀ (show 0 < x by linarith)
  have hlx := Real.log_nonneg hx
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  change |(∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim x| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [h.1,h.2,hd.1,hd.2,Real.log_le_log hn₀ hnx,
    mul_nonneg (sub_nonneg.mpr hnx) hln,mul_nonneg (sub_nonneg.mpr hxn.le) hlx]
theorem count_below {x : ℝ} (hx : 0 ≤ x) : ((below x).card:ℝ) ≤ x := by
  simpa [below] using Nat.floor_le hx
def mob (n : ℕ) : ℝ := μ n
theorem mob_moment {C : ℝ} (hC : BHB.MT.MobiusHyp C) {x z : ℝ}
    (hz : 1 ≤ z) (hzx : z ≤ x) :
    |(∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))-1| ≤
       C*z^(-(1/32):ℝ)*(1025+Real.log x) := by
  have hi : Finset.Icc 1 ⌊z⌋₊ = below z := Finset.Icc_succ_left_eq_Ioc ..
  have hc := hC.2 1 le_rfl z hz
  have he := BHB.MT.MO.mobius_moment_explicit hC (d:=1) le_rfl hz
    (G:=id) contDiff_id (B:=0) (by simp)
  simp only [BHB.mobiusF_one,mul_one,Nat.totient_one,Nat.cast_one,div_one,
    add_zero,id_eq,Nat.coprime_one_right_eq_true,
    Finset.filter_true,hi] at he
  simp only [BHB.mobiusF_one,mul_one] at hc
  have hM : BHB.MT.Mcop 1 z = ∑ d ∈ below z, mob d/d := by simp [BHB.MT.Mcop,mob,hi]
  let E := (∑ d ∈ below z, mob d/d*Real.log d)-(-1+Real.log z*BHB.MT.Mcop 1 z)
  have hE : |E| ≤ 1024*C*z^(-(1/32):ℝ) := by simpa [E,mob] using he
  have hmain : (∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))-1 =
      (Real.log x-1-Real.log z)*BHB.MT.Mcop 1 z-E := by
    dsimp [E]; rw [hM]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  have hlog := Real.log_nonneg hz
  have hlogx := Real.log_le_log (by linarith : 0 < z) hzx
  have ha : |Real.log x-1-Real.log z| ≤ 1+Real.log x := by rw [abs_le]; constructor <;> linarith
  rw [hmain]
  apply (abs_sub ..).trans
  rw [abs_mul]
  calc
    _ ≤ (1+Real.log x)*(C*z^(-(1/32):ℝ))+1024*C*z^(-(1/32):ℝ) :=
      add_le_add (mul_le_mul ha hc (abs_nonneg _) (by linarith)) hE
    _ = _ := by ring
theorem mob_head {x z : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
    |(∑ d ∈ below z, mob d*partialSum (fun i => Real.log i) (x/d)) -
      x*(∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))| ≤ z*(1+Real.log x) := by
  have hx := hz.trans hzx
  have hxpos : 0 < x := by linarith
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ below z, (1+Real.log x) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd₀,hdz⟩ := (mem_below (by linarith : 0 ≤ z)).mp hd
      have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd₀
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd₀
      have he := log_sum ((one_le_div hdpos).mpr (hdz.trans hzx))
      have hm : |mob d| ≤ 1 := by unfold mob; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
      have hlog := Real.log_le_log (div_pos hxpos hdpos) (div_le_self hxpos.le hd1)
      have hid : mob d*partialSum (fun i => Real.log i) (x/d)-
          x*(mob d/d*(Real.log x-1-Real.log d)) =
          mob d*(partialSum (fun i => Real.log i) (x/d)-(x/d*Real.log (x/d)-x/d)) := by
        rw [Real.log_div hxpos.ne' hdpos.ne']; ring
      rw [hid,abs_mul]
      simpa only [one_mul] using mul_le_mul hm (he.trans (by linarith : 1+Real.log (x/d) ≤ 1+Real.log x))
        (abs_nonneg _) zero_le_one
    _ = ((below z).card:ℝ)*(1+Real.log x) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (by linarith)) (by linarith [Real.log_nonneg hx])
theorem mob_tail {C x z : ℝ} (hC : 0 < C)
    (hM : ∀ u : ℝ, 1 ≤ u → |partialSum mob u| ≤ C*u^(1-1/32:ℝ))
    (hz : 1 ≤ z) (hzx : z ≤ x) :
    |∑ m ∈ below (x/z), Real.log m*(partialSum mob (x/m)-partialSum mob z)| ≤
      (x/z)*(Real.log x*(2*C*x^(1-1/32:ℝ))) := by
  have hx := hz.trans hzx
  have hxpos : 0 < x := by linarith
  have hzpos : 0 < z := by linarith
  have hpow {u : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) :
      |partialSum mob u| ≤ C*x^(1-1/32:ℝ) := (hM u hu).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hux (by norm_num)) hC.le)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _m ∈ below (x/z), Real.log x*(2*C*x^(1-1/32:ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm₀,hmx⟩ := (mem_below (div_nonneg hxpos.le hzpos.le)).mp hm
      have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm₀
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm₀
      have hmle := hmx.trans (div_le_self hxpos.le hz)
      have ht := hpow ((one_le_div hmpos).mpr hmle) (div_le_self hxpos.le hm1)
      have hs := hpow hz hzx
      rw [abs_mul,abs_of_nonneg (Real.log_nonneg hm1)]
      exact mul_le_mul (Real.log_le_log hmpos hmle)
        ((abs_sub ..).trans (by linarith only [ht,hs])) (abs_nonneg _) (Real.log_nonneg hx)
    _ = ((below (x/z)).card:ℝ)*(Real.log x*(2*C*x^(1-1/32:ℝ))) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (div_nonneg hxpos.le hzpos.le))
      (by positivity [Real.log_nonneg hx])
theorem psi_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum ArithmeticFunction.vonMangoldt x-x| ≤ K*x^(63/64:ℝ)*(1+Real.log x) := by
  obtain ⟨C,hC,hM,_,hM₁⟩ := BHB.mobius_bounds_of_RH hRH
  have hyp : BHB.MT.MobiusHyp C := ⟨hC,hM₁⟩
  have hs (u : ℝ) (hu : 1 ≤ u) : |partialSum mob u| ≤ C*u^(1-1/32:ℝ) := by
    simpa only [partialSum,mob,below,← show Finset.Icc 1 ⌊u⌋₊=Finset.Ioc 0 ⌊u⌋₊ from
      Finset.Icc_succ_left_eq_Ioc ..] using hM u hu
  refine ⟨1+1027*C,by positivity,?_⟩
  intro x hx
  let z := x^(63/64:ℝ)
  have hxpos : 0 < x := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hzx : z ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show (63/64:ℝ) ≤ 1 by norm_num)
  let V := ∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d)
  let H := ∑ d ∈ below z, mob d*partialSum (fun n => Real.log n) (x/d)
  let R := ∑ m ∈ below (x/z), Real.log m*(partialSum mob (x/m)-partialSum mob z)
  have he : partialSum ArithmeticFunction.vonMangoldt x = H+R := by
    have h := hyperbola (μ : ArithmeticFunction ℝ) ArithmeticFunction.log hz hzx
    simpa only [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,H,R,partialSum,mob,
      ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply] using h
  have ht := mob_tail hC hs hz hzx
  change |R| ≤ _ at ht
  have hh := mob_head hz hzx
  change |H-x*V| ≤ _ at hh
  have hm := mob_moment hyp hz hzx
  change |V-1| ≤ _ at hm
  have he₁ : x*z^(-(1/32):ℝ) ≤ z := by
    dsimp [z]; rw [← Real.rpow_mul hxpos.le]
    calc
      x*x^((63/64:ℝ)*(-(1/32))) = x^(1+(63/64:ℝ)*(-(1/32))) := by
        rw [Real.rpow_add hxpos,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he₂ : x/z*x^(1-1/32:ℝ)=z := by
    dsimp [z]
    rw [div_mul_eq_mul_div,div_eq_iff (Real.rpow_pos_of_pos hxpos _).ne',← Real.rpow_add hxpos]
    calc
      x*x^(1-1/32:ℝ) = x^(1+(1-1/32):ℝ) := by rw [Real.rpow_add hxpos,Real.rpow_one]
      _ = _ := by norm_num
  have hlog := Real.log_nonneg hx
  rw [he,show H+R-x=(H-x*V)+x*(V-1)+R by ring]
  have hxm : |x*(V-1)| ≤ x*(C*z^(-(1/32):ℝ)*(1025+Real.log x)) := by
    rw [abs_mul,abs_of_pos hxpos]
    exact mul_le_mul_of_nonneg_left hm hxpos.le
  apply ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hh hxm)) ht)).trans
  change _ ≤ (1+1027*C)*z*(1+Real.log x)
  have hb := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ C*(1025+Real.log x) by positivity)
  have hc := congrArg (fun t => t*(2*C*Real.log x)) he₂
  nlinarith only [hb,hc,mul_nonneg (mul_nonneg hC.le (by linarith : 0 ≤ z)) hlog,
    mul_nonneg hC.le (by linarith : 0 ≤ z)]
theorem prefix_Icc (f : ℕ → ℝ) (h₀ : f 0 = 0) (x : ℝ) :
    ∑ i ∈ Finset.Icc 0 ⌊x⌋₊, f i = partialSum f x := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,h₀,zero_add]
  rfl
theorem partial_summation (f : ℕ → ℝ) (hf : f 0 = 0) {w w' : ℝ → ℝ} {x : ℝ}
    (hx : 1 ≤ x) (hd : ∀ u ∈ Set.Icc 1 x, HasDerivAt w (w' u) u)
    (hw : ContinuousOn w' (Set.Icc 1 x)) :
    partialSum (fun n => w n*f n) x = w x*partialSum f x -
      ∫ u in (1:ℝ)..x, w' u*partialSum f u := by
  have hi : IntegrableOn (deriv w) (Set.Icc 1 x) := hw.integrableOn_Icc.congr_fun
    (fun u hu => (hd u hu).deriv.symm) measurableSet_Icc
  have he := sum_mul_eq_sub_integral_mul₀ f hf x (fun u hu => (hd u hu).differentiableAt) hi
  rw [← prefix_Icc (fun n => w n*f n) (by simp [hf]),he,prefix_Icc f hf,
    intervalIntegral.integral_of_le hx]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
    rw [(hd u ⟨hu.1.le,hu.2⟩).deriv,prefix_Icc f hf]
def weightedMangoldt (n : ℕ) : ℝ := Real.log n * ArithmeticFunction.vonMangoldt n
theorem weighted_mangoldt_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum weightedMangoldt x - (x*Real.log x-x)| ≤ C*x^(127/128:ℝ) := by
  obtain ⟨K,hK,hψ⟩ := psi_of_RH hRH
  refine ⟨1+2*K*257^2,by positivity,?_⟩
  intro x hx
  let S := partialSum ArithmeticFunction.vonMangoldt
  let D := K*x^(63/64:ℝ)*(1+Real.log x)
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hD : ∀ u ∈ Set.Icc 1 x, |S u-u| ≤ D := by
    intro u hu
    apply (hψ u hu.1).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by norm_num)) hK.le
    · linarith [Real.log_le_log (by linarith [hu.1]) hu.2]
    · linarith [Real.log_nonneg hu.1]
    · positivity
  have hi : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
    continuousOn_inv₀.mono fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
  have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  have hs := partial_summation _ h0 hx
    (fun u hu => Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne') hi
  change partialSum weightedMangoldt x = Real.log x*S x - ∫ u in (1:ℝ)..x, u⁻¹*S u at hs
  have hsi : IntervalIntegrable (fun u : ℝ => u⁻¹*S u) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have h := integrableOn_mul_sum_Icc ArithmeticFunction.vonMangoldt (m:=0) zero_le_one hi.integrableOn_Icc
    simpa only [prefix_Icc _ h0,S] using h
  have he : (∫ u in (1:ℝ)..x, u⁻¹*(S u-u)) = (∫ u in (1:ℝ)..x, u⁻¹*S u)-(x-1) := by
    rw [← show (∫ _u in (1:ℝ)..x, (1:ℝ))=x-1 by simp,
      ← intervalIntegral.integral_sub hsi intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    dsimp only
    rw [mul_sub,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one hu.1).ne']
  have hI : |∫ u in (1:ℝ)..x, u⁻¹*(S u-u)| ≤ D*Real.log x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le («μ»:=volume)
      (f:=fun u : ℝ => u⁻¹*(S u-u)) (g:=fun u : ℝ => D*u⁻¹) hx
      (Filter.Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one hu.1)),mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD u ⟨hu.1.le,hu.2⟩) (by positivity [lt_trans zero_lt_one hu.1]))
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx |>.mpr (continuousOn_const.mul hi).integrableOn_Icc)
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one hxpos,
      div_one] using h
  have h₁ : |Real.log x*(S x-x)| ≤ Real.log x*D := by
    rw [abs_mul,abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left (hD x ⟨hx,le_rfl⟩) hlog
  let J := ∫ u in (1:ℝ)..x, u⁻¹*(S u-u)
  have hid : partialSum weightedMangoldt x - (x*Real.log x-x) = 1+Real.log x*(S x-x)-J := by
    dsimp [J]; rw [hs,he]; ring
  rw [hid]
  apply ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (le_of_eq abs_one) h₁)) hI)).trans
  have hε := Real.log_le_rpow_div hxpos.le (show (0:ℝ)<1/256 by norm_num)
  let V := x^(1/256:ℝ)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hv : 1+Real.log x ≤ 257*V := by dsimp [V] at *; linarith
  have hv₂ := mul_self_le_mul_self (by linarith : 0 ≤ 1+Real.log x) hv
  have hp : x^(63/64:ℝ)*(V*V)=x^(127/128:ℝ) := by
    dsimp [V]; rw [← Real.rpow_add hxpos,← Real.rpow_add hxpos]; norm_num
  have hlarge : 1 ≤ x^(127/128:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hv₂ (show 0 ≤ K*x^(63/64:ℝ) by positivity)
  have ht := congrArg (fun y => K*y) hp
  dsimp [D]
  nlinarith only [hb,ht,hlarge,mul_nonneg (show 0 ≤ K*x^(63/64:ℝ) by positivity)
    (show 0 ≤ 1+Real.log x by linarith)]
theorem measurable_partialSum (f : ℕ → ℝ) : Measurable (partialSum f) :=
  (measurable_of_countable (f:=fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N, f n)).comp Nat.measurable_floor
theorem harmonic_transfer {f : ℕ → ℝ} (hf : f 0 = 0) {a b K δ : ℝ}
    (hδ : 0 < δ)
    (hS : ∀ u : ℝ, 1 ≤ u → |partialSum f u-u*(a*Real.log u+b)| ≤ K*u^(1-δ)) :
    ∃ c : ℝ, ∀ x : ℝ, 1 ≤ x →
      |partialSum (fun n => f n/n) x -
        (a/2*(Real.log x)^2+(a+b)*Real.log x+c)| ≤ (K+K/δ)*x^(-δ) := by
  let E := fun u : ℝ => partialSum f u-u*(a*Real.log u+b)
  let R := fun u : ℝ => E u/u^2
  have hR : Measurable R := by
    dsimp [R,E]
    exact ((measurable_partialSum f).sub (measurable_id.mul
      ((measurable_const.mul Real.measurable_log).add measurable_const))).div (measurable_id.pow_const 2)
  have hbound (u : ℝ) (hu : 1 ≤ u) : |R u| ≤ K*u^(-δ-1) := by
    have hu₀ : 0 < u := by linarith
    have he : u^(1-δ) / u^2 = u^(-δ-1) := by
      rw [← Real.rpow_natCast u 2,← Real.rpow_sub hu₀]; congr 1; push_cast; ring
    dsimp [R]
    rw [abs_div,abs_of_pos (pow_pos hu₀ _),← he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hS u hu) (sq_nonneg u)
  have hneg : -δ-1 < -1 := by linarith
  have hi : IntegrableOn R (Set.Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hneg zero_lt_one).const_mul K)
      hR.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with u hu
    exact (Real.norm_eq_abs _).le.trans (hbound u hu.le)
  refine ⟨b+∫ u in Set.Ioi 1, R u,?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have ht : |∫ u in Set.Ioi x, R u| ≤ K/δ*x^(-δ) := by
    have h := MeasureTheory.norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt hneg hx₀).const_mul K)
      (f:=R) (by
        filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=x))] with u hu
        exact (Real.norm_eq_abs _).le.trans (hbound u (hx.trans hu.le)))
    rw [Real.norm_eq_abs,integral_const_mul,integral_Ioi_rpow_of_lt hneg hx₀,
      show -δ-1+1= -δ by ring] at h
    convert h using 1; ring
  have hE : |E x/x| ≤ K*x^(-δ) := by
    rw [abs_div,abs_of_pos hx₀]
    calc
      |E x|/x ≤ (K*x^(1-δ))/x := div_le_div_of_nonneg_right (hS x hx) hx₀.le
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub_one hx₀.ne']; congr 2; ring
  let P := fun u : ℝ => (a/2)*(Real.log u)^2+b*Real.log u
  let Q := fun u : ℝ => (a*Real.log u+b)/u
  have hcont : ContinuousOn Q (Set.Icc 1 x) := by
    have hn : ∀ u ∈ Set.Icc 1 x, u ≠ 0 := fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
    exact ((continuousOn_const.mul (Real.continuousOn_log.mono hn)).add continuousOn_const).div continuousOn_id hn
  have hQint : IntervalIntegrable Q volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont.integrableOn_Icc
  have hQ : (∫ u in (1:ℝ)..x, Q u) = P x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (f':=Q) (a:=1) (b:=x)
      (fun u hu => by
        rw [Set.uIcc_of_le hx] at hu
        have hL := Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne'
        exact (((hL.pow 2).const_mul (a/2)).add (hL.const_mul b)).congr_deriv (by dsimp [Q]; ring)) hQint
    simpa [P] using h
  have hRint : IntervalIntegrable R volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hparts := partial_summation f hf hx (w:=fun u => u⁻¹) (w':=fun u => -(u^2)⁻¹)
    (fun u hu => by
      have hn := (lt_of_lt_of_le zero_lt_one hu.1).ne'
      exact hasDerivAt_inv hn)
    ((continuousOn_inv₀.comp (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hu.1).ne').neg)
  have hparts' : partialSum (fun n => f n/n) x = partialSum f x/x +
      (∫ u in (1:ℝ)..x, Q u)+(∫ u in (1:ℝ)..x, R u) := by
    simp_rw [div_eq_inv_mul] at ⊢
    rw [hparts]
    have he : (∫ u in (1:ℝ)..x, -(u^2)⁻¹*partialSum f u) =
        -(∫ u in (1:ℝ)..x, (Q u+R u)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      dsimp [R,E,Q]
      field_simp [(lt_of_lt_of_le zero_lt_one hu.1).ne']; ring
    rw [he,intervalIntegral.integral_add hQint hRint]; ring
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hx
  have hmain : partialSum f x/x = a*Real.log x+b+E x/x := by
    dsimp [E]; field_simp [hx₀.ne']; ring
  rw [hparts',hmain,hQ,← htail]
  dsimp only [P]
  convert (abs_sub (E x/x) (∫ u in Set.Ioi x, R u)).trans (add_le_add hE ht) using 1 <;>
    congr 1 <;> ring
def ones : ArithmeticFunction ℝ := ArithmeticFunction.zeta
theorem ones_pos {n : ℕ} (hn : 0 < n) : ones n = 1 := by
  simp [ones,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn.ne']
theorem ones_sum (x : ℝ) : partialSum ones x = ⌊x⌋₊ := by
  calc
    _ = ∑ _n ∈ below x, (1:ℝ) := Finset.sum_congr rfl fun n hn => ones_pos (Finset.mem_Ioc.mp hn).1
    _ = _ := by simp [below]
def harmonicSum (x : ℝ) := partialSum (fun n => (1:ℝ)/n) x
def harmonicLog (x : ℝ) := partialSum (fun n => Real.log n/n) x
def harmonicMangoldt (x : ℝ) := partialSum (fun n => weightedMangoldt n/n) x
theorem floor_error {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊:ℝ)-x| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]
theorem harmonic_estimates (hRH : RiemannHypothesis) :
    ∃ c₀ c₁ c₂ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicSum x-(Real.log x+c₀)| ≤ K*x^(-(1/128):ℝ) ∧
      |harmonicLog x-((Real.log x)^2/2+c₁)| ≤ K*x^(-(1/128):ℝ) ∧
      |harmonicMangoldt x-((Real.log x)^2/2+c₂)| ≤ K*x^(-(1/128):ℝ) := by
  have h₀ := harmonic_transfer (f:=ones) ones.map_zero (a:=0) (b:=1) (K:=1) (δ:=1/128)
    (by norm_num) (fun x hx => by
      simp only [zero_mul,zero_add,mul_one,one_mul,ones_sum]
      exact (floor_error (by linarith)).trans (Real.one_le_rpow hx (by norm_num)))
  obtain ⟨c₀,h₀⟩ := h₀
  have h₁ := harmonic_transfer (f:=fun n => Real.log n) (by simp) (a:=1) (b:= -1)
    (K:=3) (δ:=1/128) (by norm_num) (fun x hx => by
      have he := log_sum hx
      have hx₀ : 0 ≤ x := by linarith
      have hL := Real.log_le_rpow_div hx₀ (show (0:ℝ)<1/2 by norm_num)
      have hp := Real.rpow_le_rpow_of_exponent_le hx (show (1/2:ℝ) ≤ 1-1/128 by norm_num)
      have hlarge := Real.one_le_rpow hx (show (0:ℝ) ≤ 1-1/128 by norm_num)
      rw [one_mul,mul_add,mul_neg_one]
      apply he.trans; linarith)
  obtain ⟨c₁,h₁⟩ := h₁
  obtain ⟨C,hC,hA⟩ := weighted_mangoldt_of_RH hRH
  have h₂ := harmonic_transfer (f:=weightedMangoldt) (by simp [weightedMangoldt])
    (a:=1) (b:= -1) (K:=C) (δ:=1/128) (by norm_num) (fun x hx => by
      simpa only [one_mul,mul_add,mul_neg_one,sub_eq_add_neg,show (1+ -(1/128):ℝ)=127/128 by norm_num]
        using hA x hx)
  obtain ⟨c₂,h₂⟩ := h₂
  refine ⟨c₀,c₁,c₂,387+129*C,by positivity,?_⟩
  intro x hx
  have hp := Real.rpow_nonneg (show 0 ≤ x by linarith) (-(1/128):ℝ)
  have he : partialSum (fun n => ones n/n) x = harmonicSum x := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [ones_pos (Finset.mem_Ioc.mp hn).1]
  specialize h₀ x hx
  specialize h₁ x hx
  specialize h₂ x hx
  rw [he] at h₀
  norm_num only [zero_div,zero_mul,zero_add,one_mul,add_neg_cancel,mul_zero,add_zero] at h₀ h₁ h₂
  dsimp only [harmonicLog,harmonicMangoldt]
  constructor
  · exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) hp)
  constructor
  · rw [show (Real.log x)^2/2=(1/2)*(Real.log x)^2 by ring]
    exact h₁.trans (mul_le_mul_of_nonneg_right (show 387 ≤ 387+129*C by linarith) hp)
  · rw [show (Real.log x)^2/2=(1/2)*(Real.log x)^2 by ring]
    exact h₂.trans (mul_le_mul_of_nonneg_right (show C+C/(1/128:ℝ) ≤ 387+129*C by linarith) hp)
def mangoldtCoeff : ArithmeticFunction ℝ := ⟨weightedMangoldt,by simp [weightedMangoldt]⟩
theorem mangoldt_nonneg (n : ℕ) : 0 ≤ weightedMangoldt n :=
  mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticFunction.vonMangoldt_nonneg)
theorem kap2_split {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    partialSum BHB.MT.kap2 x = (∑ j ∈ below s, partialSum weightedMangoldt (x/j)) +
      ∑ d ∈ below (x/s), weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) := by
  have h := hyperbola ones mangoldtCoeff hs hsx
  have hconv (n : ℕ) : (ones*mangoldtCoeff) n = BHB.MT.kap2 n := by
    rw [ones,ArithmeticFunction.coe_zeta_mul_apply]
    simp only [BHB.MT.kap2,mangoldtCoeff,ArithmeticFunction.coe_mk,weightedMangoldt,mul_comm]
  simp only [hconv,ones_sum] at h
  simp only [mangoldtCoeff,ArithmeticFunction.coe_mk] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ones_pos (Finset.mem_Ioc.mp hj).1,one_mul]
theorem head_estimate {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum weightedMangoldt t-(t*Real.log t-t)| ≤ K*t^(127/128:ℝ))
    {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ j ∈ below s, partialSum weightedMangoldt (x/j)) -
      x*((Real.log x-1)*harmonicSum s-harmonicLog s)| ≤ s*(K*x^(127/128:ℝ)) := by
  have hx₀ : 0 < x := by linarith
  have he : x*((Real.log x-1)*harmonicSum s-harmonicLog s) =
      ∑ j ∈ below s, ((x/j)*Real.log (x/j)-x/j) := by
    unfold harmonicSum harmonicLog partialSum
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hj).1
    rw [Real.log_div hx₀.ne' hj₀.ne']; ring
  rw [he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ below s, K*x^(127/128:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj₀,hjs⟩ := (mem_below (by linarith : 0 ≤ s)).mp hj
      have hjpos : 0 < (j:ℝ) := by exact_mod_cast hj₀
      apply (hA _ ((one_le_div hjpos).mpr (hjs.trans hsx))).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hx₀.le hjpos.le)
        (div_le_self hx₀.le (by exact_mod_cast hj₀)) (by norm_num)) hK
    _ = ((below s).card:ℝ)*(K*x^(127/128:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (by linarith)) (by positivity)
theorem floor_estimate {s x : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ d ∈ below (x/s), weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)) -
      (x*harmonicMangoldt (x/s)-s*partialSum weightedMangoldt (x/s))| ≤
      2*partialSum weightedMangoldt (x/s) := by
  unfold harmonicMangoldt partialSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro d hd
  have hf := floor_error (x:=x/d) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hs' := floor_error (x:=s) (by linarith)
  have he := (abs_sub ((⌊x/d⌋₊:ℝ)-x/d) ((⌊s⌋₊:ℝ)-s)).trans (add_le_add hf hs')
  have hi : weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) -
      (x*(weightedMangoldt d/d)-s*weightedMangoldt d) =
      weightedMangoldt d*(((⌊x/d⌋₊:ℝ)-x/d)-((⌊s⌋₊:ℝ)-s)) := by ring
  rw [hi,abs_mul,abs_of_nonneg (mangoldt_nonneg _),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (mangoldt_nonneg _)
def hyperbolaMain (x s z : ℝ) := x*((Real.log x-1)*harmonicSum s-harmonicLog s+
  harmonicMangoldt z-Real.log z+1)
theorem kap2_main_bound {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum weightedMangoldt t-(t*Real.log t-t)| ≤ K*t^(127/128:ℝ))
    {x s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) (hsz : s*z=x) :
    |partialSum BHB.MT.kap2 x - hyperbolaMain x s z| ≤
      s*(K*x^(127/128:ℝ))+2*partialSum weightedMangoldt z+s*(K*z^(127/128:ℝ)) := by
  have hs₀ : 0 < s := by linarith
  have hsx : s ≤ x := by nlinarith
  have hzs : x/s=z := (div_eq_iff hs₀.ne').mpr (by linarith only [hsz])
  have hH := head_estimate hK hA hs hsx
  have hF := floor_estimate hs hsx
  rw [hzs] at hF
  have hE : |s*(partialSum weightedMangoldt z-(z*Real.log z-z))| ≤ s*(K*z^(127/128:ℝ)) := by
    rw [abs_mul,abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left (hA z hz) hs₀.le
  rw [kap2_split hs hsx,hzs]
  let H := ∑ j ∈ below s, partialSum weightedMangoldt (x/j)
  let F := ∑ d ∈ below z, weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)
  change |H+F-hyperbolaMain x s z| ≤ _
  rw [show H+F-hyperbolaMain x s z =
      (H-x*((Real.log x-1)*harmonicSum s-harmonicLog s))+
      (F-(x*harmonicMangoldt z-s*partialSum weightedMangoldt z))-
      s*(partialSum weightedMangoldt z-(z*Real.log z-z)) by unfold hyperbolaMain; rw [← hsz]; ring]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hH hF)) hE)
theorem main_polynomial {c₀ c₁ c₂ K x s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) (hprod : s*z=x)
    (h₀ : |harmonicSum s-(Real.log s+c₀)| ≤ K*s^(-(1/128):ℝ))
    (h₁ : |harmonicLog s-((Real.log s)^2/2+c₁)| ≤ K*s^(-(1/128):ℝ))
    (h₂ : |harmonicMangoldt z-((Real.log z)^2/2+c₂)| ≤ K*z^(-(1/128):ℝ)) :
    |hyperbolaMain x s z-x*((Real.log x)^2/2+(c₀-1)*Real.log x+(c₂-c₀-c₁+1))| ≤
      x*(((1+Real.log x)*(K*s^(-(1/128):ℝ))+K*s^(-(1/128):ℝ))+K*z^(-(1/128):ℝ)) := by
  have hsum : Real.log x=Real.log s+Real.log z := by
    rw [← hprod,Real.log_mul (by linarith : s ≠ 0) (by linarith : z ≠ 0)]
  have hx : 1 ≤ x := by nlinarith [mul_le_mul hs hz zero_le_one (by linarith : 0 ≤ s)]
  have hlog := Real.log_nonneg hx
  let e₀ := harmonicSum s-(Real.log s+c₀)
  let e₁ := harmonicLog s-((Real.log s)^2/2+c₁)
  let e₂ := harmonicMangoldt z-((Real.log z)^2/2+c₂)
  have he : hyperbolaMain x s z-x*((Real.log x)^2/2+(c₀-1)*Real.log x+(c₂-c₀-c₁+1)) =
      x*((Real.log x-1)*e₀-e₁+e₂) := by dsimp [hyperbolaMain,e₀,e₁,e₂]; rw [hsum]; ring
  have hL : |Real.log x-1| ≤ 1+Real.log x := by rw [abs_le]; constructor <;> linarith
  rw [he,abs_mul,abs_of_pos (by linarith : 0 < x)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply (abs_add_le ..).trans
  apply add_le_add _ h₂
  apply (abs_sub ..).trans
  apply add_le_add _ h₁
  rw [abs_mul]
  exact mul_le_mul hL h₀ (abs_nonneg _) (by linarith)
theorem cut_power {x : ℝ} (hx : 1 ≤ x) {a b c : ℝ} (h : a+b ≤ c) :
    x^a*x^b ≤ x^c := by
  rw [← Real.rpow_add (by linarith : 0 < x)]
  exact Real.rpow_le_rpow_of_exponent_le hx h
theorem kap2_summatory_of_RH (hRH : RiemannHypothesis) :
    ∃ b c D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum BHB.MT.kap2 x-x*((Real.log x)^2/2+b*Real.log x+c)| ≤
        D*x^(1-1/65536:ℝ) := by
  obtain ⟨C,hC,hA⟩ := weighted_mangoldt_of_RH hRH
  obtain ⟨c₀,c₁,c₂,K,hK,hH⟩ := harmonic_estimates hRH
  refine ⟨c₀-1,c₂-c₀-c₁+1,4*C+131072+65539*K,by positivity,?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  let s := x^(1/256:ℝ)
  let z := x^(255/256:ℝ)
  let U := x^(1-1/65536:ℝ)
  let V := x^(1/65536:ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow hx (by norm_num)
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hsz : s*z=x := by dsimp [s,z]; rw [← Real.rpow_add hx₀]; norm_num
  have he₁ := kap2_main_bound hC.le hA hs hz hsz
  have he₂ := main_polynomial hs hz hsz (hH s hs).1 (hH s hs).2.1 (hH z hz).2.2
  have hL := Real.log_le_rpow_div hx₀.le (show (0:ℝ)<1/65536 by norm_num)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hlog : 1+Real.log x ≤ 65537*V := by dsimp [V] at *; linarith
  have hsz₁ : s*x^(127/128:ℝ) ≤ U := cut_power hx (by norm_num)
  have hzpow : z^(127/128:ℝ) ≤ U := by
    dsimp [z,U]; rw [← Real.rpow_mul hx₀.le]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsz₂ : s*z^(127/128:ℝ) ≤ U := by
    dsimp [s,z,U]; rw [← Real.rpow_mul hx₀.le]; exact cut_power hx (by norm_num)
  have hzV : z*V ≤ U := cut_power hx (by norm_num)
  have hzl : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) (by nlinarith)
  have hA' : partialSum weightedMangoldt z ≤ (65536+C)*U := by
    have ha := (le_abs_self _).trans (hA z hz)
    have hl : Real.log z ≤ 65536*V := by dsimp [V]; linarith
    have hj := mul_le_mul_of_nonneg_left hl (show 0 ≤ z by linarith)
    nlinarith only [ha,hj,hzV,mul_le_mul_of_nonneg_left hzpow hC.le,show 0 ≤ z by linarith]
  have hsp : x*s^(-(1/128):ℝ) ≤ U := by
    dsimp [s,U]; rw [← Real.rpow_mul hx₀.le]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+(1/256:ℝ)*(-(1/128)) ≤ 1-1/65536)
  have hzp : x*z^(-(1/128):ℝ) ≤ U := by
    dsimp [z,U]; rw [← Real.rpow_mul hx₀.le]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+(255/256:ℝ)*(-(1/128)) ≤ 1-1/65536)
  have hsvp : x*(s^(-(1/128):ℝ)*V) ≤ U := by
    dsimp [s,V,U]; rw [← Real.rpow_mul hx₀.le,← Real.rpow_add hx₀]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+((1/256:ℝ)*(-(1/128))+1/65536) ≤ 1-1/65536)
  have hwt : x*((1+Real.log x)*(K*s^(-(1/128):ℝ))) ≤ 65537*K*U := by
    have h₁ := mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ x*(K*s^(-(1/128):ℝ)) by positivity [lt_of_lt_of_le zero_lt_one hs])
    have h₂ := mul_le_mul_of_nonneg_left hsvp (show 0 ≤ 65537*K by positivity)
    nlinarith only [h₁,h₂]
  apply (abs_sub_le (partialSum BHB.MT.kap2 x) (hyperbolaMain x s z) _).trans
  apply (add_le_add he₁ he₂).trans
  change _ ≤ (4*C+131072+65539*K)*U
  nlinarith only [hA',hwt,mul_le_mul_of_nonneg_left hsz₁ hC.le,
    mul_le_mul_of_nonneg_left hsz₂ hC.le,mul_le_mul_of_nonneg_left hsp hK.le,
    mul_le_mul_of_nonneg_left hzp hK.le]
end ReflectedPrincipal
end
end Src_ReflectedPrincipal
section Src_RamanujanPrincipal
noncomputable section
open ReflectedPrincipal Real
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace RamanujanPrincipal
def shiftFactor (d : ℕ) := ∑ p ∈ d.primeFactors, (1+1/((p:ℝ)-1))*(Real.log p)^2
def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n*f n,by simp⟩
theorem log_product (f g : ArithmeticFunction ℝ) :
    logWeight (f*g) = logWeight f*g + f*logWeight g := by
  ext n
  change Real.log n*(f*g) n=(logWeight f*g) n+(f*logWeight g) n
  simp only [ArithmeticFunction.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Nat.mem_divisorsAntidiagonal.mp ht
  have ha : (t.1:ℝ) ≠ 0 := by exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal ht
  have hb : (t.2:ℝ) ≠ 0 := by exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal ht
  change Real.log n*(f t.1*g t.2)=Real.log t.1*f t.1*g t.2+f t.1*(Real.log t.2*g t.2)
  rw [← h.1,Nat.cast_mul,Real.log_mul ha hb]
  ring
abbrev Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev M : ArithmeticFunction ℝ := μ
abbrev L : ArithmeticFunction ℝ := ArithmeticFunction.log
abbrev V : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
theorem log_ones : logWeight Z=L := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [logWeight,Z,L,ArithmeticFunction.natCoe_apply,hn]
theorem second_log_difference : M*logWeight L = logWeight V+V*V := by
  have hv : Z*V=L := ArithmeticFunction.zeta_mul_vonMangoldt
  have hm : M*Z=1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hl : M*L=V := ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  calc
    M*logWeight L = M*(logWeight Z*V + Z*logWeight V) := by rw [← log_product,hv]
    _ = _ := by rw [log_ones,mul_add,← mul_assoc,hl,← mul_assoc,hm,one_mul,add_comm]
def primeCorrection : ArithmeticFunction ℝ :=
  ⟨fun p => if p.Prime then (1+1/((p:ℝ)-1))*(Real.log p)^2 else 0,by simp⟩
theorem shift_as_convolution (d : ℕ) : shiftFactor d=(Z*primeCorrection) d := by
  rw [Z,ArithmeticFunction.coe_zeta_mul_apply,shiftFactor,Nat.primeFactors_eq_to_filter_divisors_prime,
    Finset.sum_filter]
  rfl
theorem mob_transform (f : ArithmeticFunction ℝ) (k : ℕ) :
    (∑ d ∈ k.divisors, (μ (k/d):ℝ)*f d)=(M*f) k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' fun i j => M i*f j]
  rfl
def quadratic (b c t : ℝ) := t^2/2+b*t+c
def principalPolynomial (k : ℕ) (b c t : ℝ) :=
  ∑ d ∈ k.divisors, (μ (k/d):ℝ)*(quadratic b c (t-Real.log d)+shiftFactor d)
theorem principal_polynomial (k : ℕ) (b c t : ℝ) :
    principalPolynomial k b c t = quadratic b c t*(1:ArithmeticFunction ℝ) k -
      (t+b)*ArithmeticFunction.vonMangoldt k +
      (weightedMangoldt k+(V*V) k)/2+primeCorrection k := by
  have m₀ := mob_transform Z k
  rw [show M*Z=1 from ArithmeticFunction.coe_moebius_mul_coe_zeta] at m₀
  have m₁ := mob_transform L k
  rw [show M*L=V from ArithmeticFunction.moebius_mul_log_eq_vonMangoldt] at m₁
  have m₂ := mob_transform (logWeight L) k
  rw [second_log_difference,ArithmeticFunction.add_apply] at m₂
  have m₃ := mob_transform (Z*primeCorrection) k
  rw [← mul_assoc,show M*Z=1 from ArithmeticFunction.coe_moebius_mul_coe_zeta,one_mul] at m₃
  change _=quadratic b c t*(1:ArithmeticFunction ℝ) k-(t+b)*V k+((logWeight V) k+(V*V) k)/2+primeCorrection k
  rw [← m₀,← m₁,← m₂,← m₃]
  unfold principalPolynomial
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hz : Z d=1 := by
    simp [Z,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']
  rw [hz,shift_as_convolution]
  change (μ (k/d):ℝ)*(quadratic b c (t-Real.log d)+(Z*primeCorrection) d) =
    quadratic b c t*((μ (k/d):ℝ)*1)-(t+b)*((μ (k/d):ℝ)*Real.log d)+
    ((μ (k/d):ℝ)*(Real.log d*Real.log d))/2+(μ (k/d):ℝ)*(Z*primeCorrection) d
  unfold quadratic
  ring
theorem principal_one (b c t : ℝ) : principalPolynomial 1 b c t=quadratic b c t := by
  simp [principal_polynomial,V,primeCorrection,weightedMangoldt]
end RamanujanPrincipal
end
end Src_RamanujanPrincipal
section Src_PrincipalSmoothing
noncomputable section
open ReflectedPrincipal RamanujanPrincipal MeasureTheory Real
open scoped BigOperators ArithmeticFunction.Moebius Asymptotics
namespace PrincipalSmoothing
abbrev δ : ℝ := 1/65536
theorem prefix_zero (f : ℕ → ℝ) (h₀ : f 0=0) (x : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n = partialSum f x := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,h₀,zero_add]; rfl
theorem prefix_growth {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, |f n| ≤ C*(1+n)^2) {t : ℝ} (ht : 0 ≤ t) :
    |partialSum f t| ≤ C*(1+t)^3 := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _n ∈ below t, C*(1+t)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply (hf n).trans
      have hn' := (Nat.le_floor_iff ht).mp (Finset.mem_Ioc.mp hn).2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
    _ = (⌊t⌋₊:ℝ)*(C*(1+t)^2) := by simp [below]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Nat.floor_le ht) (show 0 ≤ C*(1+t)^2 by positivity)
      nlinarith only [h,mul_nonneg hC (sq_nonneg (1+t))]
lemma scaled_decay {F : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) {j : ℕ}
    (hF : ∃ A : ℝ, ∀ u : ℝ, 0 ≤ u → |F u| ≤ A/(1+u)^j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |F (t/Y)| ≤ B/(1+t)^j := by
  obtain ⟨A,hA⟩ := hF
  let m := max 1 Y
  have h₁ : 1 ≤ m := le_max_left ..
  have h₂ : Y ≤ m := le_max_right ..
  refine ⟨|A| * m^j,by positivity [show 0 ≤ m by linarith],?_⟩
  intro t ht
  have hu := div_nonneg ht hY.le
  apply (hA _ hu).trans
  have he : 1+t ≤ m*(1+t/Y) := by
    have h := mul_le_mul_of_nonneg_right h₂ hu
    have : Y*(t/Y)=t := by field_simp
    nlinarith only [h,this,h₁]
  have hj := pow_le_pow_left₀ (by linarith : 0 ≤ 1+t) he j
  rw [mul_pow] at hj
  apply (div_le_div_of_nonneg_right (le_abs_self A) (by positivity)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hj (abs_nonneg A)]
lemma decay_product {f g A B z : ℝ} {j : ℕ} (hz : 0 < z) (hA : 0 ≤ A)
    (hf : |f| ≤ A/z^(j+2)) (hg : |g| ≤ B*z^j) : |f*g| ≤ A*B/z^2 := by
  rw [abs_mul]
  apply (mul_le_mul hf hg (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by rw [pow_add]; field_simp)
theorem smooth_abel {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (f : ℕ → ℝ) (h₀ : f 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n : ℕ, |f n| ≤ C*(1+n)^2) {Y : ℝ} (hY : 0 < Y) :
    (∑' n : ℕ, H (n/Y)*f n) = -(∫ v in Set.Ioi 0, deriv H v*partialSum f (Y*v)) := by
  obtain ⟨H',hd,hcont,hdec⟩ := hH.deriv
  obtain ⟨A,hA,hA'⟩ := scaled_decay hY (hH.decay 5)
  obtain ⟨A₄,hA₄,hA₄'⟩ := scaled_decay hY (hH.decay 4)
  obtain ⟨B,hB,hB'⟩ := scaled_decay hY (hdec 5)
  let F := fun t : ℝ => H (t/Y)
  have hFd (t : ℝ) : HasDerivAt F (H' (t/Y)/Y) t := by
    exact ((hd (t/Y)).comp t ((hasDerivAt_id t).div_const Y)).congr_deriv (by ring)
  have hc : Continuous (deriv F) := by
    have h : Continuous (fun t : ℝ => H' (t/Y)/Y) := (hcont.comp (continuous_id.div_const Y)).div_const Y
    exact h.congr fun t => (hFd t).deriv.symm
  have hlim₁ : Filter.Tendsto (fun n : ℕ => A*C/(1+(n:ℝ))^2) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => (1+(n:ℝ))^2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    exact Filter.Tendsto.div_atTop tendsto_const_nhds h
  have hlim : Filter.Tendsto (fun n : ℕ => F n*∑ k ∈ Finset.Icc 0 n, f k) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm _ hlim₁
    intro n
    rw [Real.norm_eq_abs,← Nat.floor_natCast (R:=ℝ) (n:=n),prefix_zero f h₀,Nat.floor_natCast]
    exact decay_product (by positivity) hA (hA' n (Nat.cast_nonneg n))
      (prefix_growth hC hf (Nat.cast_nonneg n))
  let g := fun t : ℝ => (B*C/Y)/(1+t)^2
  have hg : IntegrableOn g (Set.Ioi 1) := by
    simpa only [div_one,one_mul,g] using
      (BHB.Arith.SC9.integral_decay_sq (X:=1) zero_lt_one (K:=B*C/Y) (by positivity)).1
  have hdom : (fun t : ℝ => deriv F t*∑ k ∈ Finset.Icc 0 ⌊t⌋₊, f k) =O[Filter.atTop] g := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,one_mul,(hFd t).deriv,prefix_zero f h₀,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have h := div_le_div_of_nonneg_right (decay_product (by positivity) hB (hB' t ht)
      (prefix_growth hC hf ht)) hY.le
    dsimp [g]; rw [div_mul_eq_mul_div,abs_div,abs_of_pos hY]; convert h using 1; ring
  have he := tendsto_sum_mul_atTop_nhds_one_sub_integral f (f:=F)
    (fun t _ => (hFd t).differentiableAt) (hc.continuousOn.locallyIntegrableOn measurableSet_Ici)
    hlim hdom ⟨Set.Ioi 1,Filter.Ioi_mem_atTop 1,hg⟩
  have hsum : Summable (fun n : ℕ => F n*f n) := by
    have hn := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    have hmajor : Summable (fun n : ℕ => A₄*C/(1+(n:ℝ))^2) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ),mul_one_div] using hn.mul_left (A₄*C)
    apply Summable.of_norm_bounded hmajor
    intro n
    exact decay_product (by positivity) hA₄ (hA₄' n (Nat.cast_nonneg n)) (hf n)
  have hlim₂ := (Filter.tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [Nat.range_succ_eq_Icc_zero] at hlim₂
  have hh := tendsto_nhds_unique hlim₂ he
  rw [zero_sub] at hh
  change (∑' n : ℕ, F n*f n)=_
  rw [hh]
  congr 1
  let G := fun v : ℝ => deriv H v*partialSum f (Y*v)
  have hid (t : ℝ) : deriv F t*∑ k ∈ Finset.Icc 0 ⌊t⌋₊, f k = Y⁻¹*G (Y⁻¹*t) := by
    rw [(hFd t).deriv,prefix_zero f h₀]
    dsimp [G]; rw [(hd _).deriv,show Y*(Y⁻¹*t)=t by field_simp,← div_eq_inv_mul]; ring
  simp_rw [hid]
  rw [integral_const_mul,integral_comp_mul_left_Ioi G 0 (inv_pos.mpr hY),mul_zero,inv_inv,smul_eq_mul]
  field_simp
  rfl
theorem integrable_sq_decay {g : ℝ → ℝ} (hm : Measurable g) {B : ℝ}
    (hg : ∀ t : ℝ, 0 < t → |g t| ≤ B/(1+t)^2) : IntegrableOn g (Set.Ioi 0) := by
  apply Integrable.mono' ((BHB.MT.SM1.integrableOn_inv_pow 0).const_mul B) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  simpa only [Real.norm_eq_abs,Nat.zero_add,mul_one_div] using hg t ht
theorem derivative_data {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    Continuous (deriv H) ∧ ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |deriv H t| ≤ B/(1+t)^j := by
  obtain ⟨H',hd,hc,hdec⟩ := hH.deriv
  have he : deriv H=H' := funext fun t => (hd t).deriv
  rw [he]
  refine ⟨hc,?_⟩
  intro j
  obtain ⟨B,hB⟩ := hdec j
  refine ⟨|B|,abs_nonneg _,fun t ht => (hB t ht).trans (div_le_div_of_nonneg_right
    (le_abs_self _) (by positivity))⟩
def smoothMain (H : ℝ → ℝ) (k : ℕ) (b c Y : ℝ) :=
  -(∫ t in Set.Ioi 0, deriv H t*((Y*t)*principalPolynomial k b c (Real.log (Y*t))))
def logMoment (H : ℝ → ℝ) (j : ℕ) := -(∫ t in Set.Ioi 0, deriv H t*(t*(Real.log t)^j))
theorem log_weight {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 2) :
    |t*(Real.log t)^j| ≤ 20*(1+t)^3 := by
  rw [abs_mul,abs_of_pos ht,abs_pow]
  have hsq : t*|Real.log t|^2 ≤ 16*(1+t)^3 := by
    rcases le_or_gt 1 t with h | h
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have hs := mul_self_le_mul_self (Real.log_nonneg h) (Real.log_le_self ht.le)
      nlinarith only [mul_le_mul_of_nonneg_left hs ht.le,ht.le,sq_nonneg t,
        mul_nonneg ht.le (sq_nonneg t)]
    · have hr := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) (show (0:ℝ)<1/2 by norm_num)
      have hh : |Real.log t| ≤ 2*t^(-(1/2):ℝ) := by
        rw [abs_of_nonpos (Real.log_nonpos ht.le h.le),← Real.log_inv,Real.rpow_neg_eq_inv_rpow]
        linarith
      have hs := mul_self_le_mul_self (abs_nonneg _) hh
      have he : t*(t^(-(1/2):ℝ)*t^(-(1/2):ℝ))=1 := by
        rw [← Real.rpow_add ht,show (-(1/2):ℝ)+ -(1/2)= -1 by norm_num,
          Real.rpow_neg_one,mul_inv_cancel₀ ht.ne']
      nlinarith only [mul_le_mul_of_nonneg_left hs ht.le,he,ht.le,sq_nonneg t,
        mul_nonneg ht.le (sq_nonneg t)]
  have h₁ : t ≤ (1+t)^3 := by nlinarith only [ht.le,sq_nonneg t,mul_nonneg ht.le (sq_nonneg t)]
  have h₃ : 0 ≤ (1+t)^3 := by positivity
  interval_cases j <;> try simp only [pow_zero,pow_one,mul_one]
  all_goals
    nlinarith only [h₁,h₃,hsq,mul_nonneg ht.le (sq_nonneg (|Real.log t|-1))]
theorem logMoment_integrable {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) {j : ℕ} (hj : j ≤ 2) :
    IntegrableOn (fun t : ℝ => deriv H t*(t*(Real.log t)^j)) (Set.Ioi 0) := by
  obtain ⟨hc,hd⟩ := derivative_data hH
  obtain ⟨B,hB,hB'⟩ := hd 5
  apply integrable_sq_decay (hc.measurable.mul (measurable_id.mul (Real.measurable_log.pow_const j))) (B:=B*20)
  exact fun t ht => decay_product (by positivity) hB (hB' t ht.le) (log_weight ht j hj)
theorem zeroth_logMoment {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    logMoment H 0 = ∫ t in Set.Ioi 0, H t := by
  obtain ⟨H',hd,_,_⟩ := hH.deriv
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨A,hA⟩ := hH.decay 2
  have hHᵢ := integrable_sq_decay hc.measurable (B:=A) fun t ht => hA t ht.le
  have hgᵢ : IntegrableOn (fun t : ℝ => deriv H t*t) (Set.Ioi 0) := by
    simpa using logMoment_integrable hH (j:=0) (by norm_num)
  obtain ⟨B,hB⟩ := hH.decay 3
  have hL : Filter.Tendsto (fun t : ℝ => H t*t) Filter.atTop (nhds 0) := by
    have hl : Filter.Tendsto (fun t : ℝ => |B|/(1+t)^2) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id))
    apply squeeze_zero_norm' _ hl
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have h := decay_product (f:=H t) (g:=t) (j:=1) (A:=|B|) (B:=1) (by positivity : 0<1+t)
      (abs_nonneg B) ((hB t ht).trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity)))
      (by rw [pow_one,one_mul,abs_of_nonneg ht]; linarith)
    simpa using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (f:=fun t : ℝ => H t*t)
    (f':=fun t => deriv H t*t+H t)
    (fun t _ => ((hd t).mul (hasDerivAt_id t)).congr_deriv (by rw [(hd t).deriv]; simp))
    (hgᵢ.add hHᵢ) hL
  rw [integral_add hgᵢ hHᵢ,mul_zero,sub_zero] at h
  simp only [logMoment,pow_zero,mul_one]
  linarith only [h]
theorem integrate_quadratic {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) {k : ℕ}
    {b c A B C Y : ℝ} (hY : 0 < Y)
    (hP : ∀ t : ℝ, principalPolynomial k b c t=A*t^2+B*t+C) :
    smoothMain H k b c Y = Y*((A*(Real.log Y)^2+B*Real.log Y+C)*logMoment H 0 +
      (2*A*Real.log Y+B)*logMoment H 1+A*logMoment H 2) := by
  let φ := fun (j : ℕ) (t : ℝ) => deriv H t*(t*(Real.log t)^j)
  let A₀ := A*(Real.log Y)^2+B*Real.log Y+C
  let A₁ := 2*A*Real.log Y+B
  have h₀ : IntegrableOn (fun t => (Y*A₀)*φ 0 t) (Set.Ioi 0) :=
    (logMoment_integrable hH (by norm_num : 0 ≤ 2)).const_mul _
  have h₁ : IntegrableOn (fun t => (Y*A₁)*φ 1 t) (Set.Ioi 0) :=
    (logMoment_integrable hH (by norm_num : 1 ≤ 2)).const_mul _
  have h₂ : IntegrableOn (fun t => (Y*A)*φ 2 t) (Set.Ioi 0) :=
    (logMoment_integrable hH (by norm_num : 2 ≤ 2)).const_mul _
  have he : (∫ t in Set.Ioi 0, deriv H t*((Y*t)*principalPolynomial k b c (Real.log (Y*t)))) =
      ∫ t in Set.Ioi 0, ((Y*A₀)*φ 0 t+(Y*A₁)*φ 1 t+(Y*A)*φ 2 t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [φ,A₀,A₁]
    rw [hP,Real.log_mul hY.ne' (ne_of_gt ht)]; ring
  unfold smoothMain
  have h₀₁ : IntegrableOn (fun t => (Y*A₀)*φ 0 t+(Y*A₁)*φ 1 t) (Set.Ioi 0) := h₀.add h₁
  rw [he,integral_add h₀₁ h₂,integral_add h₀ h₁]
  simp only [integral_const_mul]
  change -((Y*A₀)*_+(Y*A₁)*_+(Y*A)*_) = Y*(A₀*logMoment H 0+A₁*logMoment H 1+A*logMoment H 2)
  dsimp only [logMoment,φ]; ring
theorem smooth_one {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (b c : ℝ) {Y : ℝ} (hY : 0 < Y) :
    smoothMain H 1 b c Y =
      Y*(quadratic b c (Real.log Y)*(∫ t in Set.Ioi 0, H t)+
        (Real.log Y+b)*logMoment H 1+logMoment H 2/2) := by
  rw [integrate_quadratic hH (A:=1/2) (B:=b) (C:=c) hY (fun t => by rw [principal_one]; unfold quadratic; ring),
    zeroth_logMoment hH]
  unfold quadratic; ring
end PrincipalSmoothing
end
end Src_PrincipalSmoothing
section Src_PrimeLabelPrefix
noncomputable section
open ReflectedPrincipal Real
open scoped BigOperators
namespace PrimeLabelPrefix
theorem sum_range (f : ℕ → ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    (∑ p ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, f p)=partialSum f hi-partialSum f lo := by
  have hu := Finset.sum_Ioc_consecutive f (Nat.zero_le ⌊lo⌋₊) (Nat.floor_le_floor h)
  unfold partialSum below
  linarith only [hu]
def primesAt (L y : ℝ) := (below (Real.exp (L*y))).filter Nat.Prime
def weight (p : ℕ) := Real.log p/((p:ℝ)-1)
theorem log_mem {L y : ℝ} (hL : 0 < L) {p : ℕ} (hp : p ∈ primesAt L y) :
    Real.log p/L ∈ Set.Icc 0 y := by
  have hpr := (Finset.mem_filter.mp hp).2
  have hn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) hL.le,(div_le_iff₀ hL).mpr ?_⟩
  rw [mul_comm y L]
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le))
def pairs (F : ℝ → ℝ) (L y : ℝ) :=
  ∑ p ∈ primesAt L y, weight p*
    ∑ q ∈ primesAt L (y-Real.log p/L), weight q*F (Real.log p/L+Real.log q/L)
end PrimeLabelPrefix
end
end Src_PrimeLabelPrefix
section Src_PrincipalBand
noncomputable section
open Real ReflectedPrincipal PrincipalSmoothing PrimeLabelPrefix
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace PrincipalBand
def pairTerm (F : ℝ → ℝ) (L : ℝ) (p q : ℕ) :=
  if p.Prime ∧ q.Prime ∧ p ≠ q then
    weight p*weight q*F (Real.log p/L+Real.log q/L) else 0
def single (F : ℝ → ℝ) (L x m c : ℝ) (p : ℕ) :=
  weight p*F (Real.log p/L)*(m*(L*(1-x)-Real.log p/2-weight p)+c)
def band (L l h : ℝ) := primesAt L h \ primesAt L l
def scale (L : ℝ) (p : ℕ) := exp L/(2*Real.pi*p)
def mollifier (F : ℝ → ℝ) (L : ℝ) (k : ℕ) := (μ k:ℝ)*F (Real.log k/L)
def label (h L : ℝ) (p : ℕ) := (Real.log p/L/h)*(1-Real.log p/L/h)
def heightScale (L : ℝ) := exp L/(2*Real.pi)
def theta : ℝ := 4999999/10000000
def topExponent : ℝ := 99999/100000
def taper (z v : ℝ) := 1+(z-1)*(v/theta)-z*(v/theta)^2
lemma taper_bound {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : ∀ v ∈ Set.Icc 0 theta, |taper z v| ≤ 1 := by
  intro v hv
  have ht : 0 < theta := by norm_num [theta]
  let u := v/theta
  have hu : 0 ≤ u := div_nonneg hv.1 ht.le
  have hu' : u ≤ 1 := (div_le_one ht).mpr hv.2
  have he : taper z v=(1-u)*(1+z*u) := by dsimp [taper,u]; ring
  rw [he,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu') (by positivity [hz.1]))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz.2) hu,mul_nonneg hz.1 (sq_nonneg u)]
end PrincipalBand
end
end Src_PrincipalBand
section Src_ReflectedLog
noncomputable section
open Real MeasureTheory ReflectedPrincipal PrincipalSmoothing
open scoped BigOperators
namespace ReflectedLog
def twist (H : ℝ → ℝ) (Y α : ℝ) : ℂ :=
  ∑' n : ℕ, (H (n/Y)*Real.log n : ℝ) • BHB.e (n*α)
theorem sharp {α : ℝ} (hα : Real.sin (Real.pi*α) ≠ 0) (N : ℕ) :
    ‖∑ n ∈ Finset.range (N+1), Real.log n • BHB.e (n*α)‖ ≤
      2*(1/|Real.sin (Real.pi*α)|)*Real.log N := by
  let B := 1/|Real.sin (Real.pi*α)|
  have hB : 0 ≤ B := by unfold B; positivity
  have hG (n : ℕ) : ‖∑ k ∈ Finset.range n, BHB.e (k*α)‖ ≤ B := by
    simpa only [zero_add] using BHB.M2.norm_sum_e_le hα 0 n
  have hstep (n : ℕ) : 0 ≤ Real.log (n+1:ℕ)-Real.log n := by
    cases n with
    | zero => norm_num
    | succ n => exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  apply (norm_sub_le ..).trans
  have h₁ : ‖Real.log N • ∑ i ∈ Finset.range (N+1), BHB.e (i*α)‖ ≤ Real.log N*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hG _) (Real.log_natCast_nonneg _)
  have h₂ : ‖∑ i ∈ Finset.range N, (Real.log (i+1:ℕ)-Real.log i) •
      ∑ k ∈ Finset.range (i+1), BHB.e (k*α)‖ ≤ Real.log N*B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ Finset.range N, (Real.log (i+1:ℕ)-Real.log i)*B := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hstep _)]
        exact mul_le_mul_of_nonneg_left (hG _) (hstep _)
      _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub (fun i : ℕ => Real.log i)]; simp
  linarith only [h₁,h₂]
theorem coord_prefix (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    {α : ℝ} (hα : Real.sin (Real.pi*α) ≠ 0) {Y v : ℝ} (hY : 1 ≤ Y) (hv : 0 < v) :
    |partialSum (fun n => Real.log n * P (BHB.e (n*α))) (Y*v)| ≤
      2*(1/|Real.sin (Real.pi*α)|)*(1+Real.log Y)*(1+v) := by
  let N := ⌊Y*v⌋₊
  have hproj : partialSum (fun n => Real.log n*P (BHB.e (n*α))) (Y*v) =
      P (∑ n ∈ Finset.range (N+1), Real.log n • BHB.e (n*α)) := by
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [Nat.range_succ_eq_Icc_zero,Finset.Icc_eq_cons_Ioc (Nat.zero_le N),Finset.sum_cons]
    simp [partialSum,below,N]
  have hln : Real.log N ≤ (1+Real.log Y)*(1+v) := by
    have hlog := Real.log_nonneg hY
    by_cases hn : N=0
    · rw [hn, Nat.cast_zero, Real.log_zero]; positivity
    have hY₀ : 0 < Y := by linarith
    have hu := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (Nat.floor_le (mul_nonneg hY₀.le hv.le))
    rw [Real.log_mul hY₀.ne' hv.ne'] at hu
    nlinarith only [hu,Real.log_le_self hv.le,mul_nonneg hlog hv.le]
  rw [hproj]
  exact ((hP _).trans (sharp hα N)).trans ((mul_le_mul_of_nonneg_left hln (by positivity)).trans_eq (by ring))
theorem deriv_envelope {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    IntegrableOn (fun t => |deriv H t| * (1+t)^2) (Set.Ioi 0) := by
  obtain ⟨D,hd,hD,hdec⟩ := hH.deriv
  have he : deriv H=D := funext fun x => (hd x).deriv
  rw [he]
  obtain ⟨C,hC⟩ := hdec 4
  have hi := (BHB.MT.SM1.integrableOn_inv_pow 0).const_mul C
  apply Integrable.mono' hi (hD.abs.mul ((continuous_const.add continuous_id).pow 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht₀ : 0 < t := ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hC t ht₀.le) (sq_nonneg _)).trans_eq (by
    norm_num; field_simp [show (1+t) ≠ 0 by linarith])
def variation (H : ℝ → ℝ) := ∫ t in Set.Ioi 0, |deriv H t| * (1+t)^2
theorem discrepancy {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (f : ℕ → ℝ) (h₀ : f 0=0)
    {C Y K : ℝ} (hC : 0 ≤ C) (hf : ∀ n : ℕ, |f n| ≤ C*(1+n)^2) (hY : 0 < Y)
    (hp : ∀ v : ℝ, 0 < v → |partialSum f (Y*v)| ≤ K*(1+v)^2) :
    |∑' n : ℕ, H (n/Y)*f n| ≤ K*variation H := by
  rw [smooth_abel hH f h₀ hC hf hY,abs_neg]
  have hm := (deriv_envelope hH).const_mul K
  have hh : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖deriv H t*partialSum f (Y*t)‖ ≤ K*(|deriv H t| * (1+t)^2) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp t ht) (abs_nonneg _)).trans_eq (by ring)
  simpa only [Real.norm_eq_abs,integral_const_mul,variation] using norm_integral_le_of_norm_le hm hh
theorem twist_summable {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) {Y : ℝ} (hY : 1 ≤ Y) (α : ℝ) :
    Summable (fun n : ℕ => (H (n/Y)*Real.log n : ℝ) • BHB.e (n*α)) := by
  obtain ⟨A,ha⟩ := hH.decay 3
  have hs := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hg : Summable (fun n : ℕ => (|A| * Y^3)*(1/(1+(n:ℝ))^2)) := by
    apply (hs.mul_left (|A| * Y^3)).congr
    intro n; push_cast; ring
  apply Summable.of_norm_bounded hg
  intro n
  have hY₀ : 0 < Y := by linarith
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hu : 0 < 1+(n:ℝ)/Y := by positivity
  have hw := ha (n/Y) (div_nonneg hn hY₀.le)
  have ha' : |H (n/Y)| ≤ |A| * Y^3/(1+(n:ℝ))^3 := by
    apply hw.trans
    calc
      _ ≤ |A|/(1+(n:ℝ)/Y)^3 := by gcongr; exact le_abs_self _
      _ = |A| * Y^3/(Y+n)^3 := by field_simp [hY₀.ne']
      _ ≤ _ := by gcongr
  rw [norm_smul,BHB.norm_e,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hn' : Real.log n ≤ 1+n := by linarith [Real.log_le_self hn]
  exact (mul_le_mul ha' hn' (Real.log_natCast_nonneg _) (by positivity)).trans_eq (by field_simp)
theorem twisted_log {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ α : ℝ, Real.sin (Real.pi*α) ≠ 0 →
      ‖twist H Y α‖ ≤ C*(1+Real.log Y)/|Real.sin (Real.pi*α)| := by
  have hV : 0 ≤ variation H := setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine ⟨4*variation H,by positivity,?_⟩
  intro Y hY α hα
  let K := 2*(1/|Real.sin (Real.pi*α)|)*(1+Real.log Y)
  have hK : 0 ≤ K := by dsimp [K]; positivity [Real.log_nonneg hY]
  have hcoord (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) :
      |P (twist H Y α)| ≤ K*variation H := by
    unfold twist
    rw [P.map_tsum (twist_summable hH hY α)]
    simp_rw [map_smul,smul_eq_mul,mul_assoc]
    refine discrepancy hH _ (by simp) (C:=1) (by norm_num) ?_ (by linarith) ?_
    · intro n; rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
      have h := (hP _).trans_eq (BHB.norm_e (n*α))
      nlinarith only [mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg n),Real.log_le_self (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
    · intro v hv
      exact (coord_prefix P hP hα hY hv).trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [hv.le,sq_nonneg v]) hK)
  have h := (Complex.norm_le_abs_re_add_abs_im (twist H Y α)).trans (add_le_add
    (hcoord Complex.reCLM Complex.abs_re_le_norm) (hcoord Complex.imCLM Complex.abs_im_le_norm))
  exact h.trans_eq (by dsimp only [K]; ring)
theorem label_spacing {k M : ℕ} (hk : 1 ≤ k) (q : Finset ℕ)
    (hq : ∀ p ∈ q, p ≤ M ∧ ¬k ∣ p) :
    ∑ p ∈ q, 1/|Real.sin (Real.pi*((p:ℝ)/k))| ≤ (M+(k:ℝ))*(1+Real.log k) := by
  classical
  let w := fun p : ℕ => if k ∣ p then (0:ℝ) else 1/|Real.sin (Real.pi*((p:ℝ)/k))|
  have hw (p : ℕ) : 0 ≤ w p := by dsimp only [w]; split <;> positivity
  have hblock (i : ℕ) : ∑ p ∈ Finset.Ico (i*k) ((i+1)*k), w p ≤ k*(1+Real.log k) := by
    have hlt : i*k < (i+1)*k := by rw [add_mul]; omega
    rw [← Finset.Ioo_insert_left hlt,Finset.sum_insert Finset.left_notMem_Ioo,
      show w (i*k)=0 by simp [w],zero_add]
    have hb := BHB.M2.sum_block_inv_sin hk (Nat.coprime_one_left k) i
    simp only [Nat.cast_one,mul_one] at hb
    apply le_trans ?_ (hb.le.trans (BHB.M2.sum_inv_sin_le hk))
    apply Finset.sum_le_sum
    intro p _
    dsimp only [w]; split <;> first | positivity | rfl
  have hblocks (n : ℕ) : ∑ p ∈ Finset.range (n*k), w p ≤ (n:ℝ)*(k*(1+Real.log k)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.sum_range_add_sum_Ico w (by rw [Nat.succ_mul]; omega : n*k ≤ (n+1)*k)]
      exact (add_le_add ih (hblock n)).trans_eq (by push_cast; ring)
  let n := M/k+1
  have hn : M<n*k := by simpa only [n,mul_comm k] using Nat.lt_mul_div_succ M hk
  calc
    _ = ∑ p ∈ q, w p := Finset.sum_congr rfl fun p hp => by simp [w,(hq p hp).2]
    _ ≤ ∑ p ∈ Finset.range (n*k), w p := Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_range.mpr ((hq p hp).1.trans_lt hn)) (fun p _ _ => hw p)
    _ ≤ (n:ℝ)*(k*(1+Real.log k)) := hblocks n
    _ ≤ _ := by
      rw [← mul_assoc]
      have hd : n*k ≤ M+k := by dsimp [n]; rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity [Real.log_natCast_nonneg k])
def nonunit (H : ℝ → ℝ) (X sign : ℝ) (s q : Finset ℕ) (a z : ℕ → ℝ) :=
  ∑ k ∈ s, ∑ p ∈ q, (a k*z p*Real.log ((k:ℝ)/p)/k) • twist H (k*X/p) (sign*((p:ℝ)/k))
end ReflectedLog
end
end Src_ReflectedLog
section Src_ReflectedLogBand
noncomputable section
open Real MeasureTheory ReflectedPrincipal PrincipalBand ReflectedLog
open scoped BigOperators
namespace ReflectedLogBand
def logPacket (F H : ℝ → ℝ) (L y l h σ : ℝ) : ℂ :=
  ∑ k ∈ below (exp (L*y)), ∑ p ∈ band L l h,
    (-(mollifier F L k*label h L p*Real.log ((k:ℝ)/p)/k)) •
      twist H (k*heightScale L/p) (σ*((p:ℝ)/k))
def unitPacket (H : ℝ → ℝ) (L l h : ℝ) : ℝ :=
  ∑ p ∈ band L l h, label h L p*Real.log p*(∑' n : ℕ, H (n/(heightScale L/p))*Real.log n)
def remaining (F H : ℝ → ℝ) (L y l h σ : ℝ) :=
  nonunit H (heightScale L) σ ((below (exp (L*y))).erase 1) (band L l h) (mollifier F L) (label h L)
theorem unit_twist (H : ℝ → ℝ) (Y σ : ℝ) (hσ : σ=1 ∨ σ= -1) (p : ℕ) :
    twist H Y (σ*p) = ((∑' n : ℕ, H (n/Y)*Real.log n : ℝ) : ℂ) := by
  have he (n : ℕ) : BHB.e (n*(σ*p))=1 := by
    rcases hσ with rfl|rfl
    · simpa using BHB.e_natCast (n*p)
    · convert BHB.e_intCast (-(n*p:ℕ):ℤ) using 2
      push_cast
      ring
  unfold twist; simp_rw [he,Complex.real_smul,mul_one]
  exact (Complex.ofReal_tsum _).symm
theorem split (F H : ℝ → ℝ) {L y : ℝ} (hL : 0 ≤ L) (hy : 0 ≤ y) (l h σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) : logPacket F H L y l h σ =
      (F 0*unitPacket H L l h : ℝ)-remaining F H L y l h σ := by
  classical
  have h₁ : 1 ∈ below (exp (L*y)) := by simp [below,Nat.le_floor_iff (exp_pos _).le,mul_nonneg hL hy]
  unfold logPacket
  rw [← Finset.add_sum_erase _ _ h₁]
  have he : ∑ p ∈ band L l h, (-(mollifier F L 1*label h L p*Real.log ((1:ℕ)/ (p:ℝ))/1)) •
      twist H ((1:ℕ)*heightScale L/p) (σ*((p:ℝ)/1)) = (F 0*unitPacket H L l h:ℝ) := by
    unfold unitPacket
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp [mollifier,unit_twist H _ σ hσ,one_div,Complex.real_smul,Real.log_inv]
    push_cast; ring
  simp only [Nat.cast_one] at he ⊢
  rw [he]
  simp only [neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,remaining,nonunit]
lemma log_mem {L y : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ∈ below (exp (L*y))) :
    Real.log n/L ∈ Set.Icc 0 y := by
  obtain ⟨hn₀,hn'⟩ := Finset.mem_Ioc.mp hn
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) hL.le,(div_le_iff₀ hL).mpr ?_⟩
  rw [mul_comm y]; exact (Real.log_le_iff_le_exp (by exact_mod_cast hn₀)).mpr
    ((Nat.le_floor_iff (exp_pos _).le).mp hn')
lemma scales {h : ℝ} (hh : h < 1) : ∀ᶠ T : ℝ in Filter.atTop,
    1 ≤ Real.log T ∧ T^h ≤ heightScale (Real.log T) ∧ heightScale (Real.log T) ≤ T ∧ 0 < T := by
  filter_upwards [Filter.eventually_ge_atTop (exp 1),
    (tendsto_rpow_atTop (sub_pos.mpr hh)).eventually_ge_atTop (2*Real.pi)] with T hT hs
  have h₀ : 0 < T := (exp_pos _).trans_le hT
  have hX : heightScale (Real.log T)=T/(2*Real.pi) := by rw [heightScale,Real.exp_log h₀]
  refine ⟨(Real.le_log_iff_exp_le h₀).mpr hT,?_,?_,h₀⟩
  · rw [hX,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos h₀ h).le).trans_eq
    rw [← Real.rpow_add h₀,add_sub_cancel,Real.rpow_one]
  · rw [hX]; exact div_le_self h₀.le (by linarith [Real.pi_gt_three])
end ReflectedLogBand
end
end Src_ReflectedLogBand
section Src_HighPrime
noncomputable section
open Filter
open scoped BigOperators Real
namespace HighPrime
open BHB.Arith
open scoped Classical in
def divisorDifference (w : ℕ → ℝ) (s : Finset ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1:ℝ)^t.card * g (x + ∑ j ∈ t, w j)
theorem divisorDifference_insert (w : ℕ → ℝ) {s : Finset ℕ} {p : ℕ}
    (hp : p ∉ s) (g : ℝ → ℝ) (x : ℝ) :
    divisorDifference w (insert p s) g x =
      divisorDifference w s (fun v => g v - g (v+w p)) x := by
  classical
  unfold divisorDifference
  rw [Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hpt : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hpt, Finset.sum_insert hpt, pow_succ]
  rw [show x + (w p + ∑ j ∈ t, w j) = (x + ∑ j ∈ t, w j) + w p by ring]
  ring
theorem class_two_primes {p q : ℕ} (hpq : p ≠ q) (w : ℕ → ℝ) (b c x : ℝ) :
    divisorDifference w {p,q} (fun v => v^2/2+b*v+c) x = w p*w q := by
  rw [divisorDifference_insert w (by simpa using hpq)]
  rw [show ({q} : Finset ℕ) = insert q ∅ by rfl, divisorDifference_insert w (by simp)]
  simp [divisorDifference]
  ring
theorem class_three_primes {p q r : ℕ} {s : Finset ℕ} (w : ℕ → ℝ)
    (hp : p ∉ insert q (insert r s)) (hq : q ∉ insert r s) (hr : r ∉ s)
    (b c x : ℝ) :
    divisorDifference w (insert p (insert q (insert r s))) (fun v => v^2/2+b*v+c) x = 0 := by
  rw [divisorDifference_insert w hp, divisorDifference_insert w hq, divisorDifference_insert w hr]
  unfold divisorDifference
  apply Finset.sum_eq_zero
  intro t ht
  ring
theorem large_conductor_band {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g : ℕ) (B D : ℝ) (p a : ℕ → ℝ),
      1 ≤ g → 0 ≤ B → 0 ≤ D → DB s B p → DB s D a →
      SuppGt (Real.sqrt T / g) p → SuppLe (A0 θ T) p →
      LCB θ H T g (dconv p a) (C*B*D*Real.log T^c) := by
  obtain ⟨C₁,T₁,c,hC₁,h₁⟩ := LCB_typeII hθ hθ' H hH s
  obtain ⟨C₂,T₂,hC₂,h₂⟩ := LCB_tail hθ hθ' H hH (s+s)
  refine ⟨C₁+C₂, max (max T₁ T₂) (Real.exp 1), c, by positivity, ?_⟩
  intro T hT g B D p a hg hB hD hp ha hlow hupp
  have he : Real.exp 1 ≤ T := (le_max_right ..).trans hT
  have hT1 : 1 ≤ T := (by linarith [Real.add_one_le_exp (1:ℝ)] : 1 ≤ Real.exp 1).trans he
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hA : 0 ≤ A0 θ T := by unfold A0; positivity
  have hdb := hp.dconv (ha.cut hD (A0 θ T)) hB hD
  have hdb' := hp.dconv (ha.cutgt hD (A0 θ T)) hB hD
  have hsup : SuppGt (X0 θ T / g) (dconv p (cutgt (A0 θ T) a)) := by
    apply T2.suppGt_mono (hlow.dconv (SuppGt_cutgt (A0 θ T) a) (by positivity) hA)
    rw [div_mul_eq_mul_div, mul_comm (Real.sqrt T)]
    exact div_le_div_of_nonneg_right (T2.X0_le_A0_mul_sqrt hθ' hT1) hg0.le
  have hsmall := h₁ T ((le_max_left T₁ T₂).trans ((le_max_left ..).trans hT)) g B D p
    (cut (A0 θ T) a) hg hB hD hp (ha.cut hD _) hupp (SuppLe_cut _ _)
  have htail := h₂ T ((le_max_right T₁ T₂).trans ((le_max_left ..).trans hT)) g (B*D)
    _ hg (mul_nonneg hB hD) hdb' hsup
  have hh := T2.LCB_add hH hT0 ⟨_,_,hdb⟩ ⟨_,_,hdb'⟩ hsmall htail
  rw [← dconv_add_right, cut_add_cutgt] at hh
  apply LCB.mono hh _ hT0
  have hc := one_le_pow₀ hL (n := c)
  have hpos : 0 ≤ C₂*(B*D) := by positivity
  have hbd := (div_le_self hpos hT1).trans (le_mul_of_one_le_right hpos hc)
  linarith only [hbd]
def reflectedBand (h T : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ Real.sqrt T < (n:ℝ) ∧ (n:ℝ) ≤ T^h then
    let u := Real.log n / (h*Real.log T)
    u*(1-u)
  else 0
lemma reflectedBand_DB {h T : ℝ} (hh : 0 < h) (hT : 1 < T) :
    DB 2 1 (reflectedBand h T) := by
  intro n
  unfold reflectedBand
  split_ifs with hn
  · have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn.1.pos
    have hden := mul_pos hh (Real.log_pos hT)
    have hlog := Real.log_natCast_nonneg n
    have hu : Real.log n/(h*Real.log T) ≤ 1 := by
      rw [div_le_one hden]
      simpa only [Real.log_rpow (by linarith : 0 < T)] using Real.log_le_log hn₀ hn.2.2
    have hl := div_nonneg hlog hden.le
    rw [abs_of_nonneg (mul_nonneg hl (sub_nonneg.mpr hu))]
    calc
      _ ≤ 1 := by nlinarith [sq_nonneg (Real.log n/(h*Real.log T))]
      _ ≤ 1*(1+Real.log n)^2*dtau 2 n := by
        have ha : 1 ≤ (1+Real.log n)^2 := by nlinarith [sq_nonneg (Real.log n)]
        simpa using one_le_mul_of_one_le_of_one_le ha (one_le_dtau (s:=2) (by decide) hn.1.ne_zero)
  · rw [abs_zero]
    positivity [dtau_nonneg 2 n]
theorem reduced_kap2_DB {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    DB 2 ((1+Real.log g)^2) (rd BHB.MT.kap2 g r) := by
  intro n
  have hg₀ : (g:ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hglog := Real.log_natCast_nonneg g
  have hnlog := Real.log_natCast_nonneg n
  by_cases hn : n = 0
  · subst n
    simp [rd,BHB.MT.kap2,dtau]
  unfold rd
  split_ifs
  · have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (BHB.MT.RE.kap2_nonneg _)]
    have hk := BHB.MT.RE.kap2_le (g*n)
    rw [Nat.cast_mul,Real.log_mul hg₀ hn₀] at hk
    have hu : Real.log g+Real.log n ≤ (1+Real.log g)*(1+Real.log n) := by
      nlinarith [mul_nonneg hglog hnlog]
    have hs := pow_le_pow_left₀ (add_nonneg hglog hnlog) hu 2
    rw [mul_pow] at hs
    exact (hk.trans hs).trans (le_mul_of_one_le_right (by positivity) (one_le_dtau (by decide) hn))
  · rw [abs_zero]
    positivity [dtau_nonneg 2 n]
theorem reflected_large_conductor {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hh : 0 < h) (hband : h ≤ 1-3*eps θ) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g r : ℕ), 1 ≤ g →
      LCB θ H T g (dconv (reflectedBand h T) (rd BHB.MT.kap2 g r))
        (C*(1+Real.log g)^2*Real.log T^c) := by
  obtain ⟨C,T₀,c,hC,hlarge⟩ := large_conductor_band hθ hθ' H hH 2
  refine ⟨C,max 2 T₀,c,hC,?_⟩
  intro T hT g r hg
  have hT₂ : 2 ≤ T := (le_max_left ..).trans hT
  have hT₁ : 1 < T := by linarith
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hlow : SuppGt (Real.sqrt T/g) (reflectedBand h T) := by
    intro n hn
    have hu := hn.trans (div_le_self (Real.sqrt_nonneg T) hg₁)
    simp [reflectedBand,not_lt.mpr hu]
  have hhigh : SuppLe (A0 θ T) (reflectedBand h T) := by
    intro n hn
    have hu : T^h < (n:ℝ) := (Real.rpow_le_rpow_of_exponent_le hT₁.le hband).trans_lt hn
    simp [reflectedBand,not_le.mpr hu]
  simpa only [mul_one] using hlarge T ((le_max_right ..).trans hT) g 1 ((1+Real.log g)^2)
    _ _ hg zero_le_one (sq_nonneg _) (reflectedBand_DB hh hT₁) (reduced_kap2_DB hg r) hlow hhigh
open scoped Classical in
abbrev theta : ℝ := 499/1000
abbrev eta : ℝ := 14/25
abbrev scale : ℝ := 13/12
def detector (T : ℝ) (s : ℂ) : ℂ := deriv riemannZeta s *
  (∑ k ∈ BHB.Krange theta T, ((ArithmeticFunction.moebius k : ℝ) *
    (1 - Real.log k/(theta*Real.log T)) : ℝ) * (k:ℂ)^(-s)) / (Real.log T : ℂ)
def primeTest (T : ℝ) (s : ℂ) : ℂ := ∑ p ∈ BHB.Krange eta T,
  if p.Prime ∧ ((p:ℝ) ≤ T^theta ∨ Real.sqrt T < (p:ℝ)) then
    ((Real.log p/Real.log T * (1-Real.log p/Real.log T)) : ℝ) * (p:ℂ)^(-s) else 0
def normSq (a : ℂ) : ℝ := a.re^2+a.im^2
def moment (f : ℂ → ℂ → ℝ) (T : ℝ) : ℝ :=
  ∑ ρ ∈ ThirdMoment.zerosFinset T (2*T), (Zeta23.zeroMult ρ : ℝ) * f (detector T ρ) (primeTest T ρ)
def reverse (a z : ℂ) : ℝ := a.re*z.re+a.im*z.im
def forward (a z : ℂ) : ℝ := (z*(a-z)).re
def squareCost (a z : ℂ) : ℝ := normSq a - 2*reverse a z + 2*normSq z + 2*forward a z
theorem squareCost_eq (a z : ℂ) : squareCost a z = a.re^2+(a.im-2*z.im)^2 := by
  simp [squareCost, normSq, reverse, forward, Complex.mul_re]; ring
theorem support (T : ℝ) : 2*scale * moment (fun a _ => a.re) T - scale^2 *
    (moment (fun a _ => normSq a) T - 2*moment reverse T + 2*moment (fun _ z => normSq z) T
      + 2*moment forward T) ≤ Zeta23.Nsimple T (2*T) := by
  classical
  rw [ThirdMoment.Nsimple_eq]
  have hc : (((ThirdMoment.zerosFinset T (2*T)).filter (fun ρ => Zeta23.zeroMult ρ = 1)).card : ℝ)
      = ∑ ρ ∈ ThirdMoment.zerosFinset T (2*T), (if Zeta23.zeroMult ρ = 1 then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]
  rw [hc]
  simp only [moment, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ρ hρ
  let a := detector T ρ
  let z := primeTest T ρ
  have heq := squareCost_eq a z
  unfold squareCost at heq
  by_cases hm : Zeta23.zeroMult ρ = 1
  · simp only [hm, Nat.cast_one, one_mul, if_true]
    change 2*scale*a.re-scale^2*(_-2*reverse a z+2*normSq z+2*forward a z) ≤ 1
    rw [heq]
    nlinarith only [sq_nonneg (1-scale*a.re), sq_nonneg (scale*(a.im-2*z.im))]
  · let v : Zeta23.zetaZeroConfig.carrier := ⟨ρ,(ThirdMoment.mem_zerosFinset.mp hρ).1⟩
    have hd : deriv riemannZeta ρ = 0 := BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one v hm
    have hz : a = 0 := by simp [a, detector, hd]
    have hs : 2*scale*a.re-scale^2*squareCost a z ≤ 0 := by
      rw [squareCost_eq, hz]; simp; positivity
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Zeta23.zeroMult ρ)) hs
    unfold squareCost at hmul
    simp only [hm, if_false]
    dsimp [a,z] at hmul
    linarith only [hmul]
abbrev count (T : ℝ) : ℝ := Zeta23.Ncount T (2*T)
end HighPrime
end
end Src_HighPrime
section Src_ReflectedSmall
noncomputable section
open scoped BigOperators
open ArithmeticFunction
namespace ReflectedSmall
def primeTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n:ℝ)*χ (n:ZMod q) else 0
theorem prime_prefix (A : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ x ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log x^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primeTwist χ n‖ ≤ C*x/Real.log x^A := by
  obtain ⟨C,hC,hs⟩ := BHB.siegelWalfisz (A:ℝ) (by exact_mod_cast hA)
  obtain ⟨X₀,hX,he⟩ := BHB.Arith.eventually_rpow_neg_mul_log_pow_le
    (show (0:ℝ) < 1/2 by norm_num) (A+1)
  refine ⟨C+2,X₀,by linarith,hX,?_⟩
  intro x hx q hq hqx χ hχ
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 < x := by linarith
  have hL := Real.log_pos hx₁
  have hSW := hs x (by linarith) q hq (by simpa only [Real.rpow_natCast] using hqx) χ hχ
  rw [Real.rpow_natCast] at hSW
  let I := Finset.Icc 1 ⌊x⌋₊
  let u := fun n : ℕ => (vonMangoldt n:ℂ)*χ (n:ZMod q)
  have hp : (∑ n ∈ I, primeTwist χ n) = ∑ n ∈ I.filter Nat.Prime, u n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime <;> simp [primeTwist,hn,u,vonMangoldt_apply_prime]
  have hproper := Chebyshev.psi_sub_theta_le (x:=x) hx₁.le
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    ← show Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ from Finset.Icc_succ_left_eq_Ioc ..] at hproper
  have herr : ‖∑ n ∈ I.filter (fun n => ¬n.Prime), u n‖ ≤ 2*Real.sqrt x*Real.log x := by
    apply (norm_sum_le ..).trans
    apply le_trans _ hproper
    apply Finset.sum_le_sum
    intro n _
    simp only [u,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  have hsplit := Finset.sum_filter_add_sum_filter_not I Nat.Prime u
  rw [hp,eq_sub_of_add_eq hsplit]
  have he' := he x hx
  rw [Real.rpow_neg hx₀.le,← Real.sqrt_eq_rpow,pow_succ,inv_mul_le_iff₀ (Real.sqrt_pos.mpr hx₀),
    mul_one] at he'
  have hbound : (2*Real.sqrt x*Real.log x)*Real.log x^A ≤ 2*x := by
    have := mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg x)
    nlinarith only [this,Real.sq_sqrt hx₀.le]
  apply (norm_sub_le ..).trans ((add_le_add hSW herr).trans _)
  rw [le_div_iff₀ (pow_pos hL _),add_mul,div_mul_cancel₀ _ (pow_pos hL _).ne']
  linarith only [hbound]
theorem prime_weighted_dyad (A : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (a b : ℕ) (f : ℕ → ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        ‖∑ n ∈ Finset.Ioc a b, f n • primeTwist χ n‖ ≤
          (|f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f (i+1)-f i|))*
            (C*X/Real.log X^A) := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := prime_prefix A hA
  refine ⟨2*C,X₀,by positivity,hX₀,?_⟩
  intro X hX q hq hqX χ hχ a b f ha hab hb
  have hX₁ : 1 < X := by linarith
  have hL := Real.log_pos hX₁
  let B := 2*C*X/Real.log X^A
  have hpre (i : ℕ) (hai : a ≤ i) (hib : i ≤ b) :
      ‖∑ n ∈ Finset.range (i+1), primeTwist χ n‖ ≤ B := by
    have hi : X ≤ (i:ℝ) := ha.trans (by exact_mod_cast hai)
    have hi₂ : (i:ℝ) ≤ 2*X := le_trans (by exact_mod_cast hib) hb
    have hpow := pow_le_pow_left₀ hL.le (Real.log_le_log (by linarith : 0 < X) hi) A
    have hp := h i (hX.trans hi) q hq (hqX.trans hpow) χ hχ
    rw [Nat.floor_natCast] at hp
    have hr : (∑ n ∈ Finset.Icc 1 i, primeTwist χ n) =
        ∑ n ∈ Finset.range (i+1), primeTwist χ n := by
      rw [Nat.range_succ_eq_Icc_zero]
      apply Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
      intro n hn hn'
      have : n = 0 := by simp only [Finset.mem_Icc,not_and] at hn hn'; omega
      simp [this,primeTwist]
    rw [← hr]
    apply hp.trans
    dsimp [B]
    apply div_le_div₀ (by positivity) _ (pow_pos hL _) hpow
    nlinarith only [mul_le_mul_of_nonneg_left hi₂ hC.le]
  let P := fun i => ∑ n ∈ Finset.range (i+1), primeTwist χ n
  have hprod (t : ℝ) (i : ℕ) (hi : a ≤ i) (hj : i ≤ b) :
      ‖t • P i‖ ≤ |t| * B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpre i hi hj) (abs_nonneg _)
  rw [Finset.sum_Ioc_by_parts f (primeTwist χ) hab]
  have hsum : ‖∑ i ∈ Finset.Ioc a (b-1), (f (i+1)-f i) • P i‖ ≤
      (∑ i ∈ Finset.Ioc a (b-1), |f (i+1)-f i|)*B := by
    rw [Finset.sum_mul]
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro i hi
    have hmem := Finset.mem_Ioc.mp hi
    exact hprod _ i (by omega) (by omega)
  exact (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    (hprod _ b hab.le le_rfl) (hprod _ a le_rfl hab.le))) hsum).trans_eq (by ring))
theorem variation_on_dyad {X U V : ℝ} {a b : ℕ} (hX : 0 < X) (ha : X ≤ a)
    (hab : a < b) (hb : (b:ℝ) ≤ 2*X) (f f' : ℝ → ℝ)
    (hf : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ U)
    (hd : ∀ y ∈ Set.Icc (a:ℝ) b, HasDerivAt f (f' y) y)
    (hV : 0 ≤ V) (hv : ∀ y ∈ Set.Icc (a:ℝ) b, |f' y| ≤ V/X) :
    |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 2*U+V := by
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hv₀ := div_nonneg hV hX.le
  have hsum : (∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ V := by
    have hstep (i : ℕ) (hi : i ∈ Finset.Ioc a (b-1)) : |f ((i:ℝ)+1)-f i| ≤ V/X := by
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hsub := Set.Icc_subset_Icc hlo hup
      have he := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(i:ℝ)) (b:=(i:ℝ)+1)
        (fun y hy => (hd y (hsub hy)).hasDerivWithinAt)
        (fun y hy => (Real.norm_eq_abs _).trans_le (hv y (hsub (Set.Ico_subset_Icc_self hy))))
        ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,mul_one] using he
    have hc : ((Finset.Ioc a (b-1)).card:ℝ) ≤ X := by
      rw [Nat.card_Ioc]
      have ha' : a ≤ b-1 := by omega
      rw [Nat.cast_sub ha']
      have hc' : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
      linarith
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc a (b-1), V/X := Finset.sum_le_sum hstep
      _ = ((Finset.Ioc a (b-1)).card:ℝ)*(V/X) := by simp
      _ ≤ X*(V/X) := mul_le_mul_of_nonneg_right hc hv₀
      _ = V := by field_simp
  linarith only [hsum,hf b ⟨by linarith,le_rfl⟩,hf ((a:ℝ)+1) ⟨by linarith,hab'⟩]
theorem reflected_prime_dyad (A d : ℕ) (hA : 0 < A) (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ‖∑ n ∈ Finset.Ioc a b, ((1-Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
          C*(X/Real.log X^A)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := prime_weighted_dyad A hA
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨4*K*C,X₀,by positivity,hX₀,?_⟩
  intro X hX q hq hqX χ hχ a b D v ha hab hb hD htop hv
  have hX₁ : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let f := fun y : ℝ => (1-Real.log y/D)*H (v*y)
  let f' := fun y : ℝ => (-(y⁻¹/D))*H (v*y)+(1-Real.log y/D)*(H' (v*y)*v)
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |f y| ≤ U ∧ HasDerivAt f (f' y) y ∧ |f' y| ≤ (2*U)/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hlog := Real.log_nonneg (hX₁.le.trans hxy)
    have hu : Real.log y/D ≤ 1 := (div_le_one hDpos).mpr ((Real.log_le_log hypos hy.2).trans htop)
    have ht : |1-Real.log y/D| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [div_nonneg hlog hDpos.le]
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₀ : |-(y⁻¹/D)| ≤ 1/X := by
      rw [abs_neg,abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hD).trans (by simpa only [one_div] using inv_anti₀ hXpos hxy)
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨(abs_mul ..).le.trans (by simpa using mul_le_mul ht hH₀ (abs_nonneg _) zero_le_one),?_,?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      have taper : HasDerivAt (fun t : ℝ => 1-Real.log t/D) (-(y⁻¹/D)) y := by
        exact ((Real.hasDerivAt_log hypos.ne').div_const D).const_sub 1
      exact taper.mul ((hd (v*y)).comp y inner)
    · dsimp [f']
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg hv]
      have he := mul_le_mul hd₀ hH₀ (abs_nonneg _) (by positivity)
      have hi := mul_le_mul ht ((mul_le_mul_of_nonneg_right hdH hv).trans hd₁) (by positivity) zero_le_one
      exact (add_le_add he hi).trans_eq (by ring)
  have hvsum := variation_on_dyad hXpos ha hab hb f f' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) (by positivity) (fun y hy => (hpair y hy).2.2)
  have hm := hw X hX q hq hqX χ hχ a b (fun i => f i) ha hab hb
  push_cast at hm
  apply hm.trans
  calc
    _ ≤ (2*U+2*U)*(C*X/Real.log X^A) := by
      exact mul_le_mul_of_nonneg_right hvsum (by positivity [Real.log_nonneg hX₁.le])
    _ = _ := by dsimp [U]; ring
theorem small_conductor_series (A : ℕ) (hA : 0 < A) (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        Summable (fun j : ℕ => (BHB.Arith.rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ Finset.Ioc a b, ((1-Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(BHB.Arith.rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ Finset.Ioc a b, ((1-Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*(1+Real.log g)^2*(X*Y)/Real.log X^A*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := reflected_prime_dyad A 6 hA H hH
  obtain ⟨K,hK,hk⟩ := BHB.Arith.DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ g r a b D Y hg ha hab hb hD ht hY
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := BHB.Arith.rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*(X/Real.log X^A)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ Finset.Ioc a b,
        ((1-Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ a b D (j/(X*Y)) ha hab hb hD ht (by positivity)
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)
end ReflectedSmall
end
end Src_ReflectedSmall
section Src_ReflectedPackets
noncomputable section
open BHB BHB.Red Complex
open scoped BigOperators ArithmeticFunction Real
namespace ReflectedPackets
theorem log_spacing {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y-x ≤ y*(Real.log y-Real.log x) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne',mul_sub,mul_sub,mul_div_cancel₀ x hy.ne',mul_one] at h
  linarith only [h]
theorem gamma_near {d p T : ℝ} (hd : 0 < d) (hp : 0 < p) (hT : 0 < T)
    (hpd : p ≤ 2*d) (hdp : d ≤ 2*p) (hne : p ≠ d) :
    T/(Real.sqrt (d*p)*(1+(T*(Real.log d-Real.log p))^2)) ≤ 8*d/(T*(p-d)^2) := by
  let l := Real.log d-Real.log p
  have hl : |p-d| ≤ (2*d)*|l| := by
    rcases le_total p d with h | h
    · have hu := log_spacing hp hd
      have hv : 0 ≤ l := sub_nonneg.mpr (Real.log_le_log hp h)
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg hv]
      dsimp [l] at *
      nlinarith only [hu,mul_nonneg hd.le hv]
    · have hu := log_spacing hd hp
      have hv : l ≤ 0 := sub_nonpos.mpr (Real.log_le_log hd h)
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos hv]
      dsimp [l] at *
      nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hpd) (neg_nonneg.mpr hv)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [mul_pow,sq_abs,sq_abs] at hs
  have hroot := Real.sqrt_pos.mpr (mul_pos hd hp)
  have hhalf : d ≤ 2*Real.sqrt (d*p) := by
    by_contra! hn
    have hh := mul_self_lt_mul_self (show 0 ≤ 2*Real.sqrt (d*p) by positivity) hn
    nlinarith only [hh,Real.sq_sqrt (mul_nonneg hd.le hp.le),mul_nonneg hd.le (sub_nonneg.mpr hdp),
      mul_pos hd hp]
  change T/(Real.sqrt (d*p)*(1+(T*l)^2)) ≤ _
  rw [div_le_div_iff₀ (by positivity) (mul_pos hT (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))]
  calc
    _ ≤ 4*d^2*(1+(T*l)^2) := by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg T),sq_nonneg d]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ 4*d*(1+(T*l)^2) by positivity)]
theorem inverse_square_labels (d : ℕ) (P : Finset ℕ) :
    ∑ p ∈ P, (1:ℝ)/((p:ℝ)-d)^2 ≤ 18 := by
  let shift := fun p : ℕ => (p:ℤ)-(d:ℤ)
  let F := fun j : ℤ => (1:ℝ)/(1+|(j:ℝ)|+1)^2
  obtain ⟨hs,hb⟩ := zs_sum_int_inv_sq (A:=1) zero_lt_one
  change Summable F at hs
  change ∑' j, F j ≤ 2/1 at hb
  have hi : Function.Injective shift := fun a b hab => by
    dsimp [shift] at hab
    omega
  have hterm (p : ℕ) : (1:ℝ)/((p:ℝ)-d)^2 ≤ 9*F (shift p) := by
    dsimp [F,shift]; push_cast
    by_cases he : p=d
    · subst p; norm_num
    have hl : 1 ≤ |(p:ℝ)-d| := by
      rcases lt_or_gt_of_ne he with ht | ht
      · rw [abs_of_nonpos (by exact_mod_cast (sub_nonpos.mpr (show (p:ℤ) ≤ d by exact_mod_cast ht.le)))]
        have hle : (p:ℝ)+1 ≤ d := by exact_mod_cast ht
        linarith
      · have hle : (d:ℝ)+1 ≤ p := by exact_mod_cast ht
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hpos : 0 < ((p:ℝ)-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(p:ℝ)-d|+1)
      (show 1+|(p:ℝ)-d|+1 ≤ 3*|(p:ℝ)-d| by linarith) 2
    rw [mul_pow,sq_abs] at hh
    rw [mul_one_div,div_le_div_iff₀ hpos (by positivity)]
    linarith only [hh]
  calc
    _ ≤ ∑ p ∈ P, 9*F (shift p) := Finset.sum_le_sum (fun p _ => hterm p)
    _ = 9*∑ j ∈ P.image shift, F j := by rw [← Finset.mul_sum,Finset.sum_image hi.injOn]
    _ ≤ 9*(2/1) := mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun j _ => by dsimp [F]; positivity)).trans hb) (by norm_num)
    _ = _ := by norm_num
theorem gamma_spacing_sum (P : Finset ℕ) (K : ℕ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T) :
    ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Ioc 0 ⌊M/k⌋₊,
      ((m*k:ℕ):ℝ)/T*∑ p ∈ P, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 ≤ 18*M^2/T*(1+Real.log K) := by
  have hkterm (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      (∑ m ∈ Finset.Ioc 0 ⌊M/k⌋₊, ((m*k:ℕ):ℝ)/T*∑ p ∈ P, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2)
        ≤ (18*M^2/T)*(1/k) := by
    have hkpos : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hcard : ((Finset.Ioc 0 ⌊M/k⌋₊).card:ℝ) ≤ M/k := by
      simpa using Nat.floor_le (div_nonneg hM hkpos.le)
    calc
      _ ≤ ∑ _m ∈ Finset.Ioc 0 ⌊M/k⌋₊, M/T*18 := by
        apply Finset.sum_le_sum
        intro m hm
        have hmc := (Nat.le_floor_iff (div_nonneg hM hkpos.le)).mp (Finset.mem_Ioc.mp hm).2
        have hmk : ((m*k:ℕ):ℝ) ≤ M := by simpa only [Nat.cast_mul] using (le_div_iff₀ hkpos).mp hmc
        exact mul_le_mul (div_le_div_of_nonneg_right hmk hT.le) (inverse_square_labels _ P)
          (Finset.sum_nonneg (fun p _ => by positivity)) (div_nonneg hM hT.le)
      _ = ((Finset.Ioc 0 ⌊M/k⌋₊).card:ℝ)*(M/T*18) := by simp
      _ ≤ M/k*(M/T*18) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  apply (Finset.sum_le_sum hkterm).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (BHB.Arith.sum_Icc_one_div_le_one_add_log K) (by positivity)
theorem linear_coefficient {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (m : ℕ) :
    ∑ n ∈ m.divisors, Λ n*Real.log ((n:ℝ)*p/k) =
      BHB.MT.kap2 m-Real.log ((k:ℝ)/p)*Real.log m := by
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [BHB.MT.kap2,← ArithmeticFunction.vonMangoldt_sum (n:=m),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div (mul_ne_zero hn₀ hp₀) hk₀,Real.log_mul hn₀ hp₀,Real.log_div hk₀ hp₀]
  ring
theorem zero_mode (w : Weight) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → k ≤ p → ∀ N : Finset ℕ,
      (∑ n ∈ N, Λ n*‖Iterm1 w T k (n*p) 0‖) ≤
        C*Xtr T/(p*T)*(1+Real.log (4*Xtr T))^2 := by
  obtain ⟨C,T₁,h₁⟩ := norm_Iterm1_zero_le w
  obtain ⟨T₂,h₂⟩ := Iterm1_eq_zero w
  let K := |C|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : C ≤ K := by dsimp [K]; linarith [le_abs_self C]
  refine ⟨4*K,max 2 (max T₁ T₂),by positivity,?_⟩
  intro T hT k p hk hkp N
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left ..).trans hT)
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  let X := Xtr T
  have hX : 1 ≤ X := Real.one_le_rpow (le_trans (by norm_num : (1:ℝ)≤2) ((le_max_left ..).trans hT))
    (by norm_num : 0 ≤ (3/2:ℝ))
  let R := 4*k*X/p
  let L := 1+Real.log (4*X)
  have hL : 0 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 4*X by linarith)]
  let S := N.filter (fun n : ℕ => n ∈ Finset.Ioc 0 ⌊R⌋₊)
  have hz : ∀ n ∈ N, n ∉ S → Λ n*‖Iterm1 w T k (n*p) 0‖ = 0 := by
    intro n hn hns
    by_cases hn₀ : n=0
    · simp [hn₀]
    have hnR : R < (n:ℝ) := by
      by_contra! hh
      exact hns (Finset.mem_filter.mpr ⟨hn,Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀,Nat.le_floor hh⟩⟩)
    have he := h₂ T ((le_max_right ..).trans ((le_max_right ..).trans hT)) k (n*p) hk
      (by simpa only [Nat.cast_mul] using (div_lt_iff₀ hppos).mp hnR) 0
    simp [he]
  have hterm (n : ℕ) (hn : n ∈ S) :
      Λ n*‖Iterm1 w T k (n*p) 0‖ ≤ L*(K/(k*T)*L) := by
    have hnr := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).2
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnr.1
    have hnR : (n:ℝ) ≤ R := (Nat.le_floor_iff (by dsimp [R]; positivity)).mp hnr.2
    have hu : (n*p:ℕ)/ (k:ℝ) ≤ 4*X := by
      rw [div_le_iff₀ hkpos,Nat.cast_mul]
      linarith only [(le_div_iff₀ hppos).mp hnR]
    have hl : (n:ℝ) ≤ ((n*p:ℕ):ℝ)/k := by
      rw [le_div_iff₀ hkpos,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkp) hn₀.le
    have hlogs := Real.log_le_log (hn₀.trans_le hl) hu
    have hwgt : Λ n ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log hn₀ (hl.trans hu)).trans (by dsimp [L]; linarith))
    have hlog := Real.log_nonneg ((show (1:ℝ)≤n by exact_mod_cast hnr.1).trans hl)
    have he := h₁ T ((le_max_left ..).trans ((le_max_right ..).trans hT)) k (n*p) hk
      (Nat.mul_pos hnr.1 (by omega))
    rw [abs_of_nonneg hlog] at he
    apply mul_le_mul hwgt (he.trans _) (norm_nonneg _) hL
    exact mul_le_mul (div_le_div_of_nonneg_right hC (by positivity)) (by dsimp [L]; linarith)
      (by linarith) (by positivity)
  have hsub : S ⊆ Finset.Ioc 0 ⌊R⌋₊ := fun n hn => (Finset.mem_filter.mp hn).2
  have hcard : (S.card:ℝ) ≤ R := by
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact (show (S.card:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hh).trans (Nat.floor_le (by dsimp [R]; positivity))
  have hSN : S ⊆ N := Finset.filter_subset ..
  rw [← Finset.sum_subset hSN hz]
  calc
    _ ≤ ∑ _n ∈ S, L*(K/(k*T)*L) := Finset.sum_le_sum hterm
    _ = (S.card:ℝ)*(L*(K/(k*T)*L)) := by simp
    _ ≤ R*(L*(K/(k*T)*L)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [R,L,X]; field_simp
theorem linearization (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → k ≤ p → (p:ℝ) ≤ T →
      2 ≤ (k:ℝ)*T/p → ∀ (N : Finset ℕ) (J : Finset ℤ), (∀ j ∈ J, j ≠ 0) →
      ∑ n ∈ N, Λ n * ∑ j ∈ J, ‖Iterm1 w T k (n*p) j - Lterm1 w T k (n*p) j‖ ≤
        C/k*T^(-(1/2):ℝ)*(1+Real.log T)*((k:ℝ)*T/p)^(1+ε)*Real.log ((k:ℝ)*T/p) := by
  obtain ⟨C₀,T₀,h₀⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨C₁,h₁⟩ := major1_le hε hε'
  let K := |C₀|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hC₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀]
  refine ⟨K*(|C₁|+1),max 2 T₀,by positivity,?_⟩
  intro T hT k p hk hkp hpT hS N J hJ
  have hT₂ : 2 ≤ T := (le_max_left ..).trans hT
  have hTpos : 0 < T := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ T)
  let S := (k:ℝ)*T/p
  have hSpos : 0 < S := by dsimp [S]; positivity
  let v := fun (n : ℕ) (j : ℤ) =>
    if j=0 then (0:ℝ) else (1+|(j:ℝ)| * n/S)^(-(3/2):ℝ)
  have hv (n : ℕ) (j : ℤ) : 0 ≤ v n j := by dsimp [v]; split <;> positivity
  let M := fun n : ℕ => Λ n*(|Real.log n|+1)*∑' j : ℤ, v n j
  have hM₀ (n : ℕ) : 0 ≤ M n := by
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (tsum_nonneg (hv n))
  obtain ⟨hM,hMb⟩ := h₁ S hS 1 le_rfl (by rw [Nat.cast_one]; linarith : ((1:ℕ):ℝ) ≤ S)
  simp only [Nat.cast_one,one_mul,div_one] at hM hMb
  change Summable M at hM
  change ∑' n, M n ≤ C₁*S^(1+ε)*Real.log S at hMb
  let B := K/k*T^(-(1/2):ℝ)*(1+Real.log T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn (n : ℕ) : Λ n*(∑ j ∈ J, ‖Iterm1 w T k (n*p) j-Lterm1 w T k (n*p) j‖) ≤ B*M n := by
    by_cases hz : n=0
    · simp [hz,M]
    have hnpos := Nat.pos_of_ne_zero hz
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have hnlog := Real.log_natCast_nonneg n
    have hpklog : 0 ≤ Real.log ((n*p:ℕ):ℝ)-Real.log k := by
      rw [sub_nonneg]
      apply Real.log_le_log hkpos
      exact_mod_cast le_trans hkp (Nat.le_mul_of_pos_left p hnpos)
    have hl : |Real.log (((n*p:ℕ):ℝ)/k)|+1 ≤ (1+Real.log T)*(|Real.log n|+1) := by
      rw [Real.log_div (by exact_mod_cast (Nat.mul_pos hnpos (show 0<p by omega)).ne') hkpos.ne',abs_of_nonneg hpklog,
        Nat.cast_mul,Real.log_mul hn₀.ne' hppos.ne',abs_of_nonneg hnlog]
      linarith [Real.log_le_log hppos hpT,Real.log_natCast_nonneg k,mul_nonneg hlog hnlog]
    obtain ⟨Cj,hj⟩ := tsum_major_j hε hε'
    have hsj := (hj ((n:ℝ)/S) (div_pos hn₀ hSpos)).1
    have has : Summable (v n) := hsj.congr (fun j => by simp [v,mul_div_assoc])
    have hjbound (j : ℤ) (hjJ : j ∈ J) :
        ‖Iterm1 w T k (n*p) j-Lterm1 w T k (n*p) j‖ ≤ B*(|Real.log n|+1)*v n j := by
      have he := h₀ T ((le_max_right ..).trans hT) k (n*p) hk
        (Nat.mul_pos hnpos (by omega)) j (hJ j hjJ)
      have hv' : 1+|(j:ℝ)| * ((n*p:ℕ):ℝ)/(k*T)=1+|(j:ℝ)| * n/S := by
        dsimp [S]; push_cast; field_simp
      rw [hv'] at he
      have h := mul_le_mul (div_le_div_of_nonneg_right hC₀ hkpos.le) hl (by positivity) (by positivity)
      dsimp [v]
      rw [if_neg (hJ j hjJ)]
      exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)).trans_eq (by dsimp [B]; ring))
    have hsum : (∑ j ∈ J, ‖Iterm1 w T k (n*p) j-Lterm1 w T k (n*p) j‖) ≤
        B*(|Real.log n|+1)*∑' j, v n j := (Finset.sum_le_sum hjbound).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (has.sum_le_tsum J (fun j _ => hv n j)) (by positivity))
    exact (mul_le_mul_of_nonneg_left hsum ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by dsimp [M]; ring)
  calc
    _ ≤ ∑ n ∈ N, B*M n := Finset.sum_le_sum (fun n _ => hn n)
    _ ≤ B*(C₁*S^(1+ε)*Real.log S) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hM.sum_le_tsum N (fun n _ => hM₀ n)).trans hMb) hB
    _ ≤ B*((|C₁|+1)*S^(1+ε)*Real.log S) := by
      have hslog := Real.log_nonneg (show 1 ≤ S by linarith)
      gcongr
      linarith [le_abs_self C₁]
    _ = _ := by dsimp [B,S]; ring
end ReflectedPackets
end
end Src_ReflectedPackets
section Src_ReflectedGamma
noncomputable section
open MeasureTheory BHB BHB.Red PrincipalBand ReflectedPrincipal ReflectedLogBand
open scoped BigOperators Real
namespace ReflectedGamma
theorem expansion (w : Weight) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    Gam w T x=(Real.log (T/(2*Real.pi)) : ℂ)*((T:ℂ)*w.k (T*Real.log x))+
      (T:ℂ)*TMA.Kernel.komega w.toHeightWeight T (-(T*Real.log x))+
      TMA.Kernel.Rterm w.toHeightWeight T (-(T*Real.log x)) := by
  have hT₀ : 0 < T := by linarith
  have hA : TMA.Asc T (-(Real.log x)/Real.log T)*1= -(T*Real.log x) := by
    unfold TMA.Asc; field_simp [(Real.log_pos hT).ne']
  rw [← gamma_Fpk w hT₀ x,Fpk_eq_Fx w hT x,TMA.Kernel.gamma_split w.toHeightWeight hT₀,hA]
  unfold TMA.packet; rw [sub_zero,hA,neg_neg]
theorem gamma_error (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ x : ℝ,
    ‖Gam w T x-(Real.log (T/(2*Real.pi)) : ℂ)*((T:ℂ)*w.k (T*Real.log x))‖ ≤
      C*(T/(1+(T*Real.log x)^2)+1/T) := by
  obtain ⟨G,hG⟩ := w.gammaBound
  obtain ⟨R,hR,hR'⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  refine ⟨|G|+R,by positivity,?_⟩
  intro T hT x
  have hT₀ : 0 < T := by linarith
  let v := -(T*Real.log x)
  rw [expansion w (by linarith)]
  have h : ∀ a b c : ℂ, a+b+c-a=b+c := by intros; ring
  rw [h]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT₀]
  have hg := hG T hT v
  dsimp only [v] at hg
  rw [neg_sq] at hg
  have hu : 0 ≤ 1/(1+(T*Real.log x)^2) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (hg.trans ((div_le_div_of_nonneg_right (le_abs_self G) (by positivity)))) hT₀.le
  have h₂ := hR' T (by linarith) v
  apply (add_le_add h₁ h₂).trans
  let U := T/(1+(T*Real.log x)^2)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  calc
    _ = |G| * U + R*(1/T) := by dsimp [U]; ring
    _ ≤ (|G|+R)*U+(|G|+R)*(1/T) := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith) hU)
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg G]) (by positivity))
    _ = _ := by dsimp [U]; ring
theorem log_far {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (hf : ¬(p ≤ 2*d ∧ d ≤ 2*p)) :
    Real.log 2 ≤ |Real.log (d/p)| := by
  rcases le_or_gt p (2*d) with h|h
  · have hdp : 2*p < d := lt_of_not_ge (fun h' => hf ⟨h,h'⟩)
    exact (Real.log_le_log (by norm_num) ((le_div_iff₀ hp).mpr hdp.le)).trans (le_abs_self _)
  · have hr := Real.log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hd).mpr h.le)
    rw [Real.log_div hp.ne' hd.ne'] at hr
    rw [Real.log_div hd.ne' hp.ne']
    linarith only [hr,neg_abs_le (Real.log d-Real.log p)]
theorem off_diagonal (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T M : ℝ), 2 ≤ T → w.kappa*(M+1)<T →
      ∀ d p : ℕ, 0 < d → 0 < p → (p:ℝ) ≤ M → d ≠ p →
      ‖Gam w T ((d:ℝ)/p)‖/Real.sqrt ((d:ℝ)*p) ≤
        C*(1/(T*Real.sqrt ((d:ℝ)*p))+(if (d:ℝ) ≤ 2*M then (d:ℝ)/(T*((p:ℝ)-d)^2) else 0)) := by
  obtain ⟨D,hD,hE⟩ := gamma_error w
  let A := 1/(Real.log 2)^2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨D*(9+A),by positivity,?_⟩
  intro T M hT hκ d p hd hp hpM hne
  have hT₀ : 0 < T := by linarith
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hn : (p:ℝ) ≠ d := by exact_mod_cast hne.symm
  let S := Real.sqrt ((d:ℝ)*p)
  let u := Real.log ((d:ℝ)/p)
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos hd₀ hp₀)
  have hgap := FejerPrimeMoments.integer_gap hp hd hne.symm
  rw [abs_sub_comm,← Real.log_div hd₀.ne' hp₀.ne'] at hgap
  have hsup : w.kappa < |T*u| := by
    rw [abs_mul,abs_of_pos hT₀]
    have hκ₀ := w.kappa_pos.le
    have hk : w.kappa < T/((p:ℝ)+1) := (lt_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (by linarith : (p:ℝ)+1 ≤ M+1) hκ₀).trans_lt hκ)
    exact hk.trans_le (by simpa only [mul_one_div,u] using mul_le_mul_of_nonneg_left hgap hT₀.le)
  have he := hE T hT ((d:ℝ)/p)
  rw [TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight hsup,mul_zero,mul_zero,sub_zero] at he
  have base : ‖Gam w T ((d:ℝ)/p)‖/S ≤ D*(T/(S*(1+(T*u)^2))+1/(T*S)) :=
    (div_le_div_of_nonneg_right he hS.le).trans_eq (by dsimp [u]; simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  let R := if (d:ℝ) ≤ 2*M then (d:ℝ)/(T*((p:ℝ)-d)^2) else 0
  have hR : 0 ≤ R := by dsimp [R]; split <;> positivity
  have hB : 0 ≤ 1/(T*S) := by positivity
  have main : T/(S*(1+(T*u)^2)) ≤ 8*R+A*(1/(T*S)) := by
    by_cases hn' : (p:ℝ) ≤ 2*d ∧ (d:ℝ) ≤ 2*p
    · have hnear := ReflectedPackets.gamma_near hd₀ hp₀ hT₀ hn'.1 hn'.2 hn
      dsimp only [R,u]; rw [if_pos (by linarith [hn'.2] : (d:ℝ) ≤ 2*M),Real.log_div hd₀.ne' hp₀.ne']
      apply hnear.trans
      nlinarith only [mul_nonneg hA hB,show 8*(d:ℝ)/(T*((p:ℝ)-d)^2)=8*((d:ℝ)/(T*((p:ℝ)-d)^2)) by ring]
    · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hf := log_far hd₀ hp₀ hn'
      have hs := pow_le_pow_left₀ hl.le hf 2
      rw [sq_abs] at hs
      have hden : S*(T*Real.log 2)^2 ≤ S*(1+(T*u)^2) := by
        apply mul_le_mul_of_nonneg_left _ hS.le
        dsimp only [u]; nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg T)]
      have hpos : 0 < S*(T*Real.log 2)^2 := by positivity
      have hdv := div_le_div_of_nonneg_left hT₀.le hpos hden
      have heq : T/(S*(T*Real.log 2)^2)=A*(1/(T*S)) := by dsimp only [A]; field_simp
      exact hdv.trans (heq.le.trans (by linarith))
  change ‖Gam w T ((d:ℝ)/p)‖/S ≤ D*(9+A)*(1/(T*S)+R)
  apply base.trans
  rw [mul_assoc D (9+A)]
  apply mul_le_mul_of_nonneg_left _ hD
  nlinarith only [main,mul_nonneg hA hR,hR,hB]
def root (d p : ℕ) := Real.sqrt ((d:ℝ)*p)
theorem flat_sum (K N M : ℕ) (q : Finset ℕ) (hq : q ⊆ Finset.Icc 1 M)
    (T : ℝ) (hT : 0 < T) :
    (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ q, 1/(T*root (m*k) p)) ≤
      8*Real.sqrt K*Real.sqrt N*Real.sqrt M/T := by
  have hf (k m p : ℕ) : 1/(T*root (m*k) p) =
      (1/T)*(1/Real.sqrt k)*((1/Real.sqrt m)*(1/Real.sqrt p)) := by
    simp only [root,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) m),
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg k)),div_eq_mul_inv,mul_inv_rev]; ring
  have hq' : (∑ p ∈ q, 1/Real.sqrt p) ≤ 2*Real.sqrt M := (Finset.sum_le_sum_of_subset_of_nonneg hq
    (fun p _ _ => by positivity)).trans (BHB.Red.sum_Icc_inv_sqrt_le M)
  simp_rw [hf,← Finset.mul_sum,← Finset.sum_mul]
  have hR := mul_le_mul (mul_le_mul_of_nonneg_left (BHB.Red.sum_Icc_inv_sqrt_le K) (one_div_nonneg.mpr hT.le))
    (mul_le_mul (BHB.Red.sum_Icc_inv_sqrt_le N) hq' (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← Finset.mul_sum]
  exact hR.trans_eq (by ring)
def nearCost (M : ℕ) (T : ℝ) (d p : ℕ) :=
  if (d:ℝ) ≤ 2*M then (d:ℝ)/(T*((p:ℝ)-d)^2) else 0
theorem near_sum (K N M : ℕ) (q : Finset ℕ) (T : ℝ) (hT : 0 < T) :
    (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ q, nearCost M T (m*k) p) ≤
      18*(2*(M:ℝ))^2/T*(1+Real.log K) := by
  apply le_trans ?_ (ReflectedPackets.gamma_spacing_sum q K (M:=2*(M:ℝ)) (by positivity) hT)
  apply Finset.sum_le_sum
  intro k hk
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  let s := (Finset.Icc 1 N).filter (fun m : ℕ => ((m*k:ℕ):ℝ) ≤ 2*M)
  let f := fun m : ℕ => ((m*k:ℕ):ℝ)/T * ∑ p ∈ q, 1/((p:ℝ)-(m*k:ℕ))^2
  have hsub : s ⊆ Finset.Ioc 0 ⌊2*(M:ℝ)/k⌋₊ := by
    intro m hm
    obtain ⟨hm',h⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hm').1,Nat.le_floor ((le_div_iff₀ hk₀).mpr (by simpa only [Nat.cast_mul] using h))⟩
  calc
    _ = ∑ m ∈ s, f m := by
      dsimp only [s]; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : ((m*k:ℕ):ℝ) ≤ 2*M
      · simp only [nearCost,h,if_true,f,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      · simp only [nearCost,h,if_false,Finset.sum_const_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by dsimp only [f]; positivity)
def offSum (w : Weight) (T : ℝ) (K N : ℕ) (q : Finset ℕ) (a : ℕ → ℕ → ℕ → ℝ) :=
  ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ q,
    if m*k=p then (0:ℂ) else (a k m p/root (m*k) p) • Gam w T (((m*k:ℕ):ℝ)/p)
theorem off_sum (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T B : ℝ) (K N M : ℕ) (q : Finset ℕ)
    (a : ℕ → ℕ → ℕ → ℝ), 2 ≤ T → 0 ≤ B → w.kappa*(M+1)<T → q ⊆ Finset.Icc 1 M →
    (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ p ∈ q, |a k m p| ≤ B) →
    ‖offSum w T K N q a‖ ≤ B*C*(8*Real.sqrt K*Real.sqrt N*Real.sqrt M/T+
      18*(2*(M:ℝ))^2/T*(1+Real.log K)) := by
  obtain ⟨C,hC,h⟩ := off_diagonal w
  refine ⟨C,hC,?_⟩
  intro T B K N M q a hT hB hκ hq ha
  have hT₀ : 0 < T := by linarith
  let r := fun k m p : ℕ => 1/(T*root (m*k) p)
  let u := fun k m p : ℕ => nearCost M T (m*k) p
  have hb {k m p : ℕ} (hk : k ∈ Finset.Icc 1 K) (hm : m ∈ Finset.Icc 1 N) (hp : p ∈ q) :
      ‖if m*k=p then (0:ℂ) else (a k m p/root (m*k) p) • Gam w T (((m*k:ℕ):ℝ)/p)‖ ≤
        (B*C)*(r k m p+u k m p) := by
    have hk₀ := (Finset.mem_Icc.mp hk).1
    have hm₀ := (Finset.mem_Icc.mp hm).1
    have hp' := Finset.mem_Icc.mp (hq hp)
    have hr : 0 ≤ root (m*k) p := Real.sqrt_nonneg _
    by_cases he : m*k=p
    · rw [if_pos he,norm_zero]
      have hnu : 0 ≤ u k m p := by dsimp only [u,nearCost]; split <;> positivity
      dsimp only [r]; positivity
    rw [if_neg he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hr]
    have ht := h T M hT hκ (m*k) p (Nat.mul_pos hm₀ hk₀) hp'.1 (Nat.cast_le.mpr hp'.2) he
    have hdiv := div_nonneg (norm_nonneg (Gam w T (((m*k:ℕ):ℝ)/p))) hr
    calc
      _ = |a k m p| * (‖Gam w T (((m*k:ℕ):ℝ)/p)‖/root (m*k) p) := by ring
      _ ≤ B*(C*(r k m p+u k m p)) := mul_le_mul (ha k hk m hm p hp) ht hdiv hB
      _ = _ := by ring
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ q, (B*C)*(r k m p+u k m p) := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro m hm
      exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun p hp => hb hk hm hp))
    _ ≤ _ := by
      simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (flat_sum K N M q hq T hT₀) (near_sum K N M q T hT₀)) (mul_nonneg hB hC)
end ReflectedGamma
end
end Src_ReflectedGamma
section Src_ReflectedMain
noncomputable section
open MeasureTheory BHB BHB.Arith PrincipalBand ReflectedLogBand ReflectedGamma
namespace ReflectedMain
end ReflectedMain
end
end Src_ReflectedMain
section Src_ReflectedExplicit
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma
open scoped ArithmeticFunction BigOperators Real
namespace ReflectedExplicit
def kernel (w : Weight) (T : ℝ) (m k p n : ℕ) : ℂ :=
  ((1/Real.sqrt ((m:ℝ)*k*(n*p:ℕ)):ℝ):ℂ)*((T:ℂ)*w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ))))
def poissonRow (w : Weight) (T : ℝ) (k p : ℕ) : ℂ :=
  (∑' n : ℕ, (Λ n:ℂ)*Iterm1 w T k (n*p) 0) +
    ∑' n : ℕ, (Λ n:ℂ)*∑' j : ℤ, if j=0 then 0 else Iterm1 w T k (n*p) j
lemma m_sum (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*∑' n : ℕ, (Λ n:ℂ)*kernel w T m k p n =
      poissonRow w T k p := by
  have hT₀ := zero_lt_one.trans_le hT
  have hX := Xtr_pos hT₀
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply PO.sum_tsum_poisson_split
  · intro m hm
    have hm₀ : (0:ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    apply summable_of_ne_finset_zero (s:=Finset.range (⌊(m:ℝ)*k*Real.exp (w.kappa/T)⌋₊+1))
    intro n hn
    rw [Finset.mem_range,not_lt] at hn
    have he : (m:ℝ)*k*Real.exp (w.kappa/T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast hn.trans (Nat.le_mul_of_pos_right n hp))
    have hnp : (0:ℝ) < (n*p:ℕ) := lt_trans (by positivity) he
    have hz : w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ)))=0 := by
      apply PO.bump_log_eq_zero (Bump.ofWeight w) hT₀ (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hnp,Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _),mul_comm]
      exact he
    simp only [kernel,hz,mul_zero]
  · intro n hn
    have hn₀ : 0 < n := Nat.pos_of_ne_zero (fun he => by subst n; simp at hn)
    exact S1main_inner w hT hk (Nat.mul_pos hn₀ hp)
  · refine ⟨⌊2*Real.exp (w.kappa/T)*(k*Xtr T)⌋₊,fun n hn j => ?_⟩
    have he : 2*Real.exp (w.kappa/T)*(k*Xtr T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast hn.trans_le (Nat.le_mul_of_pos_right n hp))
    have hz : Iex w.k T (Real.log (((n*p:ℕ):ℝ)/k)) (((n*p:ℕ):ℝ)/(k*Xtr T))
        (2*Real.pi*j*(n*p:ℕ)/(k*T))=0 := by
      apply Iex_eq_zero (Bump.ofWeight w) hT₀ ?_ _ _
      exact (le_div_iff₀ (by positivity)).mpr he.le
    unfold Iterm1; rw [hz,mul_zero]
def zeroRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T),
  ((dco (Xtr T) m/Real.sqrt ((m:ℝ)*k*p):ℝ):ℂ)*Kx w.h T ((m:ℝ)*k/p)
def poleRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*
  (Hc w (Complex.I/(2*T))/(p:ℂ)+Hc w (-Complex.I/(2*T))/((m:ℂ)*k))
def gammaRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T),
  ((dco (Xtr T) m/Real.sqrt ((m:ℝ)*k*p):ℝ):ℂ)*Gam w T ((m:ℝ)*k/p)
def sumRows (F : ℝ → ℝ) (T y l h : ℝ) (row : ℕ → ℕ → ℂ) := ∑ k ∈ Krange y T,
  ∑ p ∈ band (Real.log T) l h, ((mollifier F (Real.log T) k*label h (Real.log T) p:ℝ):ℂ)*row k p
end ReflectedExplicit
end
end Src_ReflectedExplicit
section Src_ReflectedPoles
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit
open scoped BigOperators Real
namespace ReflectedPoles
end ReflectedPoles
end
end Src_ReflectedPoles
section Src_ReflectedRemainder
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedMain ReflectedExplicit ReflectedLogBand
open scoped ArithmeticFunction BigOperators Real
namespace ReflectedRemainder
def zeroMode (w : Weight) (T : ℝ) (k p : ℕ) := ∑' n : ℕ, (Λ n:ℂ)*Iterm1 w T k (n*p) 0
def otherModes (w : Weight) (T : ℝ) (k p : ℕ) := ∑' n : ℕ, (Λ n:ℂ)*
  ∑' j : ℤ, if j=0 then 0 else Iterm1 w T k (n*p) j
end ReflectedRemainder
end
end Src_ReflectedRemainder
section Src_ReflectedLinear
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit ReflectedRemainder
open scoped ArithmeticFunction BigOperators Real
namespace ReflectedLinear
lemma series_difference (a b : ℕ → ℤ → ℂ) (ha : ∀ n, Summable (a n))
    (hb : ∀ n, Summable (b n)) (hs : Summable (fun n => ∑' j, a n j)) {D : ℝ}
    (he : ∀ (N : Finset ℕ) (J : Finset ℤ), ∑ n ∈ N, ∑ j ∈ J, ‖a n j-b n j‖ ≤ D) :
    ‖(∑' n, ∑' j, a n j)-(∑' n, ∑' j, b n j)‖ ≤ D := by
  let g := fun n j => ‖a n j-b n j‖
  have hu (n : ℕ) : Summable (g n) := summable_of_sum_le (fun _ => norm_nonneg _) (fun J => by
    simpa only [Finset.sum_singleton,g] using he {n} J)
  have hN (N : Finset ℕ) : (∑ n ∈ N, ∑' j, g n j) ≤ D := by
    rw [← Summable.tsum_finsetSum (fun n (_ : n ∈ N) => hu n)]
    apply Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    intro J
    rw [Finset.sum_comm]
    exact he N J
  let d := fun n => (∑' j, a n j)-(∑' j, b n j)
  have hd (n : ℕ) : ‖d n‖ ≤ ∑' j, g n j := by
    dsimp only [d]; rw [← (ha n).tsum_sub (hb n)]
    exact norm_tsum_le_tsum_norm (hu n)
  have hD (N : Finset ℕ) : (∑ n ∈ N, ‖d n‖) ≤ D :=
    (Finset.sum_le_sum (fun n _ => hd n)).trans (hN N)
  have hds := summable_of_sum_le (fun n => norm_nonneg (d n)) hD
  have hbs : Summable (fun n => ∑' j, b n j) := (hs.sub hds.of_norm).congr (fun n => by dsimp [d]; ring)
  rw [← hs.tsum_sub hbs]
  exact (norm_tsum_le_tsum_norm hds).trans (Real.tsum_le_of_sum_le (fun n => norm_nonneg (d n)) hD)
def linearRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑' n : ℕ, (Λ n:ℂ)*
  ∑' j : ℤ, if j=0 then 0 else Lterm1 w T k (n*p) j
theorem row_error (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → k ≤ p → (p:ℝ) ≤ T →
      2 ≤ (k:ℝ)*T/p → ‖otherModes w T k p-linearRow w T k p‖ ≤
      C/k*T^(-(1/2):ℝ)*(1+Real.log T)*((k:ℝ)*T/p)^(1+ε)*Real.log ((k:ℝ)*T/p) := by
  obtain ⟨C,T₁,hC,he⟩ := ReflectedPackets.linearization w hε hε'
  obtain ⟨T₂,h₂⟩ := Iterm1_eq_zero w
  refine ⟨C,max 1 (max T₁ T₂),hC,?_⟩
  intro T ht k p hk hkp hpT hS
  have ht₁ := (le_max_left ..).trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hp : 1 ≤ p := hk.trans hkp
  let a := fun (n : ℕ) (j : ℤ) => (Λ n:ℂ)*(if j=0 then 0 else Iterm1 w T k (n*p) j)
  let b := fun (n : ℕ) (j : ℤ) => (Λ n:ℂ)*(if j=0 then 0 else Lterm1 w T k (n*p) j)
  have ha (n : ℕ) : Summable (a n) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [a]
    · exact (Lin1Aux.summable_ite_ne_zero (summable_Iterm1 w ht₁ hk (Nat.mul_pos hn hp))).mul_left _
  have hb (n : ℕ) : Summable (b n) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [b]
    · exact (tsum_Lterm1 w ht₀ hk (Nat.mul_pos hn hp)).1.mul_left _
  have hs : Summable (fun n => ∑' j, a n j) := by
    apply summable_of_ne_finset_zero (s:=Finset.range (⌊4*(k:ℝ)*Xtr T⌋₊+1))
    intro n hn
    rw [Finset.mem_range,not_lt] at hn
    have hx : 4*(k:ℝ)*Xtr T < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast hn.trans (Nat.le_mul_of_pos_right n hp))
    simp [a,h₂ T ((le_max_right ..).trans ((le_max_right ..).trans ht)) k (n*p) hk hx]
  have hrect (N : Finset ℕ) (J : Finset ℤ) :
      (∑ n ∈ N, ∑ j ∈ J, ‖a n j-b n j‖) ≤ _ :=
    calc
      _ = ∑ n ∈ N, Λ n * ∑ j ∈ J.filter (fun j => j≠0), ‖Iterm1 w T k (n*p) j-Lterm1 w T k (n*p) j‖ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_filter,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=0
        · simp [a,b,hj]
        · simp only [a,b,if_neg hj,if_pos hj,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ _ := he T ((le_max_left ..).trans ((le_max_right ..).trans ht)) k p hk hkp hpT hS N _
        (fun j hj => (Finset.mem_filter.mp hj).2)
  simpa only [otherModes,linearRow,a,b,tsum_mul_left] using series_difference a b ha hb hs hrect
end ReflectedLinear
end
end Src_ReflectedLinear
section Src_ReflectedArithmetic
noncomputable section
open BHB BHB.Red BHB.Arith PrincipalBand ReflectedExplicit ReflectedLinear
open scoped ArithmeticFunction BigOperators Real
namespace ReflectedArithmetic
def W (w : Weight) (T : ℝ) (k p m : ℕ) := wtwo w.h T ((m:ℝ)*p/k)
def coeff (k p n : ℕ) : ℂ := ((Λ n*Real.log ((n:ℝ)*p/k):ℝ):ℂ)
lemma scale_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ}
    (hk : 0 < k) (hp : 0 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ‖W w T k p m‖ ≤ C/(m:ℝ)^4 := by
  obtain ⟨A,hA,h⟩ := w.h_decay' 4
  let a := 2*Real.pi*p/(k*T)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨2*A/a^4,by positivity,?_⟩
  intro m hm
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hz : 2*Real.pi*((m:ℝ)*p/k)/T=a*m := by dsimp [a]; ring
  have hs (s : ℝ) (he : |s|=a*m) : |w.h s| ≤ A/(a*m)^4 := by
    have he' := h s
    rw [he] at he'
    apply he'.trans
    apply div_le_div_of_nonneg_left hA (by positivity)
    gcongr
    linarith
  apply (Lin1Aux.norm_wtwo_le ..).trans
  rw [hz]
  have ham := mul_pos ha hm₀
  exact (add_le_add (hs _ (by rw [abs_neg,abs_of_pos ham])) (hs _ (abs_of_pos ham))).trans_eq (by ring)
lemma summable_coeff (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    Summable (fun b : ℕ × ℕ => ‖coeff k p b.1‖*‖W w T k p ((b.2+1)*b.1)‖) := by
  obtain ⟨A,hA,hW⟩ := scale_decay w hT hk hp
  let C := 1+Real.log p+Real.log k
  have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_natCast_nonneg k,Real.log_natCast_nonneg p]
  have hf : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hg : Summable (fun i : ℕ => (((i+1:ℕ):ℝ)^2)⁻¹) := (summable_nat_add_iff 1).mpr hf
  have hmaj := (hf.mul_of_nonneg hg (fun n => by positivity) (fun i => by positivity)).mul_left (C*A)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hmaj
  intro b
  obtain ⟨n,i⟩ := b
  dsimp
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [coeff]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hi : 1 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i
  have hcoef : ‖coeff k p n‖ ≤ (n:ℝ)^2*C := by
    rw [coeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hz : |Real.log ((n:ℝ)*p/k)| ≤ (n:ℝ)*C := by
      have hs := Lin1Aux.abs_log_div_le (Nat.mul_pos hn hp) hk
      rw [Nat.cast_mul,Real.log_mul hn₀.ne' (by exact_mod_cast hp.ne')] at hs
      apply hs.trans
      dsimp only [C]
      nlinarith only [Real.log_le_self hn₀.le,mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg p),
        mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg k)]
    exact (mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn₀.le)) hz
      (abs_nonneg _) hn₀.le).trans_eq (by ring)
  have hw := hW _ (Nat.mul_pos (Nat.succ_pos i) hn)
  rw [Nat.cast_mul] at hw
  have hpow := pow_le_pow_right₀ hi (by norm_num : 2 ≤ 4)
  have hw' : ‖W w T k p ((i+1)*n)‖ ≤ A/(((i+1:ℕ):ℝ)^2*(n:ℝ)^4) := by
    rw [mul_pow] at hw
    apply hw.trans
    apply div_le_div_of_nonneg_left hA (by positivity)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  exact (mul_le_mul hcoef hw' (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
theorem divisor_row (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    linearRow w T k p=((1/(k:ℝ):ℝ):ℂ)*∑' m : ℕ,
      ((BHB.MT.kap2 m-Real.log ((k:ℝ)/p)*Real.log m:ℝ):ℂ)*wtwo w.h T ((m:ℝ)*p/k) := by
  have hc₀ : coeff k p 0=0 := by simp [coeff]
  have he := tsum_divisors_mul (c:=coeff k p) (W:=W w T k p) hc₀ (summable_coeff w hT hk hp)
  have hr (m : ℕ) : (∑ n ∈ m.divisors, coeff k p n)=((BHB.MT.kap2 m-Real.log ((k:ℝ)/p)*Real.log m:ℝ):ℂ) := by
    simpa only [coeff,← Complex.ofReal_sum] using congrArg Complex.ofReal (ReflectedPackets.linear_coefficient hk hp m)
  simp_rw [hr] at he
  change linearRow w T k p=_*∑' m : ℕ, _*W w T k p m
  rw [he,← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [coeff]
  rw [(tsum_Lterm1 w hT hk (Nat.mul_pos hn hp)).2]
  have hx (i : ℕ) : (((i+1)*(n*p):ℕ):ℝ)/k=(((i+1)*n:ℕ):ℝ)*p/k := by push_cast; ring
  simp_rw [hx]
  unfold coeff W
  push_cast; ring
def meanRow (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) :=
  ∑' m : ℕ, H (m/Y)*BHB.MT.kap2 m*rmean k (m*p)
def devRow (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) (s : ℤ) :=
  ∑' m : ℕ, ((H (m/Y)*BHB.MT.kap2 m:ℝ):ℂ)*cdev k s (m*p)
def side (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) (s : ℤ) : ℂ :=
  (meanRow H Y k p:ℂ)+devRow H Y k p s-(Real.log ((k:ℝ)/p):ℂ)*
    ReflectedLog.twist H Y ((s:ℝ)*((p:ℝ)/k))
lemma weighted_G {H : ℝ → ℝ} (hH : Adm H) {Y : ℝ} (hY : 0 < Y)
    (a : ℕ → ℂ) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B) :
    Summable (fun n : ℕ => ((H (n/Y)*BHB.MT.kap2 n:ℝ):ℂ)*a n) := by
  obtain ⟨A,hA,h⟩ := PrincipalSmoothing.scaled_decay hY (hH.decay 4)
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have he : Summable (fun n : ℕ => (A*B)/(1+(n:ℝ))^2) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ),mul_one_div] using hs.mul_left (A*B)
  apply Summable.of_norm_bounded he
  intro n
  have hg := PrincipalSmoothing.decay_product (j:=2) (by positivity : 0 < 1+(n:ℝ)) hA
    (h n (Nat.cast_nonneg _)) (B:=1) (by simpa using BHB.MT.abs_kap2_le n)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hg (ha n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
def Y (T : ℝ) (k p : ℕ) := (k:ℝ)*heightScale (Real.log T)/p
def nonprincipal (w : Weight) (F : ℝ → ℝ) (T y l h : ℝ) :=
  sumRows F T y l h (fun k p => ((1/(k:ℝ):ℝ):ℂ)*(devRow (hside w.h 1) (Y T k p) k p 1+
    devRow (hside w.h (-1)) (Y T k p) k p (-1)))
end ReflectedArithmetic
end
end Src_ReflectedArithmetic
section Src_ReflectedConvolution
noncomputable section
open BHB BHB.Arith PrincipalBand ReflectedExplicit ReflectedArithmetic
open scoped BigOperators
namespace ReflectedConvolution
def spread (p : ℕ) (a : ℕ → ℝ) (u : ℕ) := if p ∣ u then a (u/p) else 0
def mask (q : Finset ℕ) (z : ℕ → ℝ) (p : ℕ) := if p ∈ q then z p else 0
lemma coeff_sum (q : Finset ℕ) (z a : ℕ → ℝ) (ha : a 0=0) (u : ℕ) :
    dconv (mask q z) a u = ∑ p ∈ q, z p*spread p a u := by
  classical
  rcases Nat.eq_zero_or_pos u with rfl|hu
  · simp [dconv,spread,ha]
  rw [Asm.dconv_eq_sum_divisors']
  have he : u.divisors.filter (fun p => p ∈ q)=q.filter (fun p => p ∣ u) := by
    ext p; simp [Nat.mem_divisors,hu.ne',and_comm]
  simp only [mask,spread,ite_mul,mul_ite,zero_mul,mul_zero,← Finset.sum_filter,he]
lemma spread_sum (a : ℕ → ℝ) (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p) {S : ℂ}
    (ha : HasSum (fun m : ℕ => (a m:ℂ)*f (m*p)) S) :
    HasSum (fun u : ℕ => (spread p a u:ℂ)*f u) S := by
  have hi : Function.Injective (fun m : ℕ => m*p) := fun _ _ he => Nat.eq_of_mul_eq_mul_right hp he
  apply (hi.hasSum_iff (fun u hu => ?_)).mp
  · apply ha.congr_fun
    intro m
    simp [Function.comp_def,spread,Nat.mul_div_cancel _ hp]
  · have hd : ¬p ∣ u := by
      rintro ⟨m,rfl⟩
      exact hu ⟨m,Nat.mul_comm ..⟩
    simp [spread,hd]
theorem convolution_sum (q : Finset ℕ) (z a : ℕ → ℝ) (f : ℕ → ℂ) (S : ℕ → ℂ)
    (ha : a 0=0) (hq : ∀ p ∈ q, 0 < p)
    (hs : ∀ p ∈ q, HasSum (fun m : ℕ => (a m:ℂ)*f (m*p)) (S p)) :
    HasSum (fun u : ℕ => (dconv (mask q z) a u:ℂ)*f u) (∑ p ∈ q, (z p:ℂ)*S p) := by
  have he := hasSum_sum (fun p (hp : p ∈ q) => (spread_sum a f (hq p hp) (hs p hp)).mul_left (z p:ℂ))
  apply he.congr_fun
  intro u
  rw [coeff_sum q z a ha,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _; push_cast; ring
theorem band_mask {T : ℝ} (hT : 0 < T) (h : ℝ) :
    mask (band (Real.log T) (1/2) h) (label h (Real.log T))=HighPrime.reflectedBand h T := by
  funext p
  have he (v : ℝ) : Real.exp (Real.log T*v)=T^v := (Real.rpow_def_of_pos hT v).symm
  have hpw (v : ℝ) : p ∈ PrimeLabelPrefix.primesAt (Real.log T) v ↔ p.Prime ∧ (p:ℝ) ≤ T^v := by
    simp only [PrimeLabelPrefix.primesAt,ReflectedPrincipal.below,Finset.mem_filter,Finset.mem_Ioc,he,
      Nat.le_floor_iff (Real.rpow_pos_of_pos hT _).le]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
  have hb : p ∈ band (Real.log T) (1/2) h ↔ p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h := by
    rw [band,Finset.mem_sdiff,hpw,hpw,Real.sqrt_eq_rpow]
    constructor
    · rintro ⟨⟨hpr,hhi⟩,hlo⟩
      exact ⟨hpr,lt_of_not_ge (fun hle => hlo ⟨hpr,hle⟩),hhi⟩
    · rintro ⟨hpr,hlo,hhi⟩
      exact ⟨⟨hpr,hhi⟩,fun he => hlo.not_ge he.2⟩
  unfold mask HighPrime.reflectedBand
  by_cases hm : p ∈ band (Real.log T) (1/2) h
  · rw [if_pos hm,if_pos (hb.mp hm)]; unfold label; ring
  · rw [if_neg hm,if_neg (fun he => hm (hb.mpr he))]
lemma dev_rows (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℝ) (s : ℤ)
    (hs : s=1 ∨ s= -1) :
    ∑ p ∈ band (Real.log T) (1/2) h, (label h (Real.log T) p:ℂ)*
      devRow (hside w.h s) (Y T k p) k p s =
      Dev w.h T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) k s := by
  let q := band (Real.log T) (1/2) h
  let f := fun u : ℕ => cdev k s u*(w.h ((s:ℝ)*(2*Real.pi*((u:ℝ)/k)/T)):ℂ)
  let S := fun p => devRow (hside w.h s) (Y T k p) k p s
  have hq (p : ℕ) (hp : p ∈ q) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hx : heightScale (Real.log T)=T/(2*Real.pi) := by rw [heightScale,Real.exp_log hT]
  have hS (p : ℕ) (hp : p ∈ q) : HasSum (fun m : ℕ => (BHB.MT.kap2 m:ℂ)*f (m*p)) (S p) := by
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hq p hp
    have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
    have hY : 0 < Y T k p := by dsimp [Y]; rw [hx]; positivity
    have hz := (weighted_G (adm_hside w hs) hY (fun n => cdev k s (n*p)) (fun n => Reduce.norm_cdev_le k s (n*p))).hasSum
    apply hz.congr_fun
    intro m
    have he : (m:ℝ)/Y T k p=2*Real.pi*(((m*p:ℕ):ℝ)/k)/T := by
      unfold Y; rw [hx]; push_cast; field_simp
    simp only [hside,he,Complex.ofReal_mul,f]; ring
  have he := (convolution_sum q (label h (Real.log T)) BHB.MT.kap2 f S (by simp [BHB.MT.kap2]) hq hS).tsum_eq
  dsimp only [q] at he
  rw [band_mask hT] at he
  exact he.symm
theorem nonprincipal_eq (w : Weight) (F : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (y h : ℝ) :
    nonprincipal w F T y (1/2) h =
      ∑ k ∈ Krange y T, ((mollifier F (Real.log T) k/k:ℝ):ℂ)*
        (Dev w.h T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) k 1+
        Dev w.h T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) k (-1)) := by
  unfold nonprincipal sumRows
  apply Finset.sum_congr rfl
  intro k hk
  have hk₁ := (Finset.mem_Icc.mp hk).1
  rw [← dev_rows w hT hk₁ h 1 (Or.inl rfl),← dev_rows w hT hk₁ h (-1) (Or.inr rfl),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  push_cast; ring
theorem norm_nonprincipal_le (w : Weight) (F : ℝ → ℝ) {T : ℝ} (hT : 1 < T) (y h : ℝ)
    (hFb : ∀ v ∈ Set.Icc 0 y, |F v| ≤ 1) :
    ‖nonprincipal w F T y (1/2) h‖ ≤ DevSum w.h y T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) 1+
      DevSum w.h y T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) (-1) := by
  have hT₀ := zero_lt_one.trans hT
  rw [nonprincipal_eq w F hT₀]
  unfold DevSum
  rw [← Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk₁ := (Finset.mem_Icc.mp hk).1
  have hkm : k ∈ ReflectedPrincipal.below (Real.exp (Real.log T*y)) :=
    Finset.mem_Ioc.mpr ⟨hk₁,by rw [← Real.rpow_def_of_pos hT₀]; exact (Finset.mem_Icc.mp hk).2⟩
  have hm : |mollifier F (Real.log T) k| ≤ 1 := by
    rw [mollifier,abs_mul]
    exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k))
      (abs_nonneg _) (hFb _ (ReflectedLogBand.log_mem (Real.log_pos hT) hkm))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← mul_add]
  exact mul_le_mul (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) (norm_add_le ..) (norm_nonneg _) (by positivity)
theorem reduce_coeff (T h : ℝ) {g r : ℕ} (hg : 0 < g) (hr : 0 < r)
    (hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T) :
    rd (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) g r =
      dconv (HighPrime.reflectedBand h T) (rd BHB.MT.kap2 g r) := by
  let a := HighPrime.reflectedBand h T
  have hsupport (p : ℕ) (hp : a p ≠ 0) : p.Prime ∧ Real.sqrt T < p := by
    by_contra hn
    apply hp
    unfold a HighPrime.reflectedBand
    rw [if_neg (fun he => hn ⟨he.1,he.2.1⟩)]
  have hunit : rd a 1 (r*g)=a := by
    funext p
    unfold rd
    rw [one_mul]
    by_cases he : a p=0
    · simp [he]
    have hs := hsupport p he
    have hlt : r*g < p := by exact_mod_cast (show ((r*g:ℕ):ℝ) < p by simpa [Nat.mul_comm] using hgr.trans_lt hs.2)
    have hc := hs.1.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.mul_pos hr hg) hd))
    rw [if_pos hc]
  have hz (d : ℕ) (hd : d ∈ g.divisors) (hd' : d≠1) (v : ℕ) : rd a d (r*(g/d)) v=0 := by
    have ha : a (d*v)=0 := by
      by_contra hn
      have hs := hsupport (d*v) hn
      have he := ((Nat.dvd_prime hs.1).mp (dvd_mul_right d v)).resolve_left hd'
      have hle : d ≤ g*r := (Nat.divisor_le hd).trans (Nat.le_mul_of_pos_right g hr)
      have hlt : g*r < d*v := by exact_mod_cast hgr.trans_lt hs.2
      omega
    simp [rd,ha]
  rw [rd_dconv a BHB.MT.kap2 hg r]
  funext m
  change (∑ d ∈ g.divisors, dconv (rd a d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r) m)=_
  rw [Finset.sum_eq_single 1]
  · rw [Nat.div_one,hunit]
  · intro d hd hd'
    unfold dconv
    simp only [hz d hd hd',zero_mul,Finset.sum_const_zero]
  · intro hn
    exact (hn (Nat.one_mem_divisors.mpr hg.ne')).elim
theorem large_conductors {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2) (hh : 0 < h)
    (hband : h ≤ 1-3*eps y) {H : ℝ → ℝ} (hH : Adm H) : ∃ (C : ℝ) (c : ℕ), 0 < C ∧
      ∀ᶠ T : ℝ in Filter.atTop, LCU y H T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2)
        (C*Real.log T^c) := by
  obtain ⟨C,T₀,c,hC,he⟩ := HighPrime.reflected_large_conductor hy hy' hh hband H hH
  refine ⟨4*C,c+2,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop T₀,Filter.eventually_ge_atTop (Real.exp 1)] with T ht ht₁
  have hT₀ := (Real.exp_pos _).trans_le ht₁
  have hL := (Real.le_log_iff_exp_le hT₀).mpr ht₁
  have hT : 1 ≤ T := (Real.log_nonneg_iff hT₀).mp (by linarith)
  intro g r Q hg hr hQ hcap
  have hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T := by
    apply (show ((g*r:ℕ):ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast Nat.le_mul_of_pos_right (g*r) hQ).trans
    rw [Real.sqrt_eq_rpow]
    exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hT hy'.le)
  rw [reduce_coeff T h hg hr hgr]
  have hraw := he T ht g r hg r Q hr hQ hcap
  have hgn := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : y ≤ 1)).trans_eq (Real.rpow_one T)))
  have hglog := Real.log_le_log (by exact_mod_cast hg) hgT
  have hfac : (1+Real.log g)^2 ≤ (2*Real.log T)^2 :=
    pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg g]) (by linarith) _
  have hw : 1 ≤ wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg))) (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  have h₁ : C*(1+Real.log g)^2*Real.log T^c ≤ 4*C*Real.log T^(c+2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC.le) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have h₂ := h₁.trans (le_mul_of_one_le_right (by positivity) hw)
  apply hraw.trans
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)
end ReflectedConvolution
end
end Src_ReflectedConvolution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
