/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part22
import Lean
section Src_D9_Long_SmallCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace L3

theorem card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

end L3

theorem prime_weighted_dyad_masked (A : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      ∀ (a b : ℕ) (f : ℕ → ℝ) (Mf : ℝ), X ≤ a → a < b → (b : ℝ) ≤ 2 * X →
        (∀ n ∈ Finset.Ioc a b, |f n| ≤ Mf) →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm), f n • ReflectedSmall.primeTwist χ n‖ ≤
          (|f b| + |f (a+1)| + (∑ i ∈ Finset.Ioc a (b-1), |f (i+1) - f i|)) * (C * X / Real.log X ^ A)
            + Nat.log 2 Dm * Mf * Real.log (2 * X) := by
  obtain ⟨C, X₀, hC, hX₀, h⟩ := ReflectedSmall.prime_weighted_dyad A hA
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX q hq hqX χ hχ Dm hDm a b f Mf ha hab hb hf
  have hX₁ : 1 < X := by linarith
  have hfull := h X hX q hq hqX χ hχ a b f ha hab hb
  set I := Finset.Ioc a b
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf (a + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun n => Nat.Coprime n Dm)
    (fun n => f n • ReflectedSmall.primeTwist χ n)
  rw [eq_sub_of_add_eq hsplit]
  refine (norm_sub_le _ _).trans (add_le_add hfull ?_)

  have hterm (n : ℕ) (hn : n ∈ I.filter (fun n => ¬ Nat.Coprime n Dm)) :
      ‖f n • ReflectedSmall.primeTwist χ n‖ ≤
        if n ∈ Dm.primeFactors then Mf * Real.log (2 * X) else 0 := by
    obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hn
    have hnI' := Finset.mem_Ioc.mp hnI
    by_cases hp : n.Prime
    · have hmem : n ∈ Dm.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (Nat.Prime.dvd_iff_not_coprime hp).mpr hnc, by omega⟩
      rw [if_pos hmem]
      unfold ReflectedSmall.primeTwist
      rw [if_pos hp, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
      have hlogn : |Real.log n| ≤ Real.log (2 * X) := by
        rw [abs_of_nonneg (Real.log_nonneg hn1)]
        exact Real.log_le_log (by linarith) ((show (n : ℝ) ≤ b by exact_mod_cast hnI'.2).trans hb)
      have hχn := χ.norm_le_one (n : ZMod q)
      calc |f n| * (|Real.log n| * ‖χ (n : ZMod q)‖) ≤ Mf * (Real.log (2 * X) * 1) :=
            mul_le_mul (hf n hnI) (mul_le_mul hlogn hχn (norm_nonneg _) hlog2X)
              (by positivity) hMf
        _ = Mf * Real.log (2 * X) := by ring
    · unfold ReflectedSmall.primeTwist
      rw [if_neg hp, smul_zero, norm_zero]
      split_ifs <;> positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter (fun n => n ∈ Dm.primeFactors)).card
      ≤ Nat.log 2 Dm :=
    (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)).trans
      (L3.card_primeFactors_le_log Dm)
  have hcard' : (((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter
      (fun n => n ∈ Dm.primeFactors)).card : ℝ) ≤ Nat.log 2 Dm := by exact_mod_cast hcard
  calc _ ≤ (Nat.log 2 Dm : ℝ) * (Mf * Real.log (2 * X)) :=
        mul_le_mul_of_nonneg_right hcard' (mul_nonneg hMf hlog2X)
    _ = _ := by ring

namespace L3
open BHB.Arith ReflectedSmall

theorem fU_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |fU x| ≤ 1 := by
  unfold fU
  rw [abs_le]
  constructor <;> nlinarith

theorem fU_hasDerivAt (x : ℝ) : HasDerivAt fU (-(1/5) - 9 * x / 10) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have h := ((h1.div_const 5).const_sub 1).sub (h2.const_mul (9/20))
  have hf : fU = fun t => 1 - t/5 - 9/20 * t^2 := by funext t; unfold fU; ring
  rw [hf]
  exact h.congr_deriv (by ring)

theorem fU_deriv_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |-(1/5) - 9 * x / 10| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith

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

theorem taper_dyad (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
          C*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(5*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX₁' : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  have hLX := Real.log_pos hX₁'
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let f := fun y : ℝ => fU (Real.log y/D)*H (v*y)
  let f' := fun y : ℝ => ((-(1/5) - 9*(Real.log y/D)/10)*(y⁻¹/D))*H (v*y)+fU (Real.log y/D)*(H' (v*y)*v)
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |f y| ≤ U ∧ HasDerivAt f (f' y) y ∧ |f' y| ≤ (3*U)/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hlog := Real.log_nonneg (hX₁'.le.trans hxy)
    have hu : Real.log y/D ≤ 1 := (div_le_one hDpos).mpr ((Real.log_le_log hypos hy.2).trans htop)
    have hu₀ : 0 ≤ Real.log y/D := div_nonneg hlog hDpos.le
    have ht : |fU (Real.log y/D)| ≤ 1 := fU_abs_le hu₀ hu
    have ht' := fU_deriv_abs_le hu₀ hu
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₀ : |y⁻¹/D| ≤ 1/X := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hD).trans (by simpa only [one_div] using inv_anti₀ hXpos hxy)
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨(abs_mul ..).le.trans (by simpa using mul_le_mul ht hH₀ (abs_nonneg _) zero_le_one),?_,?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      have hlg : HasDerivAt (fun t : ℝ => Real.log t/D) (y⁻¹/D) y :=
        (Real.hasDerivAt_log hypos.ne').div_const D
      have taper := (fU_hasDerivAt (Real.log y/D)).comp y hlg
      exact taper.mul ((hd (v*y)).comp y inner)
    · dsimp [f']
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg hv]
      have he₁ := mul_le_mul (mul_le_mul ht' hd₀ (abs_nonneg _) (by norm_num)) hH₀ (abs_nonneg _)
        (by positivity)
      have hi := mul_le_mul ht ((mul_le_mul_of_nonneg_right hdH hv).trans hd₁) (by positivity) zero_le_one
      calc _ ≤ 2*(1/X)*U+1*(U/X) := add_le_add he₁ hi
        _ = (3*U)/X := by ring
  have hvsum := variation_on_dyad hXpos ha hab hb f f' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) (by positivity) (fun y hy => (hpair y hy).2.2)
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact (hpair n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩).1
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) U ha hab hb hMf
  push_cast at hm

  have hlog2 : Real.log (2*X) ≤ 2*Real.log X := by
    rw [← Real.log_rpow hXpos, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLX2 : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h1.le h1.le h0.le (by norm_num)
    linarith
  have hbig : 2*Real.log X^(P+3) ≤ X := by
    have h := he X hXX₁
    rw [Real.rpow_neg hXpos.le, Real.rpow_one, inv_mul_le_iff₀ hXpos, mul_one] at h
    calc 2*Real.log X^(P+3) ≤ Real.log X*Real.log X^(P+3) :=
          mul_le_mul_of_nonneg_right hLX2 (by positivity)
      _ = Real.log X^(P+4) := by ring
      _ ≤ X := h
  have hmask : (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) ≤ U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) = U*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ U*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) hU
  apply hm.trans
  calc
    _ ≤ (2*U+3*U)*(C*X/Real.log X^P)+U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hvsum (by positivity)) hmask
    _ = _ := by dsimp [U]; ring

theorem taper_series (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*(X/Real.log X^P)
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
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity)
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

def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (fU (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n

theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm D S a c j = blk H χ g r Dm D S a b j + blk H χ g r Dm D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]

theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm D S a u) ∧ ‖∑' j, blk H χ g r Dm D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm D S b U) ∧
      ‖∑' j, blk H χ g r Dm D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm D S b x) ∧ ‖∑' j, blk H χ g r Dm D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk H χ g r Dm D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem natLog_le {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) ≤ T) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log T := by
  have hL := Real.log_nonneg hT
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; linarith
  have hv : (2:ℝ)^(Nat.log 2 n) ≤ T :=
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne').trans hn
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_pow] at hl
  have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
  linarith

theorem θ_le_one : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem θ_pos : 0 < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem window (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ b₀ → (⌊T ^ θ⌋₊ : ℝ) ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊) ∧
        ‖∑' j, blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊ j‖ ≤ K * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series P hP H hH
  let κ : ℝ := 40000000
  have hκ : 1 ≤ κ := by norm_num [κ]
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (2*κ^2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40000000)).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro g r Dm q χ S b₀ hg hgT hDm hDmT hq hqL hχ hb₀ hUS hST
  let L := Real.log T
  let U := ⌊T ^ θ⌋₊
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 2*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^(1/40000000:ℝ) := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^(1/40000000:ℝ) := (le_max_right _ _).trans hx
  have hU : (U:ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hθT : T^θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le θ_le_one).trans_eq (Real.rpow_one T)
  have hUT := hU.trans hθT
  have hbs : T^(1/40000000:ℝ) ≤ (b₀:ℝ) := by
    have he : T^(1/40000000:ℝ)*T^(1/40000000:ℝ)=T^(1/20000000:ℝ) := by
      rw [← Real.rpow_add hT₀]; norm_num
    have hf := Nat.lt_floor_add_one (T^(1/20000000:ℝ))
    have hfb : (⌊T^(1/20000000:ℝ)⌋₊:ℝ) ≤ b₀ := by exact_mod_cast hb₀
    nlinarith only [he,h2T,hf,hfb,
      mul_nonneg (by linarith : 0 ≤ T^(1/40000000:ℝ)-1) (by linarith : 0 ≤ T^(1/40000000:ℝ)-2)]
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 2*L := natLog_le hT₁.le hDmT
  let E := K₀*S/L^(B+2)
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by
      have h1 : (1:ℝ) ≤ T^θ := Real.one_le_rpow hT₁.le θ_pos.le
      exact_mod_cast Nat.one_le_floor_iff _ |>.mpr h1
    linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm L S a u) ∧ ‖∑' j, blk H χ g r Dm L S a u j‖ ≤ E := by
    have hax : T^(1/40000000:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by dsimp [L,κ]; linarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by norm_num [κ])
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 2*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 2*L ≤ Real.log a^2 := by
        have : 2*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+8) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp

theorem cofactor {p m a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (h : p * m = a * b) :
    (p = a ∧ m = b) ∨ (p = b ∧ m = a) := by
  have hdvd : p ∣ a * b := ⟨m, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp h1
    subst e
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hp hb).mp h1
    subst e
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_comm _ _))⟩

theorem prime_of_mem_primeSet {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem ycoef_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) (hne : p ≠ ℓ) :
    p * ℓ ∈ pairSet T ∧ ycoef T (p * ℓ) = 2 * cU T p * cU T ℓ := by
  have pp := prime_of_mem_primeSet hp
  have pℓ := prime_of_mem_primeSet hℓ
  rcases lt_or_gt_of_ne hne with h | h
  · have hmem : p * ℓ ∈ pairSet T := mem_pairSet.mpr ⟨p, hp, ℓ, hℓ, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pp pℓ h
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
  · have e : p * ℓ = ℓ * p := mul_comm _ _
    have hmem : ℓ * p ∈ pairSet T := mem_pairSet.mpr ⟨ℓ, hℓ, p, hp, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pℓ pp h
    rw [e]
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
    ring

theorem mem_pairGt_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) :
    p * ℓ ∈ pairGt T ↔ p ≠ ℓ ∧ T ^ βc < ((p * ℓ : ℕ) : ℝ) := by
  unfold pairGt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hlt⟩
    refine ⟨?_, hlt⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    rcases cofactor (prime_of_mem_primeSet hp) (prime_of_mem_primeSet ha)
      (prime_of_mem_primeSet hb) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
  · rintro ⟨hne, hlt⟩
    exact ⟨(ycoef_mul hp hℓ hne).1, hlt⟩

theorem θ_le_βc : θ ≤ βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem rd_ylong_zero {T : ℝ} (hT : 1 ≤ T) {g d : ℕ} (hg0 : 0 < g) (hg : (g:ℝ) ≤ T ^ θ) (hdg : d ∣ g)
    (hd1 : d ≠ 1) (hdp : ¬ d.Prime) (R m : ℕ) : rd (ylong T) d R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    have hℓ := Nat.minFac_prime hd1
    obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
    have he' : d.minFac * (d' * m) = a * b := by rw [← mul_assoc, ← hd']; exact he
    have hprime : (d' * m).Prime := by
      rcases cofactor hℓ (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he' with
        ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact prime_of_mem_primeSet hb
      · rw [h2]; exact prime_of_mem_primeSet ha
    rcases Nat.prime_mul_iff.mp hprime with ⟨_, hm1⟩ | ⟨_, hd'1⟩
    · rw [hm1, mul_one] at hlt
      have hdle : (d:ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg0 hdg
      have hθβ : T ^ θ ≤ T ^ βc := Real.rpow_le_rpow_of_exponent_le hT θ_le_βc
      linarith
    · apply hdp
      rw [hd', hd'1, mul_one]
      exact hℓ
  · rfl

theorem rd_ylong_prime_supp {T : ℝ} {p : ℕ} (hp : p.Prime) (R m : ℕ) (hm : m ∉ primeSet θ T) :
    rd (ylong T) p R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, -, he⟩ := mem_pairSet.mp hmem
    rcases cofactor hp (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he with
      ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hm (h2 ▸ hb)
    · exact hm (h2 ▸ ha)
  · rfl

theorem rd_ylong_one_supp {T : ℝ} (Dm m : ℕ) (hm : m ∉ pairGt T) : rd (ylong T) 1 Dm m = 0 := by
  simp [rd, ylong, hm]

theorem sum_filter_primeTwist {T : ℝ} (lo Dm : ℕ) (w : ℕ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ∑ n ∈ (Finset.Ioc lo ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm), w n • primeTwist ψ n =
      ∑ n ∈ primeSet θ T, if lo < n ∧ Nat.Coprime n Dm then
        (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
  have h1 : ∀ n, w n • primeTwist ψ n =
      if n.Prime then (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
    intro n; unfold primeTwist; split_ifs <;> simp [Complex.real_smul]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, primeSet, Krange, Finset.mem_Icc, BHB.ymol]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h4.one_lt.le, h2⟩, h4⟩, h1, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h5, h3⟩
    exact ⟨⟨⟨h5, h2⟩, h3⟩, h4⟩

theorem prime_case_sum {T : ℝ} (hT : 1 < T) {p R Dm : ℕ} (hp : p ∈ primeSet θ T) (hRD : Dm = R * p)
    (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (S : ℝ) (j : ℕ) :
    ∑ m ∈ primeSet θ T, (rd (ylong T) p R m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ((2 * cU T p / Real.log T : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Ioc ⌊T ^ βc / p⌋₊ ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) • primeTwist ψ n := by
  have pp := prime_of_mem_primeSet hp
  have hconv := sum_filter_primeTwist (T := T) ⌊T ^ βc / p⌋₊ Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have pm := prime_of_mem_primeSet hm
  have hL : 0 < Real.log T := Real.log_pos hT
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hlo : ⌊T ^ βc / p⌋₊ < m ↔ T ^ βc < ((p * m : ℕ) : ℝ) := by
    rw [Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le), div_lt_iff₀ hp0,
      Nat.cast_mul, mul_comm (m:ℝ)]
  have hcop : Nat.Coprime m Dm ↔ Nat.Coprime m R ∧ p ≠ m := by
    rw [hRD, Nat.coprime_mul_iff_right, Nat.coprime_primes pm pp]
    exact ⟨fun h => ⟨h.1, Ne.symm h.2⟩, fun h => ⟨h.1, Ne.symm h.2⟩⟩
  have hG := mem_pairGt_mul hp hm
  unfold rd ylong
  by_cases hc : ⌊T ^ βc / p⌋₊ < m ∧ Nat.Coprime m Dm
  · rw [if_pos hc]
    have hc' := hcop.mp hc.2
    rw [if_pos hc'.1, if_pos (hG.mpr ⟨hc'.2, hlo.mp hc.1⟩), (ycoef_mul hp hm hc'.2).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * m = j / S * m := by ring
    rw [e]
    push_cast
    field_simp
  · rw [if_neg hc, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hc
      exact ⟨hlo.mpr (hG.mp h2).2, hcop.mpr ⟨h1, (hG.mp h2).1⟩⟩
    · simp
    · simp

theorem one_case_sum {T : ℝ} (hT : 1 < T) (Dm : ℕ) (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {S : ℝ} (hS : 0 < S) (j : ℕ) :
    ∑ m ∈ pairGt T, (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ p ∈ primeSet θ T, ((if Nat.Coprime p Dm then 2 * cU T p / Real.log T else 0 : ℝ) : ℂ) *
        ψ (p : ZMod q) *
        ∑ n ∈ (Finset.Ioc (max p ⌊T ^ βc / p⌋₊) ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) • primeTwist ψ n := by
  set G : ℕ → ℂ := fun m => (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)
    with hGdef
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ↑((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2)) := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hx'
    dsimp only at hx hx' he
    rcases cofactor (prime_of_mem_primeSet hx.1.1) (prime_of_mem_primeSet hx'.1.1)
      (prime_of_mem_primeSet hx'.1.2) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · omega
  have hLHS : ∑ m ∈ pairGt T, G m = ∑ p ∈ primeSet θ T, ∑ n ∈ primeSet θ T,
      if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0 := by
    unfold pairGt
    rw [Finset.sum_filter]
    unfold pairSet
    rw [Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro p hp
  have pp := prime_of_mem_primeSet hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hconv := sum_filter_primeTwist (T := T) (max p ⌊T ^ βc / p⌋₊) Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have pn := prime_of_mem_primeSet hn
  have hL : 0 < Real.log T := Real.log_pos hT
  have hlo : max p ⌊T ^ βc / p⌋₊ < n ↔ p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) := by
    rw [max_lt_iff, Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le),
      div_lt_iff₀ hp0, Nat.cast_mul, mul_comm (n:ℝ)]
  by_cases hc : p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) ∧ Nat.Coprime p Dm ∧ Nat.Coprime n Dm
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos ⟨hlo.mpr ⟨h1, h2⟩, h4⟩]
    simp only [hGdef]
    unfold rd ylong
    rw [one_mul, if_pos (Nat.coprime_mul_iff_left.mpr ⟨h3, h4⟩), if_pos ((mem_pairGt_mul hp hn).mpr ⟨h1.ne, h2⟩),
      (ycoef_mul hp hn h1.ne).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * ((p * n : ℕ) : ℝ) = j / (S / p) * n := by
      push_cast; field_simp
    rw [e, Nat.cast_mul, map_mul]
    push_cast
    field_simp
  · have hL0 : (if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · simp only [hGdef]
        unfold rd
        rw [if_neg]
        · simp
        · intro hcop
          rw [Nat.coprime_mul_iff_left] at hcop
          exact hc ⟨h1, h2, hcop.1, hcop.2⟩
      · rfl
      · rfl
    rw [hL0]
    split_ifs with h3 h4
    · exact absurd ⟨(hlo.mp h4.1).1, (hlo.mp h4.1).2, h3, h4.2⟩ hc
    · simp
    · simp
    · simp

theorem TW0_dconv_fin {H : ℝ → ℝ} (hH : Adm H) {s t : ℕ} {B B' : ℝ} {u κ : ℕ → ℝ} (hu : DB s B u)
    (hκ : DB t B' κ) {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) (F : Finset ℕ)
    (hF : ∀ m ∉ F, u m = 0) :
    TW0 H (dconv u κ) c ψ = ∑' j : ℕ, (κ j : ℂ) * ψ (j : ZMod q) *
      ∑ m ∈ F, (u m : ℂ) * ψ (m : ZMod q) * (H (c * j * m) : ℂ) := by
  rw [dconv_comm]
  obtain ⟨hs, he⟩ := TW0_dconv hH hκ hu hc ψ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (κ v.1 : ℂ) * (u v.2 : ℂ) * ψ (v.1 : ZMod q) * ψ (v.2 : ZMod q) *
    (H (c * v.1 * v.2) : ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul (ψ.norm_le_one (v.1 : ZMod q)) (ψ.norm_le_one (v.2 : ZMod q))
      (norm_nonneg _) zero_le_one
    calc _ = (|κ v.1| * |u v.2| * |H (c * v.1 * v.2)|) *
          (‖ψ (v.1 : ZMod q)‖ * ‖ψ (v.2 : ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v) = _
  rw [hf.tsum_prod]
  apply tsum_congr
  intro j
  rw [tsum_eq_sum (s := F) (fun m hm => by simp [f, hF m hm]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [f]
  ring

theorem mem_primeSet_le {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : 1 ≤ p ∧ (p : ℝ) ≤ T ^ θ := by
  have h := (Finset.mem_filter.mp hp).1
  simp only [Krange, Finset.mem_Icc, BHB.ymol] at h
  have hT : 0 < T ^ θ ∨ T ^ θ ≤ 0 := lt_or_ge 0 (T ^ θ)
  refine ⟨h.1, ?_⟩
  rcases hT with hT | hT
  · exact (Nat.le_floor_iff hT.le).mp h.2
  · have : ⌊T ^ θ⌋₊ = 0 := Nat.floor_of_nonpos hT
    omega

theorem cU_abs_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp1 : 1 ≤ p) (hpT : (p : ℝ) ≤ T) : |cU T p| ≤ 1 := by
  have hL := Real.log_pos hT
  have hx0 : 0 ≤ Real.log p / Real.log T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hL.le
  have hx1 : Real.log p / Real.log T ≤ 1 :=
    (div_le_one hL).mpr (Real.log_le_log (by exact_mod_cast hp1) hpT)
  simp only [cU, vcoef]
  rw [abs_mul, abs_of_nonneg hx0]
  exact (mul_le_mul hx1 (fU_abs_le hx0 hx1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem sum_primeSet_inv_le {T : ℝ} (hT : 1 < T) :
    ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ 1 + Real.log T := by
  have h1 : ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, (1 : ℝ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  refine h1.trans ((sum_Icc_one_div_le_one_add_log _).trans ?_)
  have hT0 : 0 < T := by linarith
  have hθT : T ^ θ ≤ T := (Real.rpow_le_rpow_of_exponent_le hT.le θ_le_one).trans_eq (Real.rpow_one T)
  rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h0 | hpos
  · rw [h0]; simp; exact (Real.log_pos hT).le
  · have := Real.log_le_log (by exact_mod_cast hpos)
      ((Nat.floor_le (Real.rpow_nonneg hT0.le _)).trans hθT)
    linarith

theorem βc_eq : (1/20000000 : ℝ) + θ = βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem floor_le_lo {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) (hxT : x ≤ T ^ θ) :
    ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ ⌊T ^ βc / x⌋₊ := by
  apply Nat.floor_le_floor
  rw [le_div_iff₀ hx]
  calc T ^ (1/20000000 : ℝ) * x ≤ T ^ (1/20000000 : ℝ) * T ^ θ :=
        mul_le_mul_of_nonneg_left hxT (Real.rpow_nonneg hT.le _)
    _ = T ^ βc := by rw [← Real.rpow_add hT, βc_eq]

end L3

theorem scu_long {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      BHB.Arith.SCU θ H T A (BHB.Arith.dconv (ylong T) BHB.MT.kap2) (C / Real.log T ^ B) := by
  open BHB.Arith in
  obtain ⟨K, hK, hwin⟩ := L3.window A B hH
  obtain ⟨By, -, hyDB⟩ := ylong_DB
  refine ⟨16 * K, by positivity, ?_⟩
  have h2θ : (0:ℝ) < 1 - 2 * θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  filter_upwards [hwin, Filter.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop h2θ).eventually_ge_atTop (2 * π)] with T hW hT₁ hL1 hT2θ
  intro g r q ψ hg hr hq hqA hcap hψ
  have hT₀ : 0 < T := by linarith
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  rw [Real.rpow_natCast] at hqA
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  have hθT : T ^ θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le L3.θ_le_one).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hTS : T/(2*π) ≤ S :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)
  have h2θle : T^θ * T^θ ≤ T/(2*π) := by
    rw [← Real.rpow_add hT₀, le_div_iff₀ (by positivity)]
    have he : T^(θ+θ) * T^(1-2*θ) = T := by
      rw [← Real.rpow_add hT₀, show θ+θ+(1-2*θ) = 1 by ring, Real.rpow_one]
    calc T^(θ+θ) * (2*π) ≤ T^(θ+θ) * T^(1-2*θ) :=
          mul_le_mul_of_nonneg_left hT2θ (Real.rpow_nonneg hT₀.le _)
      _ = T := he
  have hU : (⌊T^θ⌋₊ : ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hpS (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ T^θ) : (⌊T^θ⌋₊:ℝ) * p ≤ S :=
    (mul_le_mul hU hp hp0 (Real.rpow_nonneg hT₀.le _)).trans (h2θle.trans hTS)
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv (ylong T) BHB.MT.kap2 hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (B : ℝ),
      DB s B (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    exact BHB.Arith.SC9.exists_DB_dconv (BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 _)
      ⟨2, _, HighPrime.reduced_kap2_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E₁ := 4 * K * S / L^(B+1) with hE₁
  set E₂ := 2 * K * S / L^(B+2) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hbound : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤
        (if d = 1 then E₁ else 0) + (if d.Prime then E₂ else 0) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    by_cases hd1' : d = 1
    ·
      subst hd1'
      rw [if_pos rfl, if_neg Nat.not_prime_one, add_zero, Nat.div_one]
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ (le_refl 1) (r*g)
      have hκ := HighPrime.reduced_kap2_DB hg r
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (pairGt T)
        (fun m hm => L3.rd_ylong_one_supp _ m hm)]
      let a : ℕ → ℂ := fun p =>
        ((if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ) : ℂ) * ψ (p : ZMod q)
      let lo : ℕ → ℕ := fun p => max p ⌊T ^ βc / p⌋₊
      have hwinp : ∀ p ∈ primeSet θ T,
          Summable (L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊) ∧
          ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤ K * (S/p) / L^(B+1) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        exact hW g r (r*g) q ψ (S/p) (lo p) hg hgT (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ
          (le_max_of_le_right (L3.floor_le_lo hT₀ hp0 hpθ))
          ((le_div_iff₀ hp0).mpr (hpS p hp0.le hpθ))
          ((div_le_self hS.le (by exact_mod_cast hp1)).trans hS₂)
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 g r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ pairGt T, (rd (ylong T) 1 (r*g) m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ p ∈ primeSet θ T, a p * L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.one_case_sum hT₁ (r*g) H ψ hS j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [a, lo, L3.blk]
        ring
      rw [tsum_congr hrw, Summable.tsum_finsetSum (fun p hp => (hwinp p hp).1.mul_left (a p))]
      simp_rw [tsum_mul_left]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ primeSet θ T,
          ‖a p * ∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤
            2 * K * S / L^(B+2) * (1 / p) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        have ha : ‖a p‖ ≤ 2 / L := by
          simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hψp := ψ.norm_le_one (p : ZMod q)
          have hα : |(if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ)| ≤ 2 / L := by
            split_ifs
            · rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
              exact div_le_div_of_nonneg_right (by
                linarith [L3.cU_abs_le hT₁ hp1 (hpθ.trans hθT)]) hL0.le
            · simp; positivity
          exact (mul_le_mul hα hψp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        rw [norm_mul]
        calc ‖a p‖ * ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖
            ≤ 2 / L * (K * (S/p) / L^(B+1)) :=
              mul_le_mul ha (hwinp p hp).2 (norm_nonneg _) (by positivity)
          _ = 2 * K * S / L^(B+2) * (1 / p) := by field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc 2 * K * S / L^(B+2) * ∑ p ∈ primeSet θ T, (1:ℝ) / p
          ≤ 2 * K * S / L^(B+2) * (2 * L) :=
            mul_le_mul_of_nonneg_left ((L3.sum_primeSet_inv_le hT₁).trans (by linarith))
              (by positivity)
        _ = E₁ := by rw [hE₁, pow_succ]; field_simp; ring
    by_cases hdp : d.Prime
    ·
      rw [if_neg hd1', if_pos hdp, zero_add]
      have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 (r*(g/d))
      have hκ := HighPrime.reduced_kap2_DB hgd r
      have hdθ : (d:ℝ) ≤ T ^ θ := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
      have hdS : d ∈ primeSet θ T := by
        refine Finset.mem_filter.mpr ⟨?_, hdp⟩
        simp only [Krange, Finset.mem_Icc, BHB.ymol]
        exact ⟨hd1, Nat.le_floor hdθ⟩
      have hRD : r * g = r * (g / d) * d := by rw [mul_assoc, Nat.div_mul_cancel hdg]
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (primeSet θ T)
        (fun m hm => L3.rd_ylong_prime_supp hdp _ m hm)]
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
      have hwd := hW (g/d) r (r*g) q ψ S ⌊T ^ βc / d⌋₊ hgd
        ((show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT)
        (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ (L3.floor_le_lo hT₀ hd0 hdθ)
        ((le_of_eq (mul_one _).symm).trans (hpS 1 zero_le_one (Real.one_le_rpow hT₁.le L3.θ_pos.le))) hS₂
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 (g/d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ primeSet θ T, (rd (ylong T) d (r*(g/d)) m : ℂ) * ψ (m : ZMod q) *
            (H (1 / S * j * m) : ℂ) =
          ((2 * cU T d / L : ℝ) : ℂ) * L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.prime_case_sum hT₁ hdS hRD H ψ S j]
        simp only [L3.blk]
        ring
      rw [tsum_congr hrw, tsum_mul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hβ : |2 * cU T d / L| ≤ 2 / L := by
        rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
        exact div_le_div_of_nonneg_right (by
          linarith [L3.cU_abs_le hT₁ hd1 (hdθ.trans hθT)]) hL0.le
      calc |2 * cU T d / L| * ‖∑' j, L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j‖
          ≤ 2 / L * (K * S / L^(B+1)) := mul_le_mul hβ hwd.2 (norm_nonneg _) (by positivity)
        _ = E₂ := by rw [hE₂]; field_simp; ring
    ·
      rw [if_neg hd1', if_neg hdp, add_zero]
      have hz : rd (ylong T) d (r*(g/d)) = fun _ => 0 :=
        funext (L3.rd_ylong_zero hT₁.le hg hgθ hdg hd1' hdp _)
      rw [hz]
      simp [TW0, dconv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr (by omega)),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((g.divisors.filter Nat.Prime).card : ℝ) ≤ 2 * L := by
    have h1 : (g.divisors.filter Nat.Prime).card ≤ g.primeFactors.card :=
      Finset.card_le_card (fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp2, Nat.dvd_of_mem_divisors hp1, by omega⟩)
    have h2 := L3.card_primeFactors_le_log g
    exact (show ((g.divisors.filter Nat.Prime).card : ℝ) ≤ Nat.log 2 g by
      exact_mod_cast h1.trans h2).trans (L3.natLog_le hT₁.le hgT)
  have hw : 1 ≤ BHB.Arith.wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg)))
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  calc E₁ + ((g.divisors.filter Nat.Prime).card : ℝ) * E₂ ≤ E₁ + 2 * L * E₂ := by gcongr
    _ = 8 * K * S / L^(B+1) := by rw [hE₁, hE₂]; field_simp; ring
    _ ≤ 8 * K * ((q:ℝ)*r*T) / L^B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L^B ≤ L^(B+1) := pow_le_pow_right₀ hL1 (Nat.le_succ B)
        have h2 : S * L^B ≤ ((q:ℝ)*r*T) * L^(B+1) := mul_le_mul hS₁ h1 (by positivity) (by positivity)
        nlinarith [h2, hK]
    _ ≤ _ := by
        rw [show 16 * K / L^B * BHB.Arith.wt g r * ((q:ℝ)*r*T) =
          (8 * K * ((q:ℝ)*r*T) / L^B) * (2 * BHB.Arith.wt g r) by ring]
        exact le_mul_of_one_le_right (by positivity) (by linarith)

end D9
end
end Src_D9_Long_SmallCond

section Src_D9_Long_Dev

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace LongDevAux

open BHB.Arith

def a1 (T : ℝ) : ℕ → ℝ := dconv (ylong T) BHB.MT.kap2

def zk (T : ℝ) (k n : ℕ) : ℝ := ylong T n * (Real.log n - Real.log k)

def lgf (M : ℕ) : ℝ := Real.log M

def a2 (T : ℝ) (k : ℕ) : ℕ → ℝ := dconv (zk T k) lgf

def Jk (w : Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  (∑' M : ℕ, (lgf M : ℂ) * wtwo w.h T (((M * n : ℕ) : ℝ) / k)) -
    ∑' M : ℕ, (lgf M : ℂ) * wmean w.h T (((M * n : ℕ) : ℝ) / k) (rmean k (M * n))

theorem dconv_eq_sum_S (S : Finset ℕ) (z G : ℕ → ℝ) (hz : ∀ n, n ∉ S → z n = 0)
    (hG : G 0 = 0) (u : ℕ) :
    dconv z G u = ∑ n ∈ S, if n ∣ u then z n * G (u / n) else 0 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [dconv_zero_right]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_pos (dvd_zero n), Nat.zero_div, hG, mul_zero]
  · rw [Asm.dconv_eq_sum_divisors', ← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mem_divisors.mpr ⟨hn.2, hu.ne'⟩
    · intro d hd hnot
      rw [hz d ?_, zero_mul]
      intro hS'
      exact hnot (Finset.mem_filter.mpr ⟨hS', Nat.dvd_of_mem_divisors hd⟩)

theorem pairGt_pos {T : ℝ} : ∀ n ∈ pairGt T, 0 < n :=
  fun _ hn => (LargeCondAux.pairSet_bounds (Finset.mem_filter.mp hn).1).1

theorem ylong_off {T : ℝ} : ∀ n, n ∉ pairGt T → ylong T n = 0 :=
  fun n hn => by unfold ylong; rw [if_neg hn]

theorem AV_split {T : ℝ} {k : ℕ} (hk : 0 < k) (u : ℕ) :
    longData.AV T k u = a1 T u + a2 T k u := by
  have hz2 : ∀ n, n ∉ pairGt T → zk T k n = 0 := fun n hn => by
    unfold zk; rw [ylong_off n hn, zero_mul]
  rw [a1, a2, dconv_eq_sum_S _ _ _ ylong_off (by simp [BHB.MT.kap2]) u,
    dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u, ← Finset.sum_add_distrib]
  show (∑ n ∈ pairGt T, if n ∣ u then longData.v T n * acoefV k n (u / n) else 0) = _
  refine Finset.sum_congr rfl fun n hn => ?_
  have hv : longData.v T n = ylong T n := rfl
  split_ifs with hnu
  · rw [hv, LowBand.PerKAux.acoefV_eq hk (pairGt_pos n hn)]
    unfold zk lgf
    ring
  · simp

theorem DB_lgf : DB 2 1 lgf := by
  refine LowBand.ArithAux.DB_congr (DB_lg (i := 1) (by norm_num)) fun n => ?_
  unfold lg lgf
  split_ifs with hn <;> simp [hn]

theorem DB_zk {T : ℝ} (hT : 1 < T) {k : ℕ} : DB 1 (2 * (1 + Real.log k)) (zk T k) := by
  intro n
  have hlk := Real.log_natCast_nonneg k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : zk T k 0 = 0 := by
      unfold zk; rw [LargeCondAux.ylong_zero T (by linarith), zero_mul]
    rw [h0, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one hn.ne', mul_one, pow_one]
    have hy := LargeCondAux.abs_ylong_le hT n
    have hln := Real.log_natCast_nonneg n
    have hd : |Real.log n - Real.log k| ≤ Real.log n + Real.log k := by
      rw [abs_le]; constructor <;> linarith
    unfold zk
    rw [abs_mul]
    calc |ylong T n| * |Real.log n - Real.log k| ≤ 2 * (Real.log n + Real.log k) :=
          mul_le_mul hy hd (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (1 + Real.log k) * (1 + Real.log n) := by nlinarith

theorem DB_kap2 : DB 2 1 BHB.MT.kap2 := by
  have hr : rd BHB.MT.kap2 1 1 = BHB.MT.kap2 := by funext m; simp [rd]
  simpa [hr] using HighPrime.reduced_kap2_DB (g := 1) (by decide) 1

theorem reindex_S {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (z G : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) {B : ℝ}
    (hB : 0 ≤ B) (hG : DB s B G) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ S, (z n : ℂ) * ∑' M : ℕ, (G M : ℂ) * W (M * n) =
      ∑' u : ℕ, ((∑ n ∈ S, if n ∣ u then z n * G (u / n) else 0 : ℝ) : ℂ) * W u := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ n ∈ S, Summable fun u : ℕ => (Asm.shiftSeq n G u : ℂ) * W u := by
    intro n hn
    have hDB := Asm.DB_shiftSeq hs hB hG (hS n hn)
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |Asm.shiftSeq n G u| * ‖W u‖
        ≤ |Asm.shiftSeq n G u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|Asm.shiftSeq n G u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
  calc ∑ n ∈ S, (z n : ℂ) * ∑' M : ℕ, (G M : ℂ) * W (M * n)
      = ∑ n ∈ S, ∑' u : ℕ, (z n : ℂ) * ((Asm.shiftSeq n G u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Asm.tsum_shiftSeq (hS n hn) G W, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ S, (z n : ℂ) * ((Asm.shiftSeq n G u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n hn => (hsum n hn).mul_left _).symm
    _ = _ := by
        refine tsum_congr fun u => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

theorem inner_eq (w : Weight) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    (∑' u : ℕ, (longData.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
      - ∑' u : ℕ, (longData.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) =
    (Dev w.h T (a1 T) k 1 + Dev w.h T (a1 T) k (-1)) +
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
  have hT0 : 0 < T := by linarith
  have hlk := Real.log_natCast_nonneg k
  have h1 : DB (2 + 2) (2 * 1) (a1 T) :=
    (LargeCondAux.ylong_DB_two hT).dconv DB_kap2 (by norm_num) (by norm_num)
  have h2' : DB (1 + 2) (2 * (1 + Real.log k) * 1) (a2 T k) :=
    (DB_zk hT).dconv DB_lgf (by positivity) (by norm_num)
  have h2 : DB (2 + 2) (2 * (1 + Real.log k) * 1) (a2 T k) :=
    h2'.mono (by norm_num) le_rfl (by positivity)
  have hAV : longData.AV T k = fun u => a1 T u + a2 T k u := funext (AV_split hk)
  have hDB : DB (2 + 2) (2 * 1 + 2 * (1 + Real.log k) * 1) (longData.AV T k) := by
    rw [hAV]; exact h1.add h2
  rw [Asm.tsum_wtwo_sub_tsum_wmean w hDB hk hT0, hAV, Asm.Dev_add w h1 h2 hk hT0 (Or.inl rfl),
    Asm.Dev_add w h1 h2 hk hT0 (Or.inr rfl)]
  have h3 := Asm.tsum_wtwo_sub_tsum_wmean w h2 hk hT0
  obtain ⟨C1, hW1⟩ := LowBand.ArithAux.wtwo_decay w hT0 hk
  obtain ⟨C2, hW2⟩ := LowBand.ArithAux.wmean_decay w hT0 hk
  have hS : ∀ n ∈ pairGt T, 1 ≤ n := pairGt_pos
  have hr1 := reindex_S hS (zk T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wtwo w.h T ((u : ℝ) / k)) hW1
  have hr2 := reindex_S hS (zk T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wmean w.h T ((u : ℝ) / k) (rmean k u)) hW2
  have hz2 : ∀ n, n ∉ pairGt T → zk T k n = 0 := fun n hn => by
    unfold zk; rw [ylong_off n hn, zero_mul]
  have ha2 : ∀ u, (∑ n ∈ pairGt T, if n ∣ u then zk T k n * lgf (u / n) else 0) = a2 T k u :=
    fun u => (dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u).symm
  simp only [ha2] at hr1 hr2
  have hlog : Dev w.h T (a2 T k) k 1 + Dev w.h T (a2 T k) k (-1) =
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
    rw [← h3, ← hr1, ← hr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Jk
    ring
  rw [← hlog]
  ring

theorem LinV_sub_MainV_eq (w : Weight) {T : ℝ} (hT : 1 < T) :
    longData.LinV w T - longData.MainV w T =
      ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
        (Dev w.h T (a1 T) k 1 + Dev w.h T (a1 T) k (-1)) +
      ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
        ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
  unfold GData.LinV GData.MainV
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Asm.mem_Krange hk).1
  rw [← mul_sub, inner_eq w hT hk1, mul_add]

theorem dev_bound_long (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, DevSum w.h θ T (a1 T) s ≤ C * T := by
  have hH := adm_hside w hs
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨M, T₀, j, hM, hdev⟩ := DevSum_le_of_SCU_LCU w hθ0 hθ1 hs
  obtain ⟨V, c, hV, hlarge⟩ := lcu_long hH
  let n := j + c + 1
  let A := 2 * n
  let B := 2 * A + j
  obtain ⟨U, hU, hsmall⟩ := scu_long hH A B
  have hε : 0 < eps θ := by unfold eps; linarith
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M * (U + 2 * V), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₀,
    eventually_ge_atTop T₁, hlarge, hsmall] with T he ht hT₁ hl hs'
  let L := Real.log T
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hL₀ : 0 < L := by linarith
  have ht' : 1 < T := (Real.log_pos_iff hT0.le).mp hL₀
  have hdb := (LargeCondAux.ylong_DB_two ht').dconv DB_kap2 (by norm_num) (by norm_num)
  have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have he' := hdev T ht _ _ _ A (U / L ^ B) (V * L ^ c) hdb hA (by positivity) (by positivity) hs' hl
  apply he'.trans
  have hxp : L ^ (2 * (A : ℝ)) = L ^ (2 * A) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L ^ (-((A : ℝ) / 2)) = (L ^ n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le, show (A : ℝ) / 2 = n by dsimp [A]; push_cast; ring, Real.rpow_natCast]
  have he₁ : L ^ j * (U / L ^ B * L ^ (2 * A)) = U := by
    dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L ^ j * (V * L ^ c * (L ^ n)⁻¹) = V / L := by
    dsimp only [n]; rw [pow_succ, pow_add]; field_simp
  have he₃ : L ^ j * (V * L ^ c * (T ^ (-eps θ) * L)) = V * (T ^ (-eps θ) * L ^ n) := by
    dsimp only [n]; rw [pow_succ, pow_add]; ring
  change M * T * L ^ j * (U / L ^ B * L ^ (2 * (A : ℝ)) +
    V * L ^ c * (L ^ (-((A : ℝ) / 2)) + T ^ (-eps θ) * L)) ≤ _
  rw [hxp, hxn]
  calc
    _ = M * T * (L ^ j * (U / L ^ B * L ^ (2 * A)) + L ^ j * (V * L ^ c * (L ^ n)⁻¹) +
          L ^ j * (V * L ^ c * (T ^ (-eps θ) * L))) := by ring
    _ = M * T * (U + V / L + V * (T ^ (-eps θ) * L ^ n)) := by rw [he₁, he₂, he₃]
    _ ≤ M * T * (U + V + V) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hV.le hL))
        (mul_le_of_le_one_right hV.le (hpow T hT₁))) (by positivity)
    _ = _ := by ring

theorem tsum_multiples {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∑' M : ℕ, (if d ∣ M then f M else 0) = ∑' j : ℕ, f (j * d) := by
  have hinj : Function.Injective fun j : ℕ => j * d :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab
  have hsupp : Function.support (fun M : ℕ => if d ∣ M then f M else 0)
      ⊆ Set.range fun j : ℕ => j * d := by
    intro M hM
    rw [Function.mem_support] at hM
    by_cases hdM : d ∣ M
    · obtain ⟨c, rfl⟩ := hdM
      exact ⟨c, Nat.mul_comm c d⟩
    · exact absurd (if_neg hdM) hM
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun j => ?_
  rw [if_pos (Dvd.intro_left j rfl)]

theorem R_bound (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, Squarefree K → K ≠ 1 → ∀ Y : ℝ,
    (K : ℝ) ≤ Y → |∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y)| ≤
      C * dtau 2 K ^ 2 * (1 + Real.log Y) := by
  obtain ⟨C1, hC1⟩ := smooth_one w
  obtain ⟨βL, CL, hCL⟩ := smooth_log w
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 1 le_rfl).2
  have hCL0 : 0 ≤ CL := by
    have h : 0 ≤ CL * (1 + Real.log 1) := (abs_nonneg _).trans (hCL 1 le_rfl).2
    simpa using h
  refine ⟨C1 + CL, by positivity, fun K hK hK1 Y hKY => ?_⟩
  have hK0 : K ≠ 0 := hK.ne_zero
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK0
  have hY1 : 1 ≤ Y := hK1'.trans hKY
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hφ0 : (0 : ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hK0)
  let f : ℕ → ℝ := fun M => Real.log M * BHB.MT.Hsym w.h (M / Y)
  have hfs : Summable f := (hCL Y hY1).1
  let F : ℕ → ℕ → ℝ := fun d M => if d ∣ M then f M else 0
  have hFs : ∀ d, Summable (F d) := fun d =>
    Summable.of_norm_bounded hfs.norm fun M => by
      simp only [F]; split_ifs <;> simp
  let A : ℝ := w.kap1 * Y * (Real.log Y + βL)
  let E : ℕ → ℝ := fun d => (∑' M : ℕ, F d M) - A / d
  have hE : ∀ d ∈ K.divisors, |E d| ≤ (C1 + CL) * (1 + Real.log Y) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdK : (d : ℝ) ≤ K := by exact_mod_cast Nat.divisor_le hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hZ1 : 1 ≤ Y / d := by rw [le_div_iff₀ hd0]; linarith
    obtain ⟨hs1, he1⟩ := hC1 (Y / d) hZ1
    obtain ⟨hsL, heL⟩ := hCL (Y / d) hZ1
    have hmult : ∑' M : ℕ, F d M = Real.log d * ∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)) +
        ∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d)) := by
      rw [show (∑' M : ℕ, F d M) = ∑' M : ℕ, (if d ∣ M then f M else 0) from rfl,
        tsum_multiples hd1 f, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add hsL]
      refine tsum_congr fun j => ?_
      have harg : ((j * d : ℕ) : ℝ) / Y = (j : ℝ) / (Y / d) := by
        push_cast; field_simp
      simp only [f]
      rw [harg]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [BHB.MT.Hsym_zero w]
      · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
        rw [Nat.cast_mul, Real.log_mul hj0 hd0.ne']
        ring
    have hEd : E d = Real.log d * ((∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d))) - w.kap1 * (Y / d)) +
        ((∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) -
          w.kap1 * (Y / d) * (Real.log (Y / d) + βL)) := by
      simp only [E, A]
      rw [hmult, Real.log_div hY0.ne' hd0.ne']
      generalize (∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d))) = S1
      generalize (∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) = SL
      field_simp
      ring
    have hld : Real.log d ≤ Real.log Y := Real.log_le_log hd0 (hdK.trans hKY)
    have hld0 : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hlZ : Real.log (Y / d) ≤ Real.log Y :=
      Real.log_le_log (by linarith) (div_le_self hY0.le (by exact_mod_cast hd1))
    rw [hEd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hld0]
    have h1 := mul_le_mul_of_nonneg_left he1 hld0
    have h2 : CL * (1 + Real.log (Y / d)) ≤ CL * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hCL0
    nlinarith

  have hexp : ∀ M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) * F d M := by
    intro M
    rw [rmean_ramanujan hK M, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [F, f]
    split_ifs <;> ring
  have hR : ∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) *
        (A / d + E d) := by
    rw [tsum_congr hexp, Summable.tsum_finsetSum (fun d _ => (hFs d).mul_left _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tsum_mul_left]
    simp only [E]
    ring
  have hmu : ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) = 0 := by
    rw [Nat.sum_div_divisors K (fun x => (ArithmeticFunction.moebius x : ℝ)),
      BHB.MT.SM1.sum_divisors_moebius, if_neg hK1]
  have hA : ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) *
      (A / d) = A / Nat.totient K * ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    field_simp
  have hR2 : ∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) * E d := by
    rw [hR]
    simp only [mul_add, Finset.sum_add_distrib, hA, hmu, mul_zero, zero_add]
  rw [hR2]
  have hKφ : (K : ℝ) / Nat.totient K ≤ dtau 2 K := div_totient_le (Nat.one_le_iff_ne_zero.mpr hK0)
  have hτ0 : 0 ≤ dtau 2 K := dtau_nonneg 2 K
  have hc : ∀ d ∈ K.divisors,
      |(d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d| ≤
        (K : ℝ) / Nat.totient K * ((C1 + CL) * (1 + Real.log Y)) := by
    intro d hd
    have hdK : (d : ℝ) ≤ K := by exact_mod_cast Nat.divisor_le hd
    have hμ : |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hφ0, Nat.abs_cast]
    have h1 : (d : ℝ) * |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ K := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d, abs_nonneg ((ArithmeticFunction.moebius (K / d) : ℝ))]
    exact mul_le_mul (div_le_div_of_nonneg_right h1 hφ0.le) (hE d hd) (abs_nonneg _) (by positivity)
  calc |∑ d ∈ K.divisors, (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d|
      ≤ ∑ d ∈ K.divisors, |(d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ K.divisors, (K : ℝ) / Nat.totient K * ((C1 + CL) * (1 + Real.log Y)) :=
        Finset.sum_le_sum hc
    _ = dtau 2 K * ((K : ℝ) / Nat.totient K) * ((C1 + CL) * (1 + Real.log Y)) := by
        rw [Finset.sum_const, nsmul_eq_mul, dtau_two]; ring
    _ ≤ dtau 2 K * dtau 2 K * ((C1 + CL) * (1 + Real.log Y)) := by gcongr
    _ = (C1 + CL) * dtau 2 K ^ 2 * (1 + Real.log Y) := by ring

theorem J_unit (w : Weight) (T : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) : Jk w T k n = 0 := by
  unfold Jk
  rw [sub_eq_zero]
  refine tsum_congr fun M => ?_
  obtain ⟨j, rfl⟩ := hkn
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hx : ((M * (k * j) : ℕ) : ℝ) / k = ((M * j : ℕ) : ℝ) := by
    push_cast; field_simp
  have hdvd : k ∣ M * (k * j) := Dvd.dvd.mul_left (Dvd.intro j rfl) M
  have hr : rmean k (M * (k * j)) = 1 := by
    unfold rmean
    rw [Nat.gcd_eq_left hdvd, Nat.div_self (by omega)]
    simp
  have h1 : BHB.e ((M * j : ℕ) : ℝ) = 1 := BHB.e_natCast _
  have h2 : BHB.e (-((M * j : ℕ) : ℝ)) = 1 := by
    have h := BHB.e_intCast (-((M * j : ℕ) : ℤ))
    rwa [Int.cast_neg, Int.cast_natCast] at h
  rw [hx, hr]
  unfold wtwo wmean
  rw [h1, h2]
  push_cast
  ring

theorem tsum_wtwo_eq_twist (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hY : 1 ≤ k * T / (2 * π * n)) :
    ∑' M : ℕ, (lgf M : ℂ) * wtwo w.h T (((M * n : ℕ) : ℝ) / k) =
      ReflectedLog.twist (hside w.h (-1)) (k * T / (2 * π * n)) (-((n : ℝ) / k)) +
      ReflectedLog.twist (hside w.h 1) (k * T / (2 * π * n)) ((n : ℝ) / k) := by
  have hm := adm_hside w (s := -1) (Or.inr rfl)
  have hp := adm_hside w (s := 1) (Or.inl rfl)
  unfold ReflectedLog.twist
  rw [← (ReflectedLog.twist_summable hm hY _).tsum_add (ReflectedLog.twist_summable hp hY _)]
  refine tsum_congr fun M => ?_
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : ((M * n : ℕ) : ℝ) / k = (M : ℝ) * ((n : ℝ) / k) := by push_cast; ring
  have harg : 2 * π * ((M : ℝ) * ((n : ℝ) / k)) / T = (M : ℝ) / (k * T / (2 * π * n)) := by
    field_simp
  simp only [wtwo, hside, hx, harg, Complex.real_smul, lgf, Int.cast_neg, Int.cast_one, neg_one_mul,
    one_mul, mul_neg]
  push_cast
  ring

theorem tsum_wmean_eq (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : Squarefree k) (hn : 1 ≤ n) :
    ∑' M : ℕ, (lgf M : ℂ) * wmean w.h T (((M * n : ℕ) : ℝ) / k) (rmean k (M * n)) =
      ((∑' M : ℕ, Real.log M * rmean (k / Nat.gcd n k) M *
        BHB.MT.Hsym w.h (M / (k * T / (2 * π * n))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun M => ?_
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have harg : 2 * π * (((M * n : ℕ) : ℝ) / k) / T = (M : ℝ) / (k * T / (2 * π * n)) := by
    push_cast; field_simp
  rw [BHB.MT.rmean_mul_right hk, wmean, harg, BHB.MT.Hsym, lgf]
  push_cast
  ring

theorem J_bound (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    Squarefree k → ¬ k ∣ n → (k : ℝ) ≤ k * T / (2 * π * n) →
    ‖Jk w T k n‖ ≤ C * (1 + Real.log (k * T / (2 * π * n))) *
      (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2) := by
  obtain ⟨Cm, hCm0, hCm⟩ := ReflectedLog.twisted_log (adm_hside w (s := -1) (Or.inr rfl))
  obtain ⟨Cp, hCp0, hCp⟩ := ReflectedLog.twisted_log (adm_hside w (s := 1) (Or.inl rfl))
  obtain ⟨CR, hCR0, hCR⟩ := R_bound w
  refine ⟨Cm + Cp + CR, by positivity, fun T hT k n hk hn hsq hkn hkY => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY1 : 1 ≤ k * T / (2 * π * n) := hk1.trans hkY
  have hlY : 0 ≤ Real.log (k * T / (2 * π * n)) := Real.log_nonneg hY1
  have hsin : Real.sin (π * ((n : ℝ) / k)) ≠ 0 := by
    have h := BHB.M2.sin_ne_zero_of_not_dvd hk (Nat.coprime_one_left k) hkn
    simpa only [Nat.cast_one, mul_one] using h
  have hsin' : Real.sin (π * (-((n : ℝ) / k))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((n : ℝ) / k)))| = |Real.sin (π * ((n : ℝ) / k))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hspos : 0 < |Real.sin (π * ((n : ℝ) / k))| := abs_pos.mpr hsin
  have hKdvd : k / Nat.gcd n k ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n k)
  have hKsq : Squarefree (k / Nat.gcd n k) := hsq.squarefree_of_dvd hKdvd
  have hK1 : k / Nat.gcd n k ≠ 1 := by
    intro h
    apply hkn
    have hg : Nat.gcd n k ∣ k := Nat.gcd_dvd_right n k
    have he : k = Nat.gcd n k := by
      have := Nat.div_mul_cancel hg
      rw [h, one_mul] at this
      exact this.symm
    rw [he]
    exact Nat.gcd_dvd_left n k
  have hKk : ((k / Nat.gcd n k : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k _
  have hτ : dtau 2 (k / Nat.gcd n k) ≤ dtau 2 k := dtau_dvd_le (by norm_num) hKdvd (by omega)
  have hτ0 : 0 ≤ dtau 2 (k / Nat.gcd n k) := dtau_nonneg 2 _
  have hτ2 : dtau 2 (k / Nat.gcd n k) ^ 2 ≤ dtau 2 k ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have hJ : Jk w T k n = ReflectedLog.twist (hside w.h (-1)) (k * T / (2 * π * n)) (-((n : ℝ) / k)) +
      ReflectedLog.twist (hside w.h 1) (k * T / (2 * π * n)) ((n : ℝ) / k) -
      ((∑' M : ℕ, Real.log M * rmean (k / Nat.gcd n k) M *
        BHB.MT.Hsym w.h (M / (k * T / (2 * π * n))) : ℝ) : ℂ) := by
    unfold Jk
    rw [tsum_wtwo_eq_twist w hT hk hn hY1, tsum_wmean_eq w hT hsq hn]
  rw [hJ]
  have h1 := hCm _ hY1 _ hsin'
  rw [habs] at h1
  have h2 := hCp _ hY1 _ hsin
  have h3 := hCR _ hKsq hK1 _ (hKk.trans hkY)
  refine (norm_sub_le (E := ℂ) _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (norm_add_le (E := ℂ) _ _) le_rfl).trans ?_
  set a := 1 + Real.log (k * T / (2 * π * n))
  set s := |Real.sin (π * ((n : ℝ) / k))|
  have ha : 0 ≤ a := by positivity
  have hu : 0 ≤ 1 / s := by positivity
  have hτk : 0 ≤ dtau 2 k ^ 2 := by positivity
  have e1 : Cm * a / s = Cm * a * (1 / s) := by ring
  have e2 : Cp * a / s = Cp * a * (1 / s) := by ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith [mul_nonneg (mul_nonneg hCR0 ha) (sub_nonneg.mpr hτ2), mul_nonneg (mul_nonneg hCm0 ha) hτk,
    mul_nonneg (mul_nonneg hCp0 ha) hτk, mul_nonneg (mul_nonneg hCR0 ha) hu]

theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoefP taper78 θ T k| ≤ 1 := by
  have hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dataU.P x| ≤ 1 := by
    intro x hx
    show |taper78 x| ≤ 1
    have e : taper78 x = 89 / 50 * x - 39 / 50 * x ^ 2 := by unfold taper78; norm_num
    rw [e, abs_le]
    obtain ⟨h0, h1⟩ := hx
    constructor <;> nlinarith
  exact LowBand.abs_b_le dataU hP hT hk

theorem log_part (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ C * T := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := J_bound w
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hε : (0 : ℝ) < 1 - 2 * θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 7
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hTε
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  have h2θ : T ^ θ * T ^ θ = T ^ (2 * θ) := LargeCondAux.rpow_theta_sq hT0
  have hTsplit : T ^ (1 - 2 * θ) * T ^ (2 * θ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (2 * θ) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (2 * θ) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (2 * θ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hS : ∀ n ∈ pairGt T, 1 ≤ n ∧ n ≤ ⌊T ^ (2 * θ)⌋₊ ∧ (n : ℝ) ≤ T ^ (2 * θ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := LargeCondAux.pairSet_bounds (Finset.mem_filter.mp hn).1
    rw [h2θ] at h2
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (2 * θ)⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Asm.mem_Krange hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (2 * θ)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((pairGt T).card : ℝ) ≤ M := by
    have hsub : pairGt T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : (pairGt T).card ≤ M)

  have hterm : ∀ k ∈ Krange θ T, ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by
    intro k hk
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hRHS : 0 ≤ dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsq : Squarefree k
    · have hb : |bcoefP taper78 θ T k / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk0]
        exact div_le_div_of_nonneg_right (abs_bcoef_le hT1 hk) hk0.le
      have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
      have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
      have hlk0 := Real.log_natCast_nonneg k
      have hn_bound : ∀ n ∈ pairGt T, ‖(zk T k n : ℂ) * Jk w T k n‖ ≤
          (if ¬ k ∣ n then 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2)
            else 0) := by
        intro n hn
        obtain ⟨hn1, _, hnT⟩ := hS n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        by_cases hkn : k ∣ n
        · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
        rw [if_pos hkn]
        have hpi : 0 < 2 * π * n := by positivity
        have hnT' : 2 * π * n ≤ T :=
          (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
        have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
          rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
        have h1 : (1 : ℝ) ≤ 2 * π * n := by
          have hp3 := Real.pi_gt_three
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc (1 : ℝ) ≤ 2 * π * 1 := by linarith
            _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
        have hYle : k * T / (2 * π * n) ≤ T * T := by
          rw [div_le_iff₀ hpi]
          calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
            _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
        have hYpos : 0 < k * T / (2 * π * n) := by positivity
        have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
          have h := Real.log_le_log hYpos hYle
          rw [Real.log_mul hT0.ne' hT0.ne'] at h
          linarith
        have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY
        have hz : |zk T k n| ≤ 2 * L := by
          have hln : Real.log n ≤ L := Real.log_le_log hn0 (hnT.trans h2θT)
          have hln0 := Real.log_natCast_nonneg n
          unfold zk
          rw [abs_mul]
          have hd : |Real.log n - Real.log k| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul (LargeCondAux.abs_ylong_le hT1 n) hd (abs_nonneg _) (by norm_num)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2 := by positivity
        calc |zk T k n| * ‖Jk w T k n‖
            ≤ (2 * L) * (CJ * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2)) :=
              mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogY hCJ0) hX)) (norm_nonneg _) (by positivity)
          _ = 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2) := by ring
      have hsp := ReflectedLog.label_spacing hk1 ((pairGt T).filter (fun n => ¬ k ∣ n))
        (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      have hcf : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
        (by exact_mod_cast Finset.card_filter_le _ _ : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ)
          ≤ (pairGt T).card).trans hcard
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hsum : ‖∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
          calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = 4 * L * M := by ring
        have h2 : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ) * dtau 2 k ^ 2 ≤
            M * dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
        have h3 : 6 * CJ * L ^ 2 * (4 * L * M + M * dtau 2 k ^ 2) ≤
            30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by
          have hA : 4 * L * M ≤ 4 * L * M * dtau 2 k ^ 2 :=
            le_mul_of_one_le_right (by positivity) hτ1
          have hB : M * dtau 2 k ^ 2 ≤ L * (M * dtau 2 k ^ 2) :=
            le_mul_of_one_le_left (by positivity) hL
          have hC : 0 ≤ 6 * CJ * L ^ 2 := by positivity
          calc 6 * CJ * L ^ 2 * (4 * L * M + M * dtau 2 k ^ 2)
              ≤ 6 * CJ * L ^ 2 * (4 * L * M * dtau 2 k ^ 2 + L * (M * dtau 2 k ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
            _ = 30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by ring
        refine le_trans ?_ h3
        exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
      calc |bcoefP taper78 θ T k / k| * ‖∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖
          ≤ 1 / k * (30 * CJ * L ^ 3 * M * dtau 2 k ^ 2) :=
            mul_le_mul hb hsum (norm_nonneg _) (by positivity)
        _ = dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by ring
    · have hb0 : bcoefP taper78 θ T k = 0 := LowBand.b_eq_zero_of_not_squarefree dataU hsq
      rw [hb0, zero_div, abs_zero, zero_mul]
      exact hRHS

  have hKsum : ∑ k ∈ Krange θ T, dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hK : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 7 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (2 * θ) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (2 * θ) = T * T ^ (-(1 - 2 * θ)) := by
      rw [← Real.rpow_one_add' hT0.le (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])]
      norm_num
    calc L ^ 7 * M ≤ L ^ 7 * T ^ (2 * θ) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - 2 * θ)) * L ^ 7) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange θ T, dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 3 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 3 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 7 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)

end LongDevAux

theorem dev_long (hRH : RiemannHypothesis) (w : BHB.Weight) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖longData.LinV w T - longData.MainV w T‖ ≤ C * T * Real.log T := by
  have _ := hRH
  obtain ⟨C₁, hC₁, h₁⟩ := LongDevAux.dev_bound_long w (s := 1) (Or.inl rfl)
  obtain ⟨C₂, hC₂, h₂⟩ := LongDevAux.dev_bound_long w (s := -1) (Or.inr rfl)
  obtain ⟨C₃, hC₃, h₃⟩ := LongDevAux.log_part w
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1)] with T h1 h2 h3 he
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  rw [LongDevAux.LinV_sub_MainV_eq w hT1]
  have hA : ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      (BHB.Arith.Dev w.h T (LongDevAux.a1 T) k 1 + BHB.Arith.Dev w.h T (LongDevAux.a1 T) k (-1))‖ ≤
      BHB.Arith.DevSum w.h θ T (LongDevAux.a1 T) 1 +
        BHB.Arith.DevSum w.h θ T (LongDevAux.a1 T) (-1) := by
    unfold BHB.Arith.DevSum
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (BHB.Arith.Asm.mem_Krange hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    have hb : |bcoefP taper78 θ T k / k| ≤ 1 / k := by
      rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (LongDevAux.abs_bcoef_le hT1 hk) hk0.le
    exact mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hCT : (C₁ + C₂ + C₃) * T ≤ (C₁ + C₂ + C₃) * T * Real.log T :=
    le_mul_of_one_le_right (by positivity) hL
  linarith [hA]

end D9
end
end Src_D9_Long_Dev

section Src_D9_Main

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace AsmAux

theorem norm_dir_le (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ‖∑ n ∈ S, (c n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ ∑ n ∈ S, |c n| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : -(1 / 2 + (t : ℂ) * I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    rw [Nat.cast_zero, Complex.zero_cpow hne, norm_zero]
    exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(1 / 2 + (t : ℂ) * I)).re = -(1 / 2) := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

theorem summable_cross (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly S c ρ)) *
        (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨C, hC⟩ := BHB.Red.norm_deriv_zeta_le
  refine BHB.Red.summable_zsum_of_poly w hT
    (F := fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (dirPoly S c s))
    (M := C * ((∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n|)) 1 fun ρ => ?_
  have hρ := BHB.Red.zero_eq hRH ρ
  have h := hC (ρ : ℂ).im
  rw [← hρ] at h
  have hB : ‖BmolP taper78 θ T ρ‖ ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| := by
    unfold BmolP
    rw [hρ]
    exact norm_dir_le _ _ _
  have hA : ‖dirPoly S c ρ‖ ≤ ∑ n ∈ S, |c n| := by
    unfold dirPoly
    rw [hρ]
    exact norm_dir_le _ _ _
  have hC0 : 0 ≤ C * (1 + |(ρ : ℂ).im|) := (norm_nonneg _).trans h
  show ‖deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly S c ρ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_one]
  calc ‖deriv riemannZeta ρ‖ * ‖BmolP taper78 θ T ρ‖ * ‖dirPoly S c ρ‖
      ≤ C * (1 + |(ρ : ℂ).im|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n| :=
        mul_le_mul (mul_le_mul h hB (norm_nonneg _) hC0) hA (norm_nonneg _)
          (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ = C * ((∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n|) * (1 + |(ρ : ℂ).im|) := by
        ring

theorem rpow_le_TL {C η T : ℝ} (hη : 0 < η) (hT : 3 ≤ T) :
    C * T ^ (1 - η) ≤ |C| * T * Real.log T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT
  have h1 : T ^ (1 - η) ≤ T := by
    calc T ^ (1 - η) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have h0 : 0 ≤ T ^ (1 - η) := Real.rpow_nonneg (by linarith) _
  have hCT : 0 ≤ |C| * T := mul_nonneg (abs_nonneg C) (by linarith)
  calc C * T ^ (1 - η) ≤ |C| * T ^ (1 - η) := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * T := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ ≤ |C| * T * Real.log T := by nlinarith

theorem lin_le_TL {C T : ℝ} (hT : 3 ≤ T) : C * T ≤ |C| * T * Real.log T := by
  have hL : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT
  have hCT : 0 ≤ |C| * T := mul_nonneg (abs_nonneg C) (by linarith)
  calc C * T ≤ |C| * T := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * T * Real.log T := by nlinarith

end AsmAux

end D9
end
end Src_D9_Main

section Src_D9_Constant

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ConstAux
open MertensAux

def pa : ℕ → List ℝ → ℝ → ℝ
  | _, [], _ => 0
  | n, c :: l, v => c * (v ^ (n + 1) / ((n:ℝ) + 1)) + pa (n + 1) l v

end ConstAux

end D9
end
end Src_D9_Constant

section Src_Distinct855_Main

noncomputable section
open Filter ComplexConjugate ShortProbe ShortProbe.RealResidual ReflectedStrip
open scoped BigOperators

namespace Distinct855

def shiftA : ℝ := 19837/39837

def Phi (T : ℝ) (z : ℂ) : ℝ :=
  phiPoly (shortPrimes T z).re (shortPrimes T z).im ((Kernel.probePsi T z).re + shiftA)
    (Kernel.probePsi T z).im (mollified T z).re (mollified T z).im

end Distinct855
end
end Src_Distinct855_Main

section Src_Distinct67_Basic

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

def LL (T : ℝ) : ℝ := Real.log T

def un (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

def MomentLimit (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f T z) v ∧
    |v - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T

def MomentNonneg (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f T z) v ∧
    -(ε * TMA.Dsc T) ≤ v

def DistinctBound (κ : ℝ) : Prop :=
  ∀ η > 0, ∃ w : TMA.HeightWeight, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * (1 - 1 / (Zeta23.zeroMult z : ℝ))) v ∧
    v ≤ (1 - κ + η) * TMA.Dsc T

def classInd (c : Fin 3) (m : ℕ) : ℝ :=
  match c with
  | 0 => if m = 1 then 1 else 0
  | 1 => if m = 2 then 1 else 0
  | 2 => if 3 ≤ m then 1 else 0

def classMu (c : Fin 3) : ℕ := c.val + 1

def classA (c : Fin 3) : ℝ :=
  match c with
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 0

theorem classInd_eq_zero_of_lt {c : Fin 3} {m : ℕ} (h : m < classMu c) : classInd c m = 0 := by
  fin_cases c <;> simp_all [classInd, classMu] <;> omega

theorem dsc_nonneg_of_one_le {T : ℝ} (hT : 1 ≤ T) : 0 ≤ TMA.Dsc T := by
  unfold TMA.Dsc
  have := Real.log_nonneg hT
  have : (0 : ℝ) ≤ T := by linarith
  positivity

namespace MomentLimit

variable {w : TMA.HeightWeight}

theorem congr {f g : ℝ → ℂ → ℝ} {c : ℝ} (h : ∀ T z, f T z = g T z) (hf : MomentLimit w f c) :
    MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε] with T ⟨v, hv, hb⟩
  exact ⟨v, by simpa only [h] using hv, hb⟩

theorem add {f g : ℝ → ℂ → ℝ} {a b : ℝ} (hf : MomentLimit w f a) (hg : MomentLimit w g b) :
    MomentLimit w (fun T z => f T z + g T z) (a + b) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with T ⟨v, hv, hbv⟩ ⟨u, hu, hbu⟩
  refine ⟨v + u, by simpa only [mul_add] using hv.add hu, ?_⟩
  have : v + u - w.kap1 * (a + b) * TMA.Dsc T =
      (v - w.kap1 * a * TMA.Dsc T) + (u - w.kap1 * b * TMA.Dsc T) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

theorem const_mul {f : ℝ → ℂ → ℝ} {a : ℝ} (c : ℝ) (hf : MomentLimit w f a) :
    MomentLimit w (fun T z => c * f T z) (c * a) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [hf (ε / (|c| + 1)) (div_pos hε hc), eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  refine ⟨c * v, by simpa only [mul_left_comm] using hv.mul_left c, ?_⟩
  have hD := dsc_nonneg_of_one_le hT
  have : c * v - w.kap1 * (c * a) * TMA.Dsc T = c * (v - w.kap1 * a * TMA.Dsc T) := by ring
  rw [this, abs_mul]
  calc |c| * |v - w.kap1 * a * TMA.Dsc T| ≤ |c| * (ε / (|c| + 1) * TMA.Dsc T) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = (|c| / (|c| + 1)) * (ε * TMA.Dsc T) := by ring
    _ ≤ 1 * (ε * TMA.Dsc T) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one hc]
        linarith
    _ = ε * TMA.Dsc T := one_mul _

theorem zero : MomentLimit w (fun _ _ => 0) 0 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  refine ⟨0, by simpa using hasSum_zero, ?_⟩
  simpa using mul_nonneg hε.le (dsc_nonneg_of_one_le hT)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, MomentLimit w (f i) (a i)) :
    MomentLimit w (fun T z => ∑ i ∈ s, f i T z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : MomentLimit w (fun _ _ => 0) 0)
  | insert b s hb ih =>
    have h := (hf b (Finset.mem_insert_self b s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hb]
    exact h.congr fun T z => by rw [Finset.sum_insert hb]

end MomentLimit

end Distinct67
end
end Src_Distinct67_Basic

section Src_Distinct67_Kernel

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

@[ext] structure Kern where
  f : (r : ℕ) → (Fin r → ℝ) → ℝ

namespace Kern

instance : Zero Kern := ⟨⟨fun _ _ => 0⟩⟩
instance : Add Kern := ⟨fun K L => ⟨fun r u => K.f r u + L.f r u⟩⟩
instance : Neg Kern := ⟨fun K => ⟨fun r u => -K.f r u⟩⟩
instance : Sub Kern := ⟨fun K L => ⟨fun r u => K.f r u - L.f r u⟩⟩
instance : SMul ℕ Kern := ⟨fun n K => ⟨fun r u => n • K.f r u⟩⟩
instance : SMul ℤ Kern := ⟨fun n K => ⟨fun r u => n • K.f r u⟩⟩
instance : SMul ℝ Kern := ⟨fun c K => ⟨fun r u => c * K.f r u⟩⟩

@[simp] theorem zero_f (r : ℕ) (u : Fin r → ℝ) : (0 : Kern).f r u = 0 := rfl
@[simp] theorem add_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) : (K + L).f r u = K.f r u + L.f r u := rfl
@[simp] theorem neg_f (K : Kern) (r : ℕ) (u : Fin r → ℝ) : (-K).f r u = -K.f r u := rfl
@[simp] theorem sub_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) : (K - L).f r u = K.f r u - L.f r u := rfl
@[simp] theorem smul_f (c : ℝ) (K : Kern) (r : ℕ) (u : Fin r → ℝ) : (c • K).f r u = c * K.f r u := rfl

theorem f_injective : Function.Injective Kern.f := fun _ _ h => Kern.ext h

instance : AddCommGroup Kern :=
  Function.Injective.addCommGroup Kern.f f_injective rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def restrict {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) : Fin S.card → ℝ :=
  fun i => u (S.orderEmbOfFin rfl i)

def star (K L : Kern) : Kern :=
  ⟨fun r u => ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ)⟩

def one : Kern := ⟨fun r _ => if r = 0 then 1 else 0⟩

instance : Mul Kern := ⟨star⟩
instance : One Kern := ⟨one⟩

theorem mul_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) :
    (K * L).f r u = ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ) := rfl

theorem one_f (r : ℕ) (u : Fin r → ℝ) : (1 : Kern).f r u = if r = 0 then 1 else 0 := rfl

theorem f_congr (K : Kern) {n m : ℕ} (h : n = m) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (huv : ∀ i, v i = u (Fin.cast h i)) : K.f n v = K.f m u := by
  subst h
  congr 1
  funext i
  simpa using huv i

theorem f_restrict_eq (K : Kern) {r n : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) (g : Fin n → Fin r)
    (hg : StrictMono g) (hmem : ∀ x, g x ∈ S) (hcard : S.card = n) :
    K.f S.card (restrict u S) = K.f n (u ∘ g) := by
  apply K.f_congr hcard
  intro i
  have hm : StrictMono (fun j : Fin S.card => g (Fin.cast hcard j)) := fun a b hab => hg (by exact hab)
  have h := Finset.orderEmbOfFin_unique (s := S) rfl (fun j => hmem (Fin.cast hcard j)) hm
  simp only [restrict, Function.comp]
  rw [← congrFun h i]

theorem f_restrict_univ (K : Kern) {r : ℕ} (u : Fin r → ℝ) :
    K.f (Finset.univ : Finset (Fin r)).card (restrict u Finset.univ) = K.f r u :=
  K.f_restrict_eq u Finset.univ id strictMono_id (fun x => Finset.mem_univ x) (Finset.card_fin r)

theorem f_restrict_restrict (K : Kern) {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r))
    (S' : Finset (Fin S.card)) :
    K.f S'.card (restrict (restrict u S) S') =
      K.f (S'.map (S.orderEmbOfFin rfl).toEmbedding).card
        (restrict u (S'.map (S.orderEmbOfFin rfl).toEmbedding)) := by
  symm
  refine K.f_restrict_eq u _ (fun i => S.orderEmbOfFin rfl (S'.orderEmbOfFin rfl i)) ?_ ?_ (Finset.card_map _)
  · exact (S.orderEmbOfFin rfl).strictMono.comp (S'.orderEmbOfFin rfl).strictMono
  · intro x
    exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)

theorem map_compl_eq {r : ℕ} (S : Finset (Fin r)) (S' : Finset (Fin S.card)) :
    (S'ᶜ).map (S.orderEmbOfFin rfl).toEmbedding = S \ S'.map (S.orderEmbOfFin rfl).toEmbedding := by
  rw [Finset.compl_eq_univ_sdiff, Finset.map_sdiff, Finset.map_orderEmbOfFin_univ]

theorem sum_map_univ {β : Type*} [AddCommMonoid β] {r : ℕ} (S : Finset (Fin r)) (F : Finset (Fin r) → β) :
    ∑ S' : Finset (Fin S.card), F (S'.map (S.orderEmbOfFin rfl).toEmbedding) = ∑ A ∈ S.powerset, F A := by
  set e := S.orderEmbOfFin rfl
  have hrange : ∀ x ∈ S, ∃ y, e y = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine Finset.sum_nbij' (fun S' => S'.map e.toEmbedding) (fun A => Finset.univ.filter (fun y => e y ∈ A))
    ?_ ?_ ?_ ?_ ?_
  · intro S' _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro A _; exact Finset.mem_univ _
  · intro S' _
    ext y
    simp
  · intro A hA
    rw [Finset.mem_powerset] at hA
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hrange x (hA hx)
      exact ⟨y, hx, rfl⟩
  · intro _ _; rfl

theorem mul_comm' (K L : Kern) : K * L = L * K := by
  ext r u
  simp only [mul_f]
  refine Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ (fun S => ?_)
  simp only [Equiv.coe_fn_mk]
  rw [compl_compl]
  ring

theorem one_mul' (K : Kern) : 1 * K = K := by
  ext r u
  rw [mul_f, Finset.sum_eq_single ∅]
  · rw [one_f, if_pos (by simp), _root_.one_mul, Finset.compl_empty, f_restrict_univ]
  · intro S _ hS
    rw [one_f, if_neg (by simpa using hS), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_one' (K : Kern) : K * 1 = K := by rw [mul_comm', one_mul']

theorem mul_assoc' (K L M : Kern) : K * L * M = K * (L * M) := by
  ext r u
  simp only [mul_f, Finset.sum_mul]
  have hL : ∀ S : Finset (Fin r), ∑ S' : Finset (Fin S.card),
      K.f S'.card (restrict (restrict u S) S') * L.f S'ᶜ.card (restrict (restrict u S) S'ᶜ) *
        M.f Sᶜ.card (restrict u Sᶜ) =
      ∑ A ∈ S.powerset, K.f A.card (restrict u A) * L.f (S \ A).card (restrict u (S \ A)) *
        M.f Sᶜ.card (restrict u Sᶜ) := by
    intro S
    rw [← sum_map_univ S (fun A => K.f A.card (restrict u A) * L.f (S \ A).card (restrict u (S \ A)) *
        M.f Sᶜ.card (restrict u Sᶜ))]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [f_restrict_restrict, f_restrict_restrict L, map_compl_eq]
  have hR : ∀ A : Finset (Fin r), ∑ B' : Finset (Fin Aᶜ.card),
      K.f A.card (restrict u A) * (L.f B'.card (restrict (restrict u Aᶜ) B') *
        M.f B'ᶜ.card (restrict (restrict u Aᶜ) B'ᶜ)) =
      ∑ B ∈ Aᶜ.powerset, K.f A.card (restrict u A) * (L.f B.card (restrict u B) *
        M.f (Aᶜ \ B).card (restrict u (Aᶜ \ B))) := by
    intro A
    rw [← sum_map_univ Aᶜ (fun B => K.f A.card (restrict u A) * (L.f B.card (restrict u B) *
        M.f (Aᶜ \ B).card (restrict u (Aᶜ \ B))))]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [f_restrict_restrict L, f_restrict_restrict M, map_compl_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun S _ => hL S), Finset.sum_congr rfl (fun A _ => hR A)]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun A => Finset.univ.filter (fun S => A ⊆ S))
    (fun S A => by simp)]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_nbij' (fun S => S \ A) (fun B => A ∪ B) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_sdiff] at hx
    simpa using hx.2
  · intro B _
    simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.union_sdiff_of_subset hS
  · intro B hB
    rw [Finset.mem_powerset] at hB
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro hx
      refine ⟨Or.inr hx, fun hA => ?_⟩
      have := hB hx
      simp at this
      exact this hA
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have : Aᶜ \ (S \ A) = Sᶜ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro ⟨h1, h2⟩ hS'
        exact h2 ⟨hS', h1⟩
      · intro hx
        exact ⟨fun h => hx (hS h), fun h => hx h.1⟩
    rw [this]
    ring

instance instCommRing : CommRing Kern :=
  { (inferInstance : AddCommGroup Kern) with
    mul := star
    one := one
    left_distrib := fun K L M => by
      ext r u
      simp only [mul_f, add_f, mul_add, Finset.sum_add_distrib]
    right_distrib := fun K L M => by
      ext r u
      simp only [mul_f, add_f, add_mul, Finset.sum_add_distrib]
    zero_mul := fun K => by
      ext r u
      simp [mul_f]
    mul_zero := fun K => by
      ext r u
      simp [mul_f]
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    mul_comm := mul_comm' }

instance : Module ℝ Kern :=
  Function.Injective.module ℝ (⟨⟨Kern.f, rfl⟩, fun _ _ => rfl⟩ : Kern →+ ((r : ℕ) → (Fin r → ℝ) → ℝ))
    f_injective (fun _ _ => rfl)

instance : Algebra ℝ Kern :=
  Algebra.ofModule
    (fun c K L => by
      ext r u
      simp only [smul_f]
      change (c • K * L).f r u = c * (K * L).f r u
      simp only [mul_f, smul_f, Finset.mul_sum, mul_assoc])
    (fun c K L => by
      ext r u
      simp only [smul_f]
      change (K * (c • L)).f r u = c * (K * L).f r u
      simp only [mul_f, smul_f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

def dilate (ψ : ℝ) (K : Kern) : Kern := ⟨fun r u => ψ⁻¹ ^ r * K.f r (fun i => u i / ψ)⟩

def single (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Kern :=
  ⟨fun r u => if h : r = d then F (fun i => u (Fin.cast h.symm i)) else 0⟩

end Kern

structure FnRegular {r : ℕ} (F : (Fin r → ℝ) → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C : ℝ, ∀ u, |F u| ≤ C
  supp : ∃ R : ℝ, ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R
  ae_cont : ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), ContinuousAt F u

def FnSymm {r : ℕ} (F : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (u : Fin r → ℝ), F (u ∘ σ) = F u

namespace Kern

structure Regular (K : Kern) : Prop where
  deg : ∃ R : ℕ, ∀ r, R < r → ∀ u, K.f r u = 0
  reg : ∀ r, FnRegular (K.f r)
  symm : ∀ r, FnSymm (K.f r)

def LenLE (K : Kern) (h : ℝ) : Prop := ∀ r u, K.f r u ≠ 0 → ∑ i, u i ≤ h

end Kern

namespace FnRegular

variable {r : ℕ}

theorem add {F G : (Fin r → ℝ) → ℝ} (hF : FnRegular F) (hG : FnRegular G) : FnRegular (fun u => F u + G u) where
  meas := hF.meas.add hG.meas
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    obtain ⟨D, hD⟩ := hG.bdd
    exact ⟨C + D, fun u => (abs_add_le _ _).trans (add_le_add (hC u) (hD u))⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    obtain ⟨R', hR'⟩ := hG.supp
    refine ⟨max R R', fun u hu i => ?_⟩
    by_cases h : F u = 0
    · have : G u ≠ 0 := by simpa [h] using hu
      exact ⟨(hR' u this i).1, (hR' u this i).2.trans (le_max_right _ _)⟩
    · exact ⟨(hR u h i).1, (hR u h i).2.trans (le_max_left _ _)⟩
  ae_cont := (hF.ae_cont.and hG.ae_cont).mono fun _ h => h.1.add h.2

theorem const_mul {F : (Fin r → ℝ) → ℝ} (c : ℝ) (hF : FnRegular F) : FnRegular (fun u => c * F u) where
  meas := hF.meas.const_mul c
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    exact ⟨|c| * C, fun u => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    exact ⟨R, fun u hu => hR u (right_ne_zero_of_mul hu)⟩
  ae_cont := hF.ae_cont.mono fun _ h => h.const_mul c

theorem zero : FnRegular (fun _ : Fin r → ℝ => (0 : ℝ)) where
  meas := measurable_const
  bdd := ⟨0, fun _ => by simp⟩
  supp := ⟨0, fun _ h => absurd rfl h⟩
  ae_cont := Filter.Eventually.of_forall fun _ => continuousAt_const

theorem const_zero (c : ℝ) : FnRegular (fun _ : Fin 0 → ℝ => c) where
  meas := measurable_const
  bdd := ⟨|c|, fun _ => le_rfl⟩
  supp := ⟨0, fun _ _ i => i.elim0⟩
  ae_cont := Filter.Eventually.of_forall fun _ => continuousAt_const

end FnRegular

theorem FnSymm.add {r : ℕ} {F G : (Fin r → ℝ) → ℝ} (hF : FnSymm F) (hG : FnSymm G) :
    FnSymm (fun u => F u + G u) := fun σ u => by simp only [hF σ u, hG σ u]

theorem FnSymm.const_mul {r : ℕ} {F : (Fin r → ℝ) → ℝ} (c : ℝ) (hF : FnSymm F) :
    FnSymm (fun u => c * F u) := fun σ u => by simp only [hF σ u]

namespace Kern

theorem Regular.add {K L : Kern} (hK : K.Regular) (hL : L.Regular) : (K + L).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    obtain ⟨R', hR'⟩ := hL.deg
    exact ⟨max R R', fun r hr u => by
      simp [hR r (lt_of_le_of_lt (le_max_left _ _) hr) u, hR' r (lt_of_le_of_lt (le_max_right _ _) hr) u]⟩
  reg r := (hK.reg r).add (hL.reg r)
  symm r := (hK.symm r).add (hL.symm r)

theorem Regular.smul {K : Kern} (c : ℝ) (hK : K.Regular) : (c • K).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    exact ⟨R, fun r hr u => by simp [hR r hr u]⟩
  reg r := (hK.reg r).const_mul c
  symm r := (hK.symm r).const_mul c

theorem regular_zero : (0 : Kern).Regular where
  deg := ⟨0, fun _ _ _ => rfl⟩
  reg _ := FnRegular.zero
  symm _ := fun _ _ => rfl

theorem regular_one : (1 : Kern).Regular where
  deg := ⟨0, fun r hr u => by rw [one_f, if_neg (by omega)]⟩
  reg r := by
    by_cases h : r = 0
    · subst h
      exact FnRegular.const_zero 1
    · have : (1 : Kern).f r = fun _ => 0 := funext fun u => by rw [one_f, if_neg h]
      rw [this]
      exact FnRegular.zero
  symm _ := fun _ _ => rfl

theorem Regular.sum {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    (∑ i ∈ s, K i).Regular := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a s)).add (ih fun i hi => hK i (Finset.mem_insert_of_mem hi))

def restrictLin {r : ℕ} (S : Finset (Fin r)) : (Fin r → ℝ) →ₗ[ℝ] (Fin S.card → ℝ) :=
  LinearMap.funLeft ℝ ℝ (S.orderEmbOfFin rfl)

theorem restrict_continuous {r : ℕ} (S : Finset (Fin r)) : Continuous fun u : Fin r → ℝ => restrict u S :=
  continuous_pi fun _ => continuous_apply _

theorem restrict_measurable {r : ℕ} (S : Finset (Fin r)) : Measurable fun u : Fin r → ℝ => restrict u S :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem ae_restrict_of_ae {r : ℕ} (S : Finset (Fin r)) {p : (Fin S.card → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin S.card → ℝ)), p v) :
    ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), p (restrict u S) := by
  have hsurj : Function.Surjective (restrictLin S) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (S.orderEmbOfFin rfl).injective
  obtain ⟨c, -, hc⟩ := (restrictLin S).exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin r → ℝ)) (volume : Measure (Fin S.card → ℝ)) hsurj
  have hq : Measure.QuasiMeasurePreserving (restrictLin S) (volume : Measure (Fin r → ℝ))
      (volume : Measure (Fin S.card → ℝ)) :=
    ⟨(restrictLin S).continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp

theorem f_restrict_eq_of_injective (K : Kern) {r n : ℕ} (hs : FnSymm (K.f n)) (u : Fin r → ℝ)
    (T : Finset (Fin r)) (g : Fin n → Fin r) (hg : Function.Injective g) (hmem : ∀ x, g x ∈ T)
    (hcard : T.card = n) : K.f T.card (restrict u T) = K.f n (u ∘ g) := by
  have hbij : Function.Bijective (fun i : Fin n => (⟨g i, hmem i⟩ : T)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => hg (congrArg Subtype.val h), ?_⟩
    simp [hcard]
  let τ : Equiv.Perm (Fin n) := (Equiv.ofBijective _ hbij).trans (T.orderIsoOfFin hcard).symm.toEquiv
  have hτ : ∀ i, T.orderEmbOfFin hcard (τ i) = g i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [τ]
  rw [K.f_restrict_eq u T (T.orderEmbOfFin hcard) (T.orderEmbOfFin hcard).strictMono
    (fun x => Finset.orderEmbOfFin_mem _ _ _) hcard, ← hs τ (u ∘ T.orderEmbOfFin hcard)]
  congr 1
  funext i
  simp [hτ]

theorem Regular.mul {K L : Kern} (hK : K.Regular) (hL : L.Regular) : (K * L).Regular where
  deg := by
    obtain ⟨RK, hRK⟩ := hK.deg
    obtain ⟨RL, hRL⟩ := hL.deg
    refine ⟨RK + RL, fun r hr u => ?_⟩
    rw [mul_f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h
    by_cases hS : RK < S.card
    · rw [hRK _ hS, zero_mul]
    · rw [hRL _ (by omega), mul_zero]
  reg r := by
    have hfun : (K * L).f r = fun u =>
        ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ) :=
      funext fun u => mul_f K L r u
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun]
      exact Finset.measurable_sum _ fun S _ =>
        ((hK.reg _).meas.comp (restrict_measurable S)).mul ((hL.reg _).meas.comp (restrict_measurable Sᶜ))
    · choose CK hCK using fun k => (hK.reg k).bdd
      choose CL hCL using fun k => (hL.reg k).bdd
      refine ⟨∑ S : Finset (Fin r), CK S.card * CL Sᶜ.card, fun u => ?_⟩
      rw [mul_f]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hCK _ _) (hCL _ _) (abs_nonneg _) ((abs_nonneg _).trans (hCK _ (restrict u S)))
    · choose RK hRK using fun k => (hK.reg k).supp
      choose RL hRL using fun k => (hL.reg k).supp
      refine ⟨∑ k ∈ Finset.range (r + 1), (|RK k| + |RL k|), fun u hu i => ?_⟩
      rw [mul_f] at hu
      obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hK0 := left_ne_zero_of_mul hS
      have hL0 := right_ne_zero_of_mul hS
      have hle : ∀ k, k ≤ r → |RK k| + |RL k| ≤ ∑ k ∈ Finset.range (r + 1), (|RK k| + |RL k|) :=
        fun k hk => Finset.single_le_sum (f := fun k => |RK k| + |RL k|) (fun k _ => by positivity)
          (Finset.mem_range.mpr (by omega))
      have hcS : S.card ≤ r := by simpa using Finset.card_le_univ S
      have hcS' : Sᶜ.card ≤ r := by simpa using Finset.card_le_univ Sᶜ
      by_cases hi : i ∈ S
      · have hj : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
          rw [← Finset.coe_orderIsoOfFin_apply]; simp
        have h1 := hRK _ _ hK0 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        simp only [restrict, hj] at h1
        exact ⟨h1.1, h1.2.trans ((le_abs_self _).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (hle _ hcS)))⟩
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hj : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hi'⟩) = i := by
          rw [← Finset.coe_orderIsoOfFin_apply]; simp
        have h1 := hRL _ _ hL0 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hi'⟩)
        simp only [restrict, hj] at h1
        exact ⟨h1.1, h1.2.trans ((le_abs_self _).trans
          ((le_add_of_nonneg_left (abs_nonneg _)).trans (hle _ hcS')))⟩
    · have hterm : ∀ S : Finset (Fin r), ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)),
          ContinuousAt (fun u => K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ)) u := by
        intro S
        filter_upwards [ae_restrict_of_ae S (hK.reg S.card).ae_cont,
          ae_restrict_of_ae Sᶜ (hL.reg Sᶜ.card).ae_cont] with u h1 h2
        exact (h1.comp (restrict_continuous S).continuousAt).mul
          (h2.comp (restrict_continuous Sᶜ).continuousAt)
      filter_upwards [Filter.eventually_all.mpr hterm] with u hu
      rw [hfun]
      exact tendsto_finsetSum _ fun S _ => hu S
  symm r := by
    intro σ u
    rw [mul_f, mul_f]
    refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ (fun S => ?_)
    rw [Equiv.finsetCongr_apply]
    have e1 : K.f (S.map σ.toEmbedding).card (restrict u (S.map σ.toEmbedding)) =
        K.f S.card (restrict (u ∘ σ) S) :=
      K.f_restrict_eq_of_injective (hK.symm _) u _ (fun j => σ (S.orderEmbOfFin rfl j))
        (σ.injective.comp (S.orderEmbOfFin rfl).injective)
        (fun j => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)) (Finset.card_map _)
    have e2 : L.f (S.map σ.toEmbedding)ᶜ.card (restrict u (S.map σ.toEmbedding)ᶜ) =
        L.f Sᶜ.card (restrict (u ∘ σ) Sᶜ) := by
      refine L.f_restrict_eq_of_injective (hL.symm _) u _ (fun j => σ (Sᶜ.orderEmbOfFin rfl j))
        (σ.injective.comp (Sᶜ.orderEmbOfFin rfl).injective) (fun j => ?_) ?_
      · have hj := Finset.orderEmbOfFin_mem Sᶜ rfl j
        rw [Finset.mem_compl] at hj ⊢
        rw [Finset.mem_map_equiv]
        simpa using hj
      · rw [Finset.card_compl, Finset.card_compl, Finset.card_map]
    rw [e1, e2]

theorem regular_single (d : ℕ) {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hs : FnSymm F) :
    (single d F).Regular where
  deg := ⟨d, fun r hr u => by
    simp only [single]
    rw [dif_neg (by omega)]⟩
  reg r := by
    by_cases h : r = d
    · subst h
      have : (single r F).f r = F := funext fun u => by simp [single]
      rw [this]
      exact hF
    · have : (single d F).f r = fun _ => 0 := funext fun u => by simp [single, h]
      rw [this]
      exact FnRegular.zero
  symm r := by
    by_cases h : r = d
    · subst h
      have : (single r F).f r = F := funext fun u => by simp [single]
      rw [this]
      exact hs
    · have : (single d F).f r = fun _ => 0 := funext fun u => by simp [single, h]
      rw [this]
      exact fun _ _ => rfl

theorem dilate_add (ψ : ℝ) (K L : Kern) : (K + L).dilate ψ = K.dilate ψ + L.dilate ψ := by
  ext r u
  simp [dilate, mul_add]

theorem dilate_smul (ψ c : ℝ) (K : Kern) : (c • K).dilate ψ = c • K.dilate ψ := by
  ext r u
  simp only [dilate, smul_f]
  ring

theorem dilate_zero (ψ : ℝ) : (0 : Kern).dilate ψ = 0 := by
  ext r u
  simp [dilate]

theorem dilate_mul (ψ : ℝ) (K L : Kern) : (K * L).dilate ψ = K.dilate ψ * L.dilate ψ := by
  ext r u
  simp only [dilate, mul_f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h
  have hp : ψ⁻¹ ^ r = ψ⁻¹ ^ S.card * ψ⁻¹ ^ Sᶜ.card := by rw [← pow_add, h]
  rw [hp]
  show ψ⁻¹ ^ S.card * ψ⁻¹ ^ Sᶜ.card *
      (K.f S.card (restrict (fun i => u i / ψ) S) * L.f Sᶜ.card (restrict (fun i => u i / ψ) Sᶜ)) =
    ψ⁻¹ ^ S.card * K.f S.card (restrict (fun i => u i / ψ) S) *
      (ψ⁻¹ ^ Sᶜ.card * L.f Sᶜ.card (restrict (fun i => u i / ψ) Sᶜ))
  ring

end Kern

theorem integrableOn_Ici_of_bdd {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Set.Ici (0 : Fin n → ℝ)))) {C R : ℝ}
    (hbd : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ R) → |G x| ≤ C) (hsupp : ∀ x, G x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    IntegrableOn G (Set.Ici (0 : Fin n → ℝ)) := by
  set B : Set (Fin n → ℝ) := Set.Icc 0 (fun _ => R)
  have hmem : ∀ x, x ∈ B ↔ ∀ i, 0 ≤ x i ∧ x i ≤ R := fun x => by
    simp only [B, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hgi : Integrable (B.indicator fun _ => C) :=
    (integrableOn_const (μ := volume) (s := B) (C := C) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi.restrict hG (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
    exact hbd x ((hmem x).mp hx)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx ((hmem x).mpr (hsupp x h))
    rw [Set.indicator_of_notMem hx, h0, norm_zero]

theorem integrableOn_prod_mul {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ}
    (hC : ∀ u, |H u| ≤ C) (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => (∏ i, u i) * H u) (Set.Ici (0 : Fin n → ℝ)) := by
  refine integrableOn_Ici_of_bdd (C := |R| ^ n * C) (R := R)
    ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul hH).aestronglyMeasurable
    (fun x hx => ?_) (fun x hx => hR x (right_ne_zero_of_mul hx))
  rw [abs_mul, Finset.abs_prod]
  have h1 : ∏ i, |x i| ≤ |R| ^ n := by
    calc ∏ i, |x i| ≤ ∏ _i : Fin n, |R| :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
            rw [abs_of_nonneg (hx i).1]
            exact (hx i).2.trans (le_abs_self R)
      _ = |R| ^ n := by simp [Finset.prod_const]
  exact mul_le_mul h1 (hC x) (abs_nonneg _) (pow_nonneg (abs_nonneg R) n)

def pairT1 (A C : Kern) (r : ℕ) (u : Fin r → ℝ) : ℝ := (∏ i, u i) * (A.f r u * C.f r u)

def pairT2 (A C : Kern) (r : ℕ) (w : Fin (r + 1) → ℝ) : ℝ :=
  (∏ i, w i) * (A.f (r + 1) w * C.f r (Fin.init w) + A.f r (Fin.init w) * C.f (r + 1) w)

def pairTerm (A C : Kern) (r : ℕ) : ℝ :=
  (r.factorial : ℝ)⁻¹ *
    ((∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u) - ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w)

def pairing (A C : Kern) : ℝ := ∑' r : ℕ, pairTerm A C r

theorem pairing_comm (A C : Kern) : pairing A C = pairing C A := by
  unfold pairing pairTerm pairT1 pairT2
  congr 1
  ext r
  congr 2
  · congr 1
    ext u
    ring
  · congr 1
    ext w
    ring

theorem pairTerm_eq_zero_of_deg {A : Kern} (C : Kern) {R : ℕ} (hR : ∀ r, R < r → ∀ u, A.f r u = 0) {r : ℕ}
    (hr : R < r) : pairTerm A C r = 0 := by
  have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by simp [pairT1, hR r hr u]
  have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
    simp [pairT2, hR r hr, hR (r + 1) (by omega) w]
  simp [pairTerm, h1, h2]

theorem summable_pairTerm {A : Kern} (hA : A.Regular) (C : Kern) : Summable (pairTerm A C) := by
  obtain ⟨R, hR⟩ := hA.deg
  refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
  exact pairTerm_eq_zero_of_deg C hR (by simp at hr; omega)

theorem integrableOn_pairT1 {A C : Kern} (hA : A.Regular) (hC : C.Regular) (r : ℕ) :
    IntegrableOn (pairT1 A C r) (Set.Ici 0) := by
  obtain ⟨CA, hCA⟩ := (hA.reg r).bdd
  obtain ⟨CC, hCC⟩ := (hC.reg r).bdd
  obtain ⟨R, hR⟩ := (hA.reg r).supp
  exact integrableOn_prod_mul ((hA.reg r).meas.mul (hC.reg r).meas) (C := CA * CC)
    (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hCA u) (hCC u) (abs_nonneg _) ((abs_nonneg _).trans (hCA u)))
    (fun u hu => hR u (left_ne_zero_of_mul hu))

theorem measurable_init (r : ℕ) : Measurable (fun w : Fin (r + 1) → ℝ => Fin.init w) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem integrableOn_pairT2 {A C : Kern} (hA : A.Regular) (hC : C.Regular) (r : ℕ) :
    IntegrableOn (pairT2 A C r) (Set.Ici 0) := by
  obtain ⟨CA1, hCA1⟩ := (hA.reg (r + 1)).bdd
  obtain ⟨CA0, hCA0⟩ := (hA.reg r).bdd
  obtain ⟨CC1, hCC1⟩ := (hC.reg (r + 1)).bdd
  obtain ⟨CC0, hCC0⟩ := (hC.reg r).bdd
  obtain ⟨RA, hRA⟩ := (hA.reg (r + 1)).supp
  obtain ⟨RC, hRC⟩ := (hC.reg (r + 1)).supp
  have hmA0 := (hA.reg r).meas.comp (measurable_init r)
  have hmC0 := (hC.reg r).meas.comp (measurable_init r)
  refine integrableOn_prod_mul (C := CA1 * CC0 + CA0 * CC1) (R := max RA RC)
    (((hA.reg (r + 1)).meas.mul hmC0).add (hmA0.mul (hC.reg (r + 1)).meas)) (fun w => ?_) (fun w hw => ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (hCA1 w) (hCC0 (Fin.init w)) (abs_nonneg _) ((abs_nonneg _).trans (hCA1 w))
    · exact mul_le_mul (hCA0 (Fin.init w)) (hCC1 w) (abs_nonneg _)
        ((abs_nonneg _).trans (hCA0 (Fin.init w)))
  · intro i
    by_cases h : A.f (r + 1) w = 0
    · have h2 : C.f (r + 1) w ≠ 0 := by
        intro h2
        apply hw
        simp [h, h2]
      exact ⟨(hRC w h2 i).1, (hRC w h2 i).2.trans (le_max_right _ _)⟩
    · exact ⟨(hRA w h i).1, (hRA w h i).2.trans (le_max_left _ _)⟩

theorem pairing_add_left {A A' C : Kern} (hA : A.Regular) (hA' : A'.Regular) (hC : C.Regular) :
    pairing (A + A') C = pairing A C + pairing A' C := by
  unfold pairing
  rw [← (summable_pairTerm hA C).tsum_add (summable_pairTerm hA' C)]
  congr 1
  ext r
  have h1 : ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (A + A') C r u =
      (∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u) + ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A' C r u := by
    rw [← integral_add (integrableOn_pairT1 hA hC r) (integrableOn_pairT1 hA' hC r)]
    congr 1
    ext u
    simp only [pairT1, Kern.add_f]
    ring
  have h2 : ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (A + A') C r w =
      (∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w) +
        ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A' C r w := by
    rw [← integral_add (integrableOn_pairT2 hA hC r) (integrableOn_pairT2 hA' hC r)]
    congr 1
    ext w
    simp only [pairT2, Kern.add_f]
    ring
  simp only [pairTerm, h1, h2]
  ring

theorem pairing_smul_left (c : ℝ) (A C : Kern) : pairing (c • A) C = c * pairing A C := by
  unfold pairing
  rw [← tsum_mul_left]
  congr 1
  ext r
  have h1 : ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (c • A) C r u =
      c * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u := by
    rw [← integral_const_mul]
    congr 1
    ext u
    simp only [pairT1, Kern.smul_f]
    ring
  have h2 : ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (c • A) C r w =
      c * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w := by
    rw [← integral_const_mul]
    congr 1
    ext w
    simp only [pairT2, Kern.smul_f]
    ring
  simp only [pairTerm, h1, h2]
  ring

theorem pairing_zero_left (C : Kern) : pairing 0 C = 0 := by
  have := pairing_smul_left 0 0 C
  rwa [zero_smul, zero_mul] at this

theorem pairing_smul_right (c : ℝ) (A C : Kern) : pairing A (c • C) = c * pairing A C := by
  rw [pairing_comm, pairing_smul_left, pairing_comm]

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (A : ι → Kern) {C : Kern} (hA : ∀ i ∈ s, (A i).Regular)
    (hC : C.Regular) : pairing (∑ i ∈ s, A i) C = ∑ i ∈ s, pairing (A i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairing_zero_left C
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (A i).Regular := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pairing_add_left (hA a (Finset.mem_insert_self a s)) (Kern.Regular.sum s A hs) hC, ih hs]

theorem pairing_sum_right {ι : Type*} (s : Finset ι) {A : Kern} (C : ι → Kern) (hA : A.Regular)
    (hC : ∀ i ∈ s, (C i).Regular) : pairing A (∑ i ∈ s, C i) = ∑ i ∈ s, pairing A (C i) := by
  rw [pairing_comm, pairing_sum_left s C hC hA]
  exact Finset.sum_congr rfl fun i _ => pairing_comm _ _

end Distinct67
end
end Src_Distinct67_Kernel

section Src_Distinct67_Letter

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

inductive Letter

  | J (σ : ℝ → ℝ) (len : ℝ)

  | A (d : ℕ) (K : (Fin d → ℝ) → ℝ) (len : ℝ)

open Classical in

def primeTuples (d : ℕ) (X : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
    (fun p => StrictMono p ∧ ((∏ i, p i : ℕ) : ℝ) ≤ X)

namespace Letter

def len : Letter → ℝ
  | J _ h => h
  | A _ _ h => h

def kern : Letter → Kern
  | J σ _ => Kern.single 1 (fun u => σ (u 0))
  | A d K _ => Kern.single d K

def Regular : Letter → Prop
  | J σ h => 0 < h ∧ h ≤ 1 ∧ FnRegular (fun u : Fin 1 → ℝ => σ (u 0)) ∧ ∀ x, σ x ≠ 0 → 0 ≤ x ∧ x ≤ h
  | A d K h => 1 ≤ d ∧ 0 < h ∧ h ≤ 1 ∧ FnRegular K ∧ FnSymm K ∧
      ∀ u, K u ≠ 0 → (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ h

def eval (ψ T : ℝ) (s : ℂ) : Letter → ℂ
  | J σ h => ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊,
      ((ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  | A d K h => ∑ p ∈ primeTuples d (T ^ (ψ * h)),
      (((∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ)) : ℝ) : ℂ) *
        ((∏ i, p i : ℕ) : ℂ) ^ (-s)

end Letter

abbrev Word := Multiset Letter

namespace Word

def eval (ψ T : ℝ) (s : ℂ) (W : Word) : ℂ := (W.map (Letter.eval ψ T s)).prod

def kern (W : Word) : Kern := (W.map Letter.kern).prod

def len (W : Word) : ℝ := (W.map Letter.len).sum

def Regular (W : Word) : Prop := ∀ L ∈ W, Letter.Regular L

end Word

section LPoly

variable {nL : ℕ} (L : Fin nL → Letter)

def lpEval (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) : ℂ :=
  MvPolynomial.aeval (fun i => (L i).eval ψ T s) p

def lpKern (p : MvPolynomial (Fin nL) ℝ) : Kern :=
  MvPolynomial.aeval (fun i => (L i).kern) p

def monoLen (m : Fin nL →₀ ℕ) : ℝ := ∑ i, (m i : ℝ) * (L i).len

def monoWord (m : Fin nL →₀ ℕ) : Word := m.toMultiset.map L

def lpLenLE (p : MvPolynomial (Fin nL) ℝ) (h : ℝ) : Prop := ∀ m ∈ p.support, monoLen L m ≤ h

structure Loc (nL : ℕ) where
  conj : Bool
  p : MvPolynomial (Fin nL) ℝ

def Loc.eval (x : Loc nL) (ψ T : ℝ) (s : ℂ) : ℂ :=
  if x.conj then star (lpEval L ψ T s x.p) else lpEval L ψ T s x.p

end LPoly

theorem Letter.kern_regular {L : Letter} (hL : L.Regular) : L.kern.Regular := by
  cases L with
  | J σ h =>
    obtain ⟨-, -, hreg, -⟩ := hL
    refine Kern.regular_single 1 hreg fun τ u => ?_
    have : τ = 1 := Subsingleton.elim _ _
    simp [this]
  | A d K h =>
    obtain ⟨-, -, -, hreg, hsymm, -⟩ := hL
    exact Kern.regular_single d hreg hsymm

theorem Word.kern_regular {W : Word} (hW : W.Regular) : W.kern.Regular := by
  induction W using Multiset.induction_on with
  | empty => simpa [Word.kern] using Kern.regular_one
  | cons a s ih =>
    have ha : a.Regular := hW a (Multiset.mem_cons_self a s)
    have hs : Word.Regular s := fun L hL => hW L (Multiset.mem_cons_of_mem hL)
    simpa [Word.kern] using (Letter.kern_regular ha).mul (ih hs)

theorem lpKern_regular {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular) (p : MvPolynomial (Fin nL) ℝ) :
    (lpKern L p).Regular := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [lpKern, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact Kern.regular_one.smul a
  | add p q hp hq =>
    simp only [lpKern, map_add] at hp hq ⊢
    exact hp.add hq
  | mul_X p i hp =>
    simp only [lpKern, map_mul, MvPolynomial.aeval_X] at hp ⊢
    exact hp.mul (Letter.kern_regular (hL i))

end Distinct67
end
end Src_Distinct67_Letter

section Src_Distinct67_Detector

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

def Ptilde (P : Polynomial ℝ) (θ u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ θ then P.eval (1 - u / θ) else 0

def mP (P : Polynomial ℝ) (θ : ℝ) : ℝ := P.eval 1 / 2 + θ * ∫ x in (0 : ℝ)..1, P.eval x

def Dgram (P R : Polynomial ℝ) (θ : ℝ) : ℝ :=
  mP P θ * mP R θ +
    (P.eval 1 * R.eval 1 + θ⁻¹ * ∫ x in (0 : ℝ)..1, P.derivative.eval x * R.derivative.eval x) / 12

def Bmol (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ BHB.Krange θ T,
    (((ArithmeticFunction.moebius k : ℝ) *
      P.eval (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ) * (k : ℂ) ^ (-s)

def detector (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * Bmol P θ T s / (Real.log T : ℂ)

def Dd (P : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (Ptilde P θ (∑ i ∈ S, u i) *
        (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
      (1 - ∑ i ∈ Sᶜ, u i) * ∫ t in Set.Ioi (∑ i ∈ S, u i), Ptilde P θ t)

def Delta (P : Polynomial ℝ) (θ ψ : ℝ) (K : Kern) : ℝ :=
  ∑' r : ℕ, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * Dd P θ r u

theorem poly_integral_mul_self_pos {R : Polynomial ℝ} (hR : R ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, R.eval x * R.eval x := by
  have hc : Continuous fun x => R.eval x * R.eval x := R.continuous.mul R.continuous
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_self_nonneg (R.eval x)) (hc.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hfin : ({x | R.IsRoot x} : Set ℝ).Finite := Polynomial.finite_setOfPred_isRoot hR
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ (Function.support (fun x => R.eval x * R.eval x) ∩ Set.Ioc 0 1) ∪
      {x | R.IsRoot x} := by
    intro x hx
    by_cases h : R.IsRoot x
    · exact Or.inr h
    · exact Or.inl ⟨by simpa [Function.mem_support] using h, hx⟩
  have h1 := measure_mono (μ := volume) hsub
  have h2 := measure_union_le (μ := volume)
    (Function.support (fun x => R.eval x * R.eval x) ∩ Set.Ioc (0 : ℝ) 1) {x | R.IsRoot x}
  rw [hfin.measure_zero volume, add_zero] at h2
  have h3 : volume (Set.Ioc (0 : ℝ) 1) = 1 := by simp
  have := h1.trans h2
  rw [h3] at this
  exact lt_of_lt_of_le zero_lt_one this

theorem Dgram_posDef {K : ℕ} (P : Fin K → Polynomial ℝ) (hP0 : ∀ i, (P i).eval 0 = 0)
    (hP : LinearIndependent ℝ P) {θ : ℝ} (hθ : 0 < θ) :
    (Matrix.of fun i l => Dgram (P i) (P l) θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · simp only [Matrix.of_apply, star_trivial, Dgram]
    rw [mul_comm (mP (P j) θ), mul_comm ((P j).eval 1)]
    congr 4
    exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
  set Q : Polynomial ℝ := ∑ i, x i • P i with hQ
  have hQe : ∀ t, Q.eval t = ∑ i, x i * (P i).eval t := fun t => by
    simp [hQ, Polynomial.eval_finsetSum]
  have hQd : ∀ t, Q.derivative.eval t = ∑ i, x i * (P i).derivative.eval t := fun t => by
    simp [hQ, Polynomial.eval_finsetSum]
  have hmQ : mP Q θ = ∑ i, x i * mP (P i) θ := by
    simp only [mP, hQe]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      ((P i).continuous.const_mul (x i)).intervalIntegrable 0 1]
    simp only [intervalIntegral.integral_const_mul, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hIQ : ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t =
      ∑ i, ∑ l, x i * x l * ∫ t in (0 : ℝ)..1, (P i).derivative.eval t * (P l).derivative.eval t := by
    simp only [hQd, Finset.sum_mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun l _ => ?_]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; ring
      · exact (((P i).derivative.continuous.const_mul (x i)).mul
          ((P l).derivative.continuous.const_mul (x l))).intervalIntegrable 0 1
    · exact (continuous_finsetSum _ fun l _ => (((P i).derivative.continuous.const_mul (x i)).mul
          ((P l).derivative.continuous.const_mul (x l)))).intervalIntegrable 0 1
  have hquad : dotProduct (star x) (Matrix.mulVec (Matrix.of fun i l => Dgram (P i) (P l) θ) x) =
      mP Q θ ^ 2 + (Q.eval 1 ^ 2 +
        θ⁻¹ * ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t) / 12 := by
    rw [hIQ, hmQ, hQe]
    have e2 : (∑ i, x i * mP (P i) θ) ^ 2 + ((∑ i, x i * (P i).eval 1) ^ 2 + θ⁻¹ *
        ∑ i, ∑ l, x i * x l * ∫ t in (0 : ℝ)..1, (P i).derivative.eval t * (P l).derivative.eval t) / 12 =
        ∑ i, ∑ l, x i * x l * Dgram (P i) (P l) θ := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Dgram]
      ring
    rw [e2]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hquad]
  by_cases hQ0 : Q.derivative = 0
  · exfalso
    apply hx
    have hQc : Q = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hQ0),
        Polynomial.coeff_zero_eq_eval_zero, hQe]
      simp [hP0]
    funext i
    exact Fintype.linearIndependent_iff.mp hP x hQc i
  · have := poly_integral_mul_self_pos hQ0
    have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ
    have : 0 < θ⁻¹ * ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t := mul_pos hθi this
    positivity

theorem Ptilde_measurable (P : Polynomial ℝ) (θ : ℝ) : Measurable (Ptilde P θ) := by
  unfold Ptilde
  exact Measurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := θ))
    ((Polynomial.continuous P).measurable.comp (measurable_const.sub (measurable_id.div_const θ)))
    measurable_const

theorem Ptilde_eqOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    Set.EqOn (Ptilde P θ) (fun t => P.eval (1 - min t θ / θ)) (Set.Ici 0) := by
  intro t ht
  simp only [Ptilde]
  by_cases h : t ≤ θ
  · rw [if_pos ⟨ht, h⟩, min_eq_left h]
  · rw [if_neg (fun h' => h h'.2), min_eq_right (le_of_not_ge h), div_self hθ.ne', sub_self, hP0]

theorem Ptilde_continuousOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (Ptilde P θ) (Set.Ici 0) :=
  ((Polynomial.continuous P).comp (continuous_const.sub
    ((continuous_id.min continuous_const).div_const θ))).continuousOn.congr (Ptilde_eqOn hP0 hθ)

theorem Ptilde_integrable (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) : Integrable (Ptilde P θ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.continuous P).continuousOn
  have hgi : Integrable ((Set.Icc (0 : ℝ) θ).indicator fun _ => M) :=
    (integrableOn_const (μ := volume) (s := Set.Icc (0 : ℝ) θ) (C := M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi (Ptilde_measurable P θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases h : 0 ≤ t ∧ t ≤ θ
  · rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) θ from h)]
    simp only [Ptilde, if_pos h]
    refine hM _ ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hθ]; exact h.2
    · have : 0 ≤ t / θ := div_nonneg h.1 hθ.le
      linarith
  · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (0 : ℝ) θ from h)]
    simp [Ptilde, if_neg h]

theorem Dd_continuousOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    ContinuousOn (Dd P θ d) (Set.Ici 0) := by
  have hPt := Ptilde_continuousOn hP0 hθ
  have hpr : ContinuousOn (fun x => ∫ t in Set.Ioi x, Ptilde P θ t) (Set.Ici (-1)) :=
    (Ptilde_integrable P hθ).integrableOn.continuousOn_Ici_primitive_Ioi
  unfold Dd
  refine continuousOn_finsetSum _ fun S _ => ?_
  have hs : Continuous fun u : Fin d → ℝ => ∑ i ∈ S, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc2 : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hmaps : Set.MapsTo (fun u : Fin d → ℝ => ∑ i ∈ S, u i) (Set.Ici 0) (Set.Ici 0) := fun u hu =>
    Finset.sum_nonneg fun i _ => hu i
  have hmaps' : Set.MapsTo (fun u : Fin d → ℝ => ∑ i ∈ S, u i) (Set.Ici 0) (Set.Ici (-1)) := fun u hu =>
    le_trans (by norm_num) (Finset.sum_nonneg fun i _ => hu i : (0 : ℝ) ≤ ∑ i ∈ S, u i)
  refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
  · exact (hPt.comp hs.continuousOn hmaps).mul
      ((((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2).continuousOn)
  · exact (continuous_const.sub hc).continuousOn.mul (hpr.comp hs.continuousOn hmaps')

theorem integrableOn_dilate_mul_Dd {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {K : Kern} (hK : K.Regular) (r : ℕ) :
    IntegrableOn (fun u => (K.dilate ψ).f r u * Dd P θ r u) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  have hD := Dd_continuousOn hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => ψ * R)).exists_bound_of_continuousOn
    (hD.mono Set.Icc_subset_Ici_self)
  have hmeasK : Measurable fun u : Fin r → ℝ => (K.dilate ψ).f r u :=
    measurable_const.mul ((hK.reg r).meas.comp
      (Measurable.of_eval fun i => by fun_prop))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrableOn_Ici_of_bdd (C := |ψ⁻¹ ^ r| * C * M) (R := ψ * R)
    (hmeasK.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) ?_ ?_
  · intro x hx
    have hxB : x ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => ψ * R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    have h1 := hM x hxB
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul]
    simp only [Kern.dilate, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) h1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hC0)
  · intro x hx i
    have h1 : K.f r (fun i => x i / ψ) ≠ 0 := fun h => hx (by simp [Kern.dilate, h])
    obtain ⟨h2, h3⟩ := hR _ h1 i
    have e : x i = ψ * (x i / ψ) := by field_simp
    rw [e]
    exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩

theorem summable_Delta_term (P : Polynomial ℝ) (θ ψ : ℝ) {K : Kern} (hK : K.Regular) :
    Summable fun r : ℕ => (r.factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * Dd P θ r u := by
  obtain ⟨N, hN⟩ := hK.deg
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun r hr => ?_
  have : ∀ u, (K.dilate ψ).f r u = 0 := fun u => by
    simp [Kern.dilate, hN r (by simp at hr; omega)]
  simp [this]

theorem Delta_add {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ)
    {K K' : Kern} (hK : K.Regular) (hK' : K'.Regular) :
    Delta P θ ψ (K + K') = Delta P θ ψ K + Delta P θ ψ K' := by
  unfold Delta
  rw [← (summable_Delta_term P θ ψ hK).tsum_add (summable_Delta_term P θ ψ hK')]
  congr 1
  ext r
  rw [Kern.dilate_add, ← mul_add, ← integral_add (integrableOn_dilate_mul_Dd hP0 hθ hψ hK r)
    (integrableOn_dilate_mul_Dd hP0 hθ hψ hK' r)]
  congr 2
  ext u
  simp only [Kern.add_f]
  ring

theorem Delta_smul (P : Polynomial ℝ) (θ ψ c : ℝ) (K : Kern) : Delta P θ ψ (c • K) = c * Delta P θ ψ K := by
  unfold Delta
  rw [← tsum_mul_left]
  congr 1
  ext r
  rw [Kern.dilate_smul]
  simp only [Kern.smul_f, mul_assoc]
  rw [integral_const_mul]
  ring

theorem Delta_zero (P : Polynomial ℝ) (θ ψ : ℝ) : Delta P θ ψ 0 = 0 := by
  have := Delta_smul P θ ψ 0 0
  rwa [zero_smul, zero_mul] at this

theorem Delta_sum {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ)
    {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    Delta P θ ψ (∑ i ∈ s, K i) = ∑ i ∈ s, Delta P θ ψ (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Delta_zero P θ ψ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (K i).Regular := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Delta_add hP0 hθ hψ (hK a (Finset.mem_insert_self a s)) (Kern.Regular.sum s K hs), ih hs]

end Distinct67
end
end Src_Distinct67_Detector

section Src_Distinct67_Window

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

structure Window where
  g : ℝ → ℂ
  supp : ∀ z, g z ≠ 0 → |z| ≤ 1 / 2
  bv : BoundedVariationOn g Set.univ
  meas : Measurable g

namespace Window

def check (W : Window) (y : ℂ) : ℂ := ∫ z, W.g z * Complex.exp (2 * π * I * z * y)

def bvNorm (W : Window) : ℝ := max (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))

end Window

variable {ν : ℕ}

def phiW (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) : ℂ :=
  (ψ⁻¹ : ℂ) * ∫ z, (W j).g z * star ((W k).g (z - u / ψ))

def Gmat (W : Fin ν → Window) (ψ : ℝ) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.of fun j k => phiW W ψ j k 0

def cvec (W : Fin ν → Window) : Fin ν → ℂ := fun j => ∫ z, (W j).g z

def ccStar (W : Fin ν → Window) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.vecMulVec (cvec W) (star (cvec W))

def Jwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) * phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)

def Mo (W : Fin ν → Window) (ψ T : ℝ) (s : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => Gmat W ψ j k - Jwin W ψ T j k s - star (Jwin W ψ T k j s)

def Mterm (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν) (z : Zeta23.zetaZeroConfig.carrier) : ℂ :=
  (Zeta23.zeroMult z : ℂ) *
    ((W j).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ) *
      star ((W k).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ)))

def Mfull (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => ∑' z : Zeta23.zetaZeroConfig.carrier, Mterm W ψ T ρ j k z

def lambdaGamma (T γ : ℝ) : ℝ := Real.log (γ / (2 * π)) / Real.log T

def Qwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (s : ℂ) : ℂ :=
  Jwin W ψ T j k s - (1 / 2 : ℂ) * ∫ z, (W j).g z * star ((W k).g z)

def locForm (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) : ℝ :=
  ∑ p, ∑ q, H p q * ((Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 * x p.2 * star (x q.2)).re

end Distinct67
end
end Src_Distinct67_Window

section Src_Distinct67_WPA_ConfigAux

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67

namespace WPA

theorem monotone_indicator_Ici (a : ℝ) : Monotone (Set.indicator (Set.Ici a) (1 : ℝ → ℝ)) := by
  intro x y hxy
  by_cases hx : x ∈ Set.Ici a
  · have hy : y ∈ Set.Ici a := le_trans (Set.mem_Ici.mp hx) hxy
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    simp
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) y

theorem bv_indicator_Ici (a : ℝ) : BoundedVariationOn (Set.indicator (Set.Ici a) (1 : ℝ → ℝ)) Set.univ := by
  refine ((monotone_indicator_Ici a).monotoneOn _).boundedVariationOn (C := 1) fun x _ => ?_
  by_cases hx : x ∈ Set.Ici a
  · rw [Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx]; simp

theorem bv_indicator_Iic (b : ℝ) :
    BoundedVariationOn (fun x : ℝ => Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) (-x)) Set.univ := by
  have h := eVariationOn.comp_eq_of_antitoneOn (Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ)) (t := Set.univ)
    (fun x : ℝ => -x) (fun x _ y _ hxy => neg_le_neg hxy)
  unfold BoundedVariationOn
  rw [show (fun x : ℝ => Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) (-x)) =
    Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) ∘ fun x => -x from rfl, h]
  exact ne_top_of_le_ne_top (bv_indicator_Ici (-b)) (eVariationOn.mono _ (Set.subset_univ _))

theorem bv_indicator_Icc (a b : ℝ) :
    BoundedVariationOn (Set.indicator (Set.Icc a b) (1 : ℝ → ℂ)) Set.univ := by
  have hm := (bv_indicator_Ici a).mul (bv_indicator_Iic b)
  have hc := Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn hm
  convert hc using 1
  funext x
  simp only [Function.comp, Pi.mul_apply]
  by_cases h1 : a ≤ x <;> by_cases h2 : x ≤ b
  · have hx : x ∈ Set.Icc a b := ⟨h1, h2⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ici.mpr h1),
      Set.indicator_of_mem (Set.mem_Ici.mpr (neg_le_neg h2))]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h2 h.2
    rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show -x ∉ Set.Ici (-b) from fun h => h2 (by simpa using h))]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h1 h.1
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Set.Ici a from h1)]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h1 h.1
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Set.Ici a from h1)]
    simp

theorem volume_level_null {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (v : Fin d → ℝ) (hv : ℓ v ≠ 0) (c : ℝ) :
    volume {u : Fin d → ℝ | ℓ u = c} = 0 := by
  let s : AffineSubspace ℝ (Fin d → ℝ) := AffineSubspace.mk' ((c / ℓ v) • v) (LinearMap.ker ℓ)
  have hs : (s : Set (Fin d → ℝ)) = {u | ℓ u = c} := by
    ext u
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      map_smul, smul_eq_mul, Set.mem_ofPred_eq]
    rw [div_mul_cancel₀ c hv, sub_eq_zero]
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : ((c / ℓ v + 1) • v) ∈ (s : Set (Fin d → ℝ)) := by rw [htop]; trivial
    rw [hs, Set.mem_ofPred_eq, map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ c hv, one_mul] at hmem
    exact hv (by linarith)
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s hne

theorem volume_coord_null {d : ℕ} (i : Fin d) (c : ℝ) : volume {u : Fin d → ℝ | u i = c} = 0 := by
  have := volume_level_null (LinearMap.proj i) (Pi.single i 1) (by simp) c
  simpa using this

theorem volume_sum_null {d : ℕ} (hd : 1 ≤ d) (c : ℝ) : volume {u : Fin d → ℝ | ∑ i, u i = c} = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have := volume_level_null (∑ i, LinearMap.proj i) (Pi.single i₀ 1) (by simp) c
  simpa using this

theorem ae_continuousAt_of_null {d : ℕ} {F : (Fin d → ℝ) → ℝ} {N : Set (Fin d → ℝ)} (hN : volume N = 0)
    (h : ∀ u, u ∉ N → ContinuousAt F u) : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)), ContinuousAt F u := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) hN
  by_contra h'
  exact hu (h u h')

theorem fnRegular_interval {a b : ℝ} (ha : 0 ≤ a) {τ : ℝ → ℝ} (hτ : Continuous τ) :
    FnRegular (fun u : Fin 1 → ℝ => if a < u 0 ∧ u 0 ≤ b then τ (u 0) else 0) where
  meas := by
    refine Measurable.ite ?_ (hτ.measurable.comp (measurable_pi_apply 0)) measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hτ.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    split_ifs with h
    · exact (by simpa [Real.norm_eq_abs] using hC (u 0) ⟨h.1.le, h.2⟩ : |τ (u 0)| ≤ C).trans (le_max_left _ _)
    · simp
  supp := ⟨max b 0, fun u hu i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    split_ifs at hu with h
    · exact ⟨by linarith [h.1], h.2.trans (le_max_left _ _)⟩
    · exact absurd rfl hu⟩
  ae_cont := by
    refine ae_continuousAt_of_null (N := {u | u 0 = a} ∪ {u | u 0 = b})
      (measure_union_null (volume_coord_null 0 a) (volume_coord_null 0 b)) fun u hu => ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
    have hc0 : Continuous fun u : Fin 1 → ℝ => u 0 := continuous_apply 0
    by_cases h : a < u 0 ∧ u 0 ≤ b
    · have hb : u 0 < b := lt_of_le_of_ne h.2 hu.2
      have hev : ∀ᶠ w in 𝓝 u, a < w 0 ∧ w 0 ≤ b :=
        eventually_of_mem (((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).mem_nhds
          ⟨h.1, hb⟩) fun w hw => ⟨hw.1, le_of_lt hw.2⟩
      exact ((hτ.comp hc0).continuousAt).congr (hev.mono fun w hw => by simp [hw])
    · have hev : ∀ᶠ w in 𝓝 u, ¬(a < w 0 ∧ w 0 ≤ b) := by
        rcases not_and_or.mp h with h1 | h1
        · have : u 0 < a := lt_of_le_of_ne (not_lt.mp h1) hu.1
          exact eventually_of_mem ((isOpen_lt hc0 continuous_const).mem_nhds this) fun w hw h2 => by
            have : w 0 < a := hw
            linarith [h2.1]
        · have : b < u 0 := not_le.mp h1
          exact eventually_of_mem ((isOpen_lt continuous_const hc0).mem_nhds this) fun w hw h2 => by
            have : b < w 0 := hw
            linarith [h2.2]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun w hw => by simp [hw])

theorem fnRegular_of_continuous {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) {R : ℝ}
    (hs : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) : FnRegular F where
  meas := hF.measurable
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn
      hF.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    by_cases h : F u = 0
    · rw [h, abs_zero]; exact le_max_right _ _
    · have hu : u ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) R := fun i _ => ⟨(hs u h i).1, (hs u h i).2⟩
      exact (by simpa [Real.norm_eq_abs] using hC u hu : |F u| ≤ C).trans (le_max_left _ _)
  supp := ⟨R, hs⟩
  ae_cont := Eventually.of_forall fun u => hF.continuousAt

theorem fnRegular_simplex {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} (hK : Continuous K) (c : ℝ) :
    FnRegular (fun u : Fin d → ℝ => if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c then K u else 0) where
  meas := by
    refine Measurable.ite ?_ hK.measurable measurable_const
    refine MeasurableSet.inter ?_ (measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_apply i).measurable measurable_const)
    have h := MeasurableSet.iInter fun i : Fin d =>
      measurableSet_le (measurable_const (a := (0 : ℝ))) (measurable_pi_apply (X := fun _ : Fin d => ℝ) i)
    have e : (⋂ i, {u : Fin d → ℝ | 0 ≤ u i}) = {u | ∀ i, 0 ≤ u i} := by ext u; simp
    rw [e] at h
    exact h
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := max c 0))).exists_bound_of_continuousOn
      hK.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    split_ifs with h
    · have hu : u ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (max c 0) := fun i _ =>
        ⟨h.1 i, ((Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2).trans
          (le_max_left _ _)⟩
      exact (by simpa [Real.norm_eq_abs] using hC u hu : |K u| ≤ C).trans (le_max_left _ _)
    · simp
  supp := ⟨max c 0, fun u hu i => by
    split_ifs at hu with h
    · exact ⟨h.1 i, ((Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2).trans
        (le_max_left _ _)⟩
    · exact absurd rfl hu⟩
  ae_cont := by
    refine ae_continuousAt_of_null (N := (⋃ i, {u | u i = 0}) ∪ {u | ∑ i, u i = c})
      (measure_union_null (measure_iUnion_null fun i => volume_coord_null i 0) (volume_sum_null hd c))
      fun u hu => ?_
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hu
    have hsum : Continuous fun u : Fin d → ℝ => ∑ i, u i := continuous_finsetSum _ fun i _ => continuous_apply i
    by_cases h : (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c
    · have hpos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (h.1 i) (Ne.symm (hu.1 i))
      have hlt : ∑ i, u i < c := lt_of_le_of_ne h.2 hu.2
      have hev : ∀ᶠ w in 𝓝 u, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ c := by
        have h1 : ∀ᶠ w in 𝓝 u, ∀ i, 0 < w i :=
          eventually_all.mpr fun i => eventually_of_mem
            ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hpos i)) fun w hw => hw
        have h2 : ∀ᶠ w in 𝓝 u, ∑ i, w i < c :=
          eventually_of_mem ((isOpen_lt hsum continuous_const).mem_nhds hlt) fun w hw => hw
        exact (h1.and h2).mono fun w hw => ⟨fun i => (hw.1 i).le, hw.2.le⟩
      exact hK.continuousAt.congr (hev.mono fun w hw => by simp [hw])
    · have hev : ∀ᶠ w in 𝓝 u, ¬((∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ c) := by
        rcases not_and_or.mp h with h1 | h1
        · push Not at h1
          obtain ⟨i, hi⟩ := h1
          exact eventually_of_mem ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi)
            fun w hw h2 => by
              have : w i < 0 := hw
              linarith [h2.1 i]
        · have : c < ∑ i, u i := not_le.mp h1
          exact eventually_of_mem ((isOpen_lt continuous_const hsum).mem_nhds this) fun w hw h2 => by
            have : c < ∑ i, w i := hw
            linarith [h2.2]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun w hw => by simp [hw])

theorem fnSymm_simplex {d : ℕ} {K : (Fin d → ℝ) → ℝ} (hK : FnSymm K) (c : ℝ) :
    FnSymm (fun u : Fin d → ℝ => if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c then K u else 0) := by
  intro σ u
  have h1 : (∀ i, 0 ≤ (u ∘ σ) i) ↔ ∀ i, 0 ≤ u i :=
    ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  have h2 : ∑ i, (u ∘ σ) i = ∑ i, u i := Equiv.sum_comp σ u
  simp only [h1, h2, hK σ u]

end WPA

end Distinct67
end
end Src_Distinct67_WPA_ConfigAux

section Src_Distinct67_Config

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

def stepG (w : ℝ) : ℝ → ℂ := Set.indicator (Set.Icc (-1 / 2) (-1 / 2 + w)) 1

theorem stepG_bv (w : ℝ) : BoundedVariationOn (stepG w) Set.univ :=
  WPA.bv_indicator_Icc _ _

theorem stepG_supp {w : ℝ} (hw : w ≤ 1) (z : ℝ) (hz : stepG w z ≠ 0) : |z| ≤ 1 / 2 := by
  unfold stepG at hz
  rw [Set.indicator_apply_ne_zero] at hz
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  rw [abs_le]
  constructor <;> linarith

theorem stepG_meas (w : ℝ) : Measurable (stepG w) :=
  measurable_const.indicator measurableSet_Icc

def stepWindow (w : ℝ) (hw : w ≤ 1) : Window :=
  ⟨stepG w, stepG_supp hw, stepG_bv w, stepG_meas w⟩

def hat (n m : ℕ) (u : ℝ) : ℝ :=
  if m = 0 then (if 0 < u ∧ u ≤ 1 / (n : ℝ) then 1 - n * u else 0)
  else max 0 (1 - |(n : ℝ) * u - m|)

def hatLetter (n m : ℕ) : Letter := Letter.J (hat n m) ((m + 1 : ℝ) / n)

def onHalf (σ : ℝ → ℝ) (u : ℝ) : ℝ := if 0 < u ∧ u ≤ 1 / 2 then σ u else 0

def letterY : Letter := Letter.J (onHalf fun _ => 1) (1 / 2)
def letterX : Letter := Letter.J (onHalf fun u => u) (1 / 2)
def letterP : Letter := Letter.J (onHalf fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) (1 / 2)
def letterK : Letter := Letter.J (onHalf fun u => u ^ 3) (1 / 2)

def onSimplex {d : ℕ} (K : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 / 2 then K u else 0

def letterS : Letter := Letter.A 2 (onSimplex fun _ => 1) (1 / 2)
def letterV : Letter := Letter.A 2 (onSimplex fun u => (u 0 + u 1) / 2) (1 / 2)
def letterT : Letter := Letter.A 3 (onSimplex fun _ => 1) (1 / 2)
def letterA : Letter := Letter.A 3 (onSimplex fun u => (u 0 + u 1 + u 2) / 3) (1 / 2)

theorem config_letters_regular (n : ℕ) (hn : 1 ≤ n) :
    letterY.Regular ∧ letterX.Regular ∧ letterP.Regular ∧ letterK.Regular ∧ letterS.Regular ∧
      letterV.Regular ∧ letterT.Regular ∧ letterA.Regular ∧ ∀ m, m + 1 ≤ n → (hatLetter n m).Regular := by
  have hJ : ∀ σ : ℝ → ℝ, Continuous σ → (Letter.J (onHalf σ) (1 / 2)).Regular := by
    intro σ hσ
    refine ⟨by norm_num, by norm_num, WPA.fnRegular_interval le_rfl hσ, fun x hx => ?_⟩
    unfold onHalf at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2⟩
    · exact absurd rfl hx
  have hA : ∀ (d : ℕ) (K : (Fin d → ℝ) → ℝ), 1 ≤ d → Continuous K → FnSymm K →
      (Letter.A d (onSimplex K) (1 / 2)).Regular := by
    intro d K hd hK hs
    refine ⟨hd, by norm_num, by norm_num, WPA.fnRegular_simplex hd hK (1 / 2), WPA.fnSymm_simplex hs _,
      fun u hu => ?_⟩
    unfold onSimplex at hu
    split_ifs at hu with h
    · exact h
    · exact absurd rfl hu
  have hs2 : FnSymm (fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) := by
    intro σ u
    have h := Equiv.sum_comp σ u
    simp only [Fin.sum_univ_two, Function.comp] at h ⊢
    rw [h]
  have hs3 : FnSymm (fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) := by
    intro σ u
    have h := Equiv.sum_comp σ u
    simp only [Fin.sum_univ_three, Function.comp] at h ⊢
    rw [h]
  refine ⟨hJ _ continuous_const, hJ _ continuous_id, hJ _ (by fun_prop), hJ _ (by fun_prop),
    hA 2 _ (by norm_num) continuous_const (fun _ _ => rfl),
    hA 2 _ (by norm_num) (by fun_prop) hs2,
    hA 3 _ (by norm_num) continuous_const (fun _ _ => rfl),
    hA 3 _ (by norm_num) (by fun_prop) hs3, fun m hm => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  refine ⟨by positivity, (div_le_one hn0).mpr hm', ?_, ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have e : hat n 0 = fun x => if 0 < x ∧ x ≤ 1 / (n : ℝ) then 1 - n * x else 0 := by
        funext x; simp [hat]
      rw [e]
      exact WPA.fnRegular_interval (τ := fun x : ℝ => 1 - (n : ℝ) * x) le_rfl (by fun_prop)
    · have e : hat n m = fun x => max 0 (1 - |(n : ℝ) * x - m|) := by
        funext x; simp [hat, hm0]
      rw [e]
      refine WPA.fnRegular_of_continuous (R := ((m : ℝ) + 1) / n) (by fun_prop) fun u hu i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have hpos : 0 < 1 - |(n : ℝ) * u 0 - m| := by
        by_contra h
        exact hu (max_eq_left (not_lt.mp h))
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have h1 := neg_abs_le ((n : ℝ) * u 0 - m)
      have h2 := le_abs_self ((n : ℝ) * u 0 - m)
      constructor
      · nlinarith
      · rw [le_div_iff₀ hn0]; nlinarith
  · intro x hx
    unfold hat at hx
    split_ifs at hx with h0 h1
    · subst h0
      refine ⟨h1.1.le, ?_⟩
      simpa using h1.2
    · exact absurd rfl hx
    · have hpos : 0 < 1 - |(n : ℝ) * x - m| := by
        by_contra h
        exact hx (max_eq_left (not_lt.mp h))
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have h1 := neg_abs_le ((n : ℝ) * x - m)
      have h2 := le_abs_self ((n : ℝ) * x - m)
      constructor
      · nlinarith
      · rw [le_div_iff₀ hn0]; nlinarith

end Distinct67
end
end Src_Distinct67_Config

section Src_Distinct67_WPA_LinAlg

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

namespace Distinct67

namespace WPA

variable {κ : Type*} [Fintype κ]

theorem posSemidef_map_re {K : Matrix κ κ ℂ} (hK : K.PosSemidef) :
    (K.map Complex.re).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext p q
    simp only [conjTranspose_apply, map_apply, star_trivial]
    have h := congrFun (congrFun hK.isHermitian q) p
    rw [conjTranspose_apply] at h
    rw [← h, Complex.star_def, Complex.conj_re]
  · have h := hK.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
    have hre := (Complex.nonneg_iff.mp h).1
    have : star v ⬝ᵥ (K.map Complex.re *ᵥ v) =
        (star (fun i => (v i : ℂ)) ⬝ᵥ (K *ᵥ fun i => (v i : ℂ))).re := by
      simp only [dotProduct, mulVec, map_apply, star_trivial, Pi.star_apply, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    rw [this]
    exact hre

theorem schur_sum_nonneg {H : Matrix κ κ ℝ} (hH : H.PosSemidef) {K : Matrix κ κ ℂ} (hK : K.PosSemidef) :
    0 ≤ ∑ p, ∑ q, H p q * (K p q).re := by
  have hS := (hH.hadamard (posSemidef_map_re hK)).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simpa [dotProduct, mulVec, hadamard, Finset.mul_sum] using hS

end WPA

theorem WPA.kron_vec_psd {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (x : k → ℂ) : (Matrix.kroneckerMap (· * ·) A (Matrix.vecMulVec x (star x))).PosSemidef :=
  hA.kronecker (Matrix.posSemidef_vecMulVec_self_star x)

namespace WPA

theorem dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (x v : ι → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ v) = ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec]
  have h1 : star v ⬝ᵥ (MulOpposite.op (star x ⬝ᵥ v) • x) = (star v ⬝ᵥ x) * (star x ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Finset.sum_mul, mul_assoc]
  have h2 : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by
    rw [Matrix.star_dotProduct]
  rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem posSemidef_normSq_sub_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    ((((∑ i, ‖x i‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ) - Matrix.vecMulVec x (star x)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine (IsHermitian.sub ?_ (Matrix.posSemidef_vecMulVec_self_star x).isHermitian)
    exact isHermitian_one.smul (Complex.conj_ofReal _)
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      dotProduct_vecMulVec_mulVec]
    have hvv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hvv, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    have hcs : ‖star x ⬝ᵥ v‖ ≤ ∑ i, ‖x i‖ * ‖v i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [Pi.star_apply, norm_mul, norm_star]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖v i‖)
    have h0 : 0 ≤ ‖star x ⬝ᵥ v‖ := norm_nonneg _
    nlinarith [pow_le_pow_left₀ h0 hcs 2]

end WPA

theorem WPA.loc_trace_bound_gen {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (A : Matrix n n ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hA : (A + (δ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (H : Matrix (n × ι) (n × ι) ℝ) (hH : H.PosSemidef) (x : ι → ℂ) :
    -(δ * H.trace * ∑ i, ‖x i‖ ^ 2) ≤ ∑ p, ∑ q, H p q * (A p.1 q.1 * x p.2 * star (x q.2)).re := by
  set N : ℝ := ∑ i, ‖x i‖ ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  set K1 := Matrix.kroneckerMap (· * ·) (A + (δ : ℂ) • (1 : Matrix n n ℂ)) (Matrix.vecMulVec x (star x))
  set K2 := Matrix.kroneckerMap (· * ·) (1 : Matrix n n ℂ)
    ((N : ℂ) • (1 : Matrix ι ι ℂ) - Matrix.vecMulVec x (star x))
  have h1 : 0 ≤ ∑ p, ∑ q, H p q * (K1 p q).re := WPA.schur_sum_nonneg hH (WPA.kron_vec_psd _ hA x)
  have h2 : 0 ≤ ∑ p, ∑ q, H p q * (K2 p q).re :=
    WPA.schur_sum_nonneg hH (Matrix.PosSemidef.one.kronecker (WPA.posSemidef_normSq_sub_vecMulVec x))
  have hptc : ∀ p q : n × ι, A p.1 q.1 * x p.2 * star (x q.2) =
      K1 p q + (δ : ℂ) * K2 p q - ((δ * N : ℝ) : ℂ) * (if p = q then 1 else 0) := by
    intro p q
    simp only [K1, K2, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Pi.star_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have : p = q := Prod.ext h1 h2
      simp only [this, if_true]
      push_cast; ring
    · have : p ≠ q := fun h => h2 (by rw [h])
      simp only [h1, this, if_true, if_false, h2]
      push_cast; ring
    · have : p ≠ q := fun h => h1 (by rw [h])
      simp only [h1, this, if_false]
      push_cast; ring
    · have : p ≠ q := fun h => h1 (by rw [h])
      simp only [h1, this, if_false]
      push_cast; ring
  have hpt : ∀ p q : n × ι, (A p.1 q.1 * x p.2 * star (x q.2)).re =
      (K1 p q).re + δ * (K2 p q).re - δ * N * (if p = q then 1 else 0) := by
    intro p q
    rw [hptc p q]
    split_ifs <;> simp [Complex.add_re, Complex.sub_re]
  have hsum : ∑ p, ∑ q, H p q * (A p.1 q.1 * x p.2 * star (x q.2)).re =
      ∑ p, ∑ q, H p q * (K1 p q).re + δ * ∑ p, ∑ q, H p q * (K2 p q).re - δ * N * H.trace := by
    simp only [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      Matrix.trace, Matrix.diag]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun q _ hq => by rw [if_neg (Ne.symm hq)]; ring)
        (fun h => absurd (Finset.mem_univ p) h)]
      rw [if_pos rfl]
      ring
  rw [hsum]
  have : 0 ≤ δ * ∑ p, ∑ q, H p q * (K2 p q).re := mul_nonneg hδ h2
  nlinarith

namespace WPA

theorem posSemidef_add_sumNorm {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ)
    (hE : E.IsHermitian) : (E + ((∑ j, ∑ k, ‖E j k‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set c : ℝ := ∑ j, ∑ k, ‖E j k‖
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hE.add (isHermitian_one.smul (Complex.conj_ofReal _))) fun x => ?_
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
  set N : ℝ := ∑ i, ‖x i‖ ^ 2
  have hxx : star x ⬝ᵥ x = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, N, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (star x ⬝ᵥ (E *ᵥ x)).im = 0 := hE.im_star_dotProduct_mulVec_self x
  have hle : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ c * N := by
    have hxj : ∀ j k, ‖x j‖ * ‖x k‖ ≤ N := by
      intro j k
      have h1 : ‖x j‖ ^ 2 ≤ N := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ j)
      have h2 : ‖x k‖ ^ 2 ≤ N := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ k)
      nlinarith [sq_nonneg (‖x j‖ - ‖x k‖)]
    calc ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ j, ∑ k, ‖E j k‖ * (‖x j‖ * ‖x k‖) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
          rw [norm_mul, norm_mul, Pi.star_apply, norm_star]; ring
      _ ≤ ∑ j, ∑ k, ‖E j k‖ * N := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hxj j k) (norm_nonneg _)
      _ = c * N := by simp only [c, Finset.sum_mul]
  rw [hxx, smul_eq_mul, Complex.nonneg_iff]
  constructor
  · rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have := (Complex.abs_re_le_norm (star x ⬝ᵥ (E *ᵥ x))).trans hle
    have := neg_abs_le (star x ⬝ᵥ (E *ᵥ x)).re
    linarith
  · rw [Complex.add_im, him, ← Complex.ofReal_mul, Complex.ofReal_im]; ring

theorem posSemidef_smul_add {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (hG : G.PosSemidef)
    (a : ℝ) : ((a : ℂ) • G + ((max (-a) 0 * ∑ j, ∑ k, ‖G j k‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right (by linarith), zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
    exact hG.smul (by exact_mod_cast ha)
  · rw [max_eq_left (by linarith)]
    have h := (posSemidef_add_sumNorm (-G) hG.isHermitian.neg).smul (a := (-a : ℝ)) (by linarith)
    have hsum : ∑ j, ∑ k, ‖(-G) j k‖ = ∑ j, ∑ k, ‖G j k‖ := by simp
    rw [hsum] at h
    convert h using 1
    ext j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_LinAlg

section Src_Distinct67_WPA_Hats

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

variable {ν : ℕ}

namespace WPA

theorem un_pos {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 2 ≤ n) : 0 < un T n := by
  unfold un
  exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.log_pos hT)

theorem un_le_of_mem {T x : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊T ^ x⌋₊) : un T n ≤ x := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hle : (n : ℝ) ≤ T ^ x := (Nat.le_floor_iff (Real.rpow_nonneg hT0.le x)).mp h2
  have hlog := Real.log_le_log hn0 hle
  rw [Real.log_rpow hT0] at hlog
  unfold un
  rw [div_le_iff₀ (Real.log_pos hT)]
  exact hlog

theorem lt_un_of_not_mem {T x : ℝ} (hT : 1 < T) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ∉ Finset.Icc 1 ⌊T ^ x⌋₊) :
    x < un T n := by
  have hT0 : 0 < T := by linarith
  have h2 : ⌊T ^ x⌋₊ < n := by
    by_contra h
    exact hn (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp h⟩)
  have hlt : T ^ x < n := (Nat.floor_lt (Real.rpow_nonneg hT0.le x)).mp h2
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hT0 x) hlt
  rw [Real.log_rpow hT0] at hlog
  unfold un
  rw [lt_div_iff₀ (Real.log_pos hT)]
  exact hlog

theorem Icc_floor_mono {T x y : ℝ} (hT : 1 ≤ T) (hxy : x ≤ y) :
    Finset.Icc 1 ⌊T ^ x⌋₊ ⊆ Finset.Icc 1 ⌊T ^ y⌋₊ :=
  Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT hxy))

theorem two_le_of_vonMangoldt_ne_zero {n : ℕ} (h : ArithmeticFunction.vonMangoldt n ≠ 0) : 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n <;> simp at h
  · exact h2

theorem hat_eq {n : ℕ} (hn : 1 ≤ n) {v : ℝ} {m₀ : ℕ} (h1 : (m₀ : ℝ) < n * v) (h2 : (n : ℝ) * v ≤ m₀ + 1)
    (m : ℕ) : hat n m v = (if m = m₀ then (m₀ + 1 - n * v) else 0) +
      (if m = m₀ + 1 then (n * v - m₀) else 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < v := by
    have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    by_contra h; push Not at h; nlinarith
  unfold hat
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hm₀ : m₀ = 0
    · subst hm₀
      have hv1 : v ≤ 1 / (n : ℝ) := by rw [le_div_iff₀ hn0]; push_cast at h2; linarith
      rw [if_pos rfl, if_pos ⟨hv, hv1⟩, if_pos rfl, if_neg (by omega)]
      push_cast; ring
    · have hge : (1 : ℝ) ≤ m₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm₀
      have hv1 : ¬ v ≤ 1 / (n : ℝ) := by
        rw [le_div_iff₀ hn0]; linarith
      rw [if_pos rfl, if_neg (fun h => hv1 h.2), if_neg (Ne.symm hm₀), if_neg (by omega)]
      ring
  · rw [if_neg hm0]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    by_cases hA : m = m₀
    · subst hA
      have hne : m ≠ m + 1 := by omega
      rw [if_pos rfl, if_neg hne, add_zero, abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
    · by_cases hB : m = m₀ + 1
      · subst hB
        rw [if_neg hA, if_pos rfl, zero_add]
        push_cast
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rw [if_neg hA, if_neg hB, add_zero]
        rcases Nat.lt_or_gt_of_ne hA with h | h
        · have : (m : ℝ) + 1 ≤ m₀ := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          exact max_eq_left (by linarith)
        · have : (m₀ : ℝ) + 2 ≤ m := by
            have : m₀ + 2 ≤ m := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]
          exact max_eq_left (by linarith)

theorem sum_hat {n : ℕ} (hn : 1 ≤ n) {v : ℝ} {m₀ : ℕ} (h1 : (m₀ : ℝ) < n * v) (h2 : (n : ℝ) * v ≤ m₀ + 1)
    (N : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range N, c m * hat n m v =
      (if m₀ < N then c m₀ * (m₀ + 1 - n * v) else 0) +
        (if m₀ + 1 < N then c (m₀ + 1) * (n * v - m₀) else 0) := by
  simp only [hat_eq hn h1 h2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) m₀, Finset.sum_ite_eq' (Finset.range N) (m₀ + 1)]
  simp only [Finset.mem_range]

theorem exists_node {n : ℕ} {v : ℝ} (hv : 0 < n * v) :
    ∃ m₀ : ℕ, (m₀ : ℝ) < n * v ∧ (n : ℝ) * v ≤ m₀ + 1 := by
  refine ⟨⌈(n : ℝ) * v⌉₊ - 1, ?_, ?_⟩
  · have h1 : 1 ≤ ⌈(n : ℝ) * v⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact hv)
    rw [Nat.cast_sub h1, Nat.cast_one]
    have := Nat.ceil_lt_add_one hv.le
    linarith
  · have h1 : 1 ≤ ⌈(n : ℝ) * v⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact hv)
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    exact Nat.le_ceil _

theorem max_min_interp {A : ℤ} {b : ℕ} (hb : 1 ≤ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 (min ((A : ℝ) - t) b) = (1 - t) * max 0 (min (A : ℝ) b) + t * max 0 (min ((A : ℝ) - 1) b) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rcases le_or_gt A 0 with hA | hA
  · have hAR : (A : ℝ) ≤ 0 := by exact_mod_cast hA
    rw [max_eq_left (min_le_of_left_le (by linarith)), max_eq_left (min_le_of_left_le hAR),
      max_eq_left (min_le_of_left_le (by linarith))]
    ring
  · have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    rcases le_or_gt A b with hAb | hAb
    · have hAbR : (A : ℝ) ≤ b := by exact_mod_cast hAb
      rw [min_eq_left (by linarith), min_eq_left hAbR, min_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have hAbR : (b : ℝ) + 1 ≤ A := by exact_mod_cast hAb
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring

theorem interp_witness {n a b : ℕ} (hn : 1 ≤ n) (ha' : a ≤ n) (hb : 1 ≤ b) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ 1) :
    max 0 (min ((a : ℝ) / n - v) ((b : ℝ) / n)) =
      ∑ m ∈ Finset.range n, max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) * hat n m v := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m₀, h1, h2⟩ := exists_node (mul_pos hn0 hv0)
  rw [sum_hat hn h1 h2]
  have hm₀ : m₀ < n := by
    have : (m₀ : ℝ) < n := lt_of_lt_of_le h1 (by nlinarith)
    exact_mod_cast this
  rw [if_pos hm₀]

  have hlast : (if m₀ + 1 < n then max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) *
      (n * v - m₀) else 0) =
      max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) * (n * v - m₀) := by
    split_ifs with h
    · rfl
    · have : m₀ + 1 = n := by omega
      have hz : max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) = 0 := by
        rw [this]
        apply max_eq_left
        apply min_le_of_left_le
        apply div_nonpos_of_nonpos_of_nonneg _ hn0.le
        have : (a : ℝ) ≤ n := by exact_mod_cast ha'
        linarith
      rw [hz, zero_mul]
  rw [hlast]

  set t : ℝ := n * v - m₀ with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have key := max_min_interp (A := (a : ℤ) - m₀) hb ht0 ht1
  push_cast at key
  have hscale : ∀ x : ℝ, max 0 (min (x / n) ((b : ℝ) / n)) = max 0 (min x b) / n := by
    intro x
    rw [min_div_div_right hn0.le]
    rcases le_total 0 (min x (b : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hn0.le)]
    · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hn0.le), zero_div]
  have e1 : (a : ℝ) / n - v = ((a : ℝ) - m₀ - t) / n := by rw [ht]; field_simp; ring
  have e2 : (m₀ : ℝ) + 1 - n * v = 1 - t := by rw [ht]; ring
  have e3 : ((a : ℝ) - ((m₀ + 1 : ℕ) : ℝ)) = (a : ℝ) - m₀ - 1 := by push_cast; ring
  rw [e1, e2, e3]
  simp only [hscale]
  rw [key]
  ring

end WPA

namespace WPA

theorem phiW_scale (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) :
    phiW W ψ j k u = (ψ⁻¹ : ℂ) * phiW W 1 j k (u / ψ) := by
  simp only [phiW, Complex.ofReal_one, inv_one, one_mul, div_one]

theorem star_stepG (w y : ℝ) : star (stepG w y) = stepG w y := by
  unfold stepG
  by_cases h : y ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + w)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem integral_stepG_mul (A B : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, stepG A z * star (stepG B (z - v)) = ((max 0 (min (A - v) B) : ℝ) : ℂ) := by
  have hpt : (fun z => stepG A z * star (stepG B (z - v))) =
      Set.indicator (Set.Icc (-1 / 2 + v) (min (-1 / 2 + A) (-1 / 2 + B + v))) (fun _ => (1 : ℂ)) := by
    funext z
    rw [star_stepG]
    unfold stepG
    have e : Set.indicator (Set.Icc (-1 / 2 : ℝ) (-1 / 2 + B)) (1 : ℝ → ℂ) (z - v) =
        Set.indicator (Set.Icc (-1 / 2 + v) (-1 / 2 + B + v)) (1 : ℝ → ℂ) z := by
      by_cases h : z - v ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + B)
      · have h' : z ∈ Set.Icc (-1 / 2 + v) (-1 / 2 + B + v) := by
          obtain ⟨h1, h2⟩ := h; constructor <;> linarith
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        rfl
      · have h' : z ∉ Set.Icc (-1 / 2 + v) (-1 / 2 + B + v) := by
          rintro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [e, ← Pi.mul_apply (Set.indicator _ 1) (Set.indicator _ 1) z, ← Set.inter_indicator_one,
      Set.Icc_inter_Icc, max_eq_right (by linarith)]
    rfl
  rw [hpt, MeasureTheory.integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    Complex.real_smul, mul_one]
  congr 1
  rw [max_comm]
  congr 1
  rw [← min_sub_sub_right]
  congr 1 <;> ring

end WPA

theorem Jwin_eq_letter_aux (W : Fin ν → Window) (j k : Fin ν) (hreal : ∀ u, (phiW W 1 j k u).im = 0)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Jwin W ψ T j k s = (Letter.J (fun u => if 0 < u then (phiW W 1 j k u).re else 0) 1).eval ψ T s := by
  simp only [Letter.eval, mul_one, Jwin]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · simp [hΛ]
  · have hu : 0 < un T n / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    rw [if_pos hu, WPA.phiW_scale]
    have hr : phiW W 1 j k (un T n / ψ) = ((phiW W 1 j k (un T n / ψ)).re : ℂ) :=
      Complex.ext (by simp) (by simp [hreal])
    rw [hr]
    simp only [Complex.ofReal_re]
    push_cast
    ring

theorem witness_expand_aux {n : ℕ} (hn : 1 ≤ n) (W : Fin ν → Window) (j k : Fin ν) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n)
    (hj : (W j).g = stepG ((a : ℝ) / n)) (hk : (W k).g = stepG ((b : ℝ) / n))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s =
      ∑ m ∈ Finset.range n,
          ((max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) : ℝ) : ℂ) * (hatLetter n m).eval ψ T s -
        ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hphi : ∀ v : ℝ, 0 ≤ v → phiW W 1 j k v = ((max 0 (min ((a : ℝ) / n - v) ((b : ℝ) / n)) : ℝ) : ℂ) := by
    intro v hv
    simp only [phiW, inv_one, div_one, hj, hk, Complex.ofReal_one, one_mul]
    exact WPA.integral_stepG_mul _ _ hv
  have hconst : (1 / 2 : ℂ) * ∫ z, (W j).g z * star ((W k).g z) = ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) := by
    have h0 := hphi 0 le_rfl
    simp only [phiW, inv_one, div_one, sub_zero, Complex.ofReal_one, one_mul] at h0
    rw [h0, max_eq_right (le_min (by positivity) (by positivity)), min_div_div_right hn0.le]
    push_cast; ring
  unfold Qwin
  rw [hconst]
  congr 1

  have hext : ∀ m ∈ Finset.range n, (hatLetter n m).eval ψ T s =
      ∑ n' ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * hat n m (un T n' / ψ)) /
        Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hm
    have hfrac : ψ * (((m : ℝ) + 1) / n) ≤ ψ := by
      have : ((m : ℝ) + 1) / n ≤ 1 := (div_le_one hn0).mpr hm'
      nlinarith
    simp only [hatLetter, Letter.eval]
    push_cast
    refine Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac) fun n' hn' hn'' => ?_
    have hn1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
    have hlt := WPA.lt_un_of_not_mem hT hn1 hn''
    have hv : ((m : ℝ) + 1) / n < un T n' / ψ := by rw [lt_div_iff₀ hψ]; linarith
    have hz : hat n m (un T n' / ψ) = 0 := by
      have hnv : (m : ℝ) + 1 < n * (un T n' / ψ) := by rwa [div_lt_iff₀' hn0] at hv
      unfold hat
      split_ifs with h0 h1
      · subst h0
        exfalso
        have := h1.2
        rw [le_div_iff₀ hn0] at this
        push_cast at hnv
        linarith
      · rfl
      · rw [abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
    simp [hz]
  rw [Finset.sum_congr rfl fun m hm => by rw [hext m hm]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Jwin
  refine Finset.sum_congr rfl fun n' hn' => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n' = 0
  · simp [hΛ]
  · have hu : 0 < un T n' / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    have hu1 : un T n' / ψ ≤ 1 := by
      rw [div_le_one hψ]
      have := WPA.un_le_of_mem hT hn'
      linarith
    rw [WPA.phiW_scale, hphi _ hu.le, WPA.interp_witness hn ha' hb hu hu1]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

namespace WPA

theorem interp_half {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) :
    1 - 2 * v = ∑ m ∈ Finset.range (n / 2), (1 - 2 * (m : ℝ) / n) * hat n m v := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp heven) two_ne_zero]; norm_num
  obtain ⟨m₀, h1, h2⟩ := exists_node (mul_pos hn0 hv0)
  rw [sum_hat hn1 h1 h2]
  have hm₀ : m₀ < n / 2 := by
    have : (m₀ : ℝ) < ((n / 2 : ℕ) : ℝ) := by rw [hN]; nlinarith
    exact_mod_cast this
  rw [if_pos hm₀]
  have hlast : (if m₀ + 1 < n / 2 then (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) * (n * v - m₀) else 0) =
      (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) * (n * v - m₀) := by
    split_ifs with h
    · rfl
    · have he : m₀ + 1 = n / 2 := by omega
      have : (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) = 0 := by
        rw [he, hN]; field_simp; ring
      rw [this, zero_mul]
  rw [hlast]
  push_cast
  field_simp
  ring

end WPA

theorem half_relation_aux {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    {T : ℝ} (hT : 1 < T) (s : ℂ) :
    letterY.eval ψ T s - 2 * letterX.eval ψ T s =
      ∑ m ∈ Finset.range (n / 2), ((1 - 2 * (m : ℝ) / n : ℝ) : ℂ) * (hatLetter n m).eval ψ T s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hext : ∀ m ∈ Finset.range (n / 2), (hatLetter n m).eval ψ T s =
      ∑ n' ∈ Finset.Icc 1 ⌊T ^ (ψ * (1 / 2))⌋₊, ((ArithmeticFunction.vonMangoldt n' *
        (ψ⁻¹ * hat n m (un T n' / ψ)) / Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) := by
    intro m hm
    have hm2 : 2 * (m + 1) ≤ n := by have := Finset.mem_range.mp hm; omega
    have hm' : ((m : ℝ) + 1) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]
      have : (2 : ℝ) * (m + 1) ≤ n := by exact_mod_cast hm2
      linarith
    have hfrac : ψ * (((m : ℝ) + 1) / n) ≤ ψ * (1 / 2) := mul_le_mul_of_nonneg_left hm' hψ.le
    simp only [hatLetter, Letter.eval]
    push_cast
    refine Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac) fun n' hn' hn'' => ?_
    have hn1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
    have hlt := WPA.lt_un_of_not_mem hT hn1 hn''
    have hv : ((m : ℝ) + 1) / n < un T n' / ψ := by rw [lt_div_iff₀ hψ]; linarith
    have hz : hat n m (un T n' / ψ) = 0 := by
      have hnv : (m : ℝ) + 1 < n * (un T n' / ψ) := by rwa [div_lt_iff₀' hn0] at hv
      unfold hat
      split_ifs with h0 h1
      · subst h0
        exfalso
        have := h1.2
        rw [le_div_iff₀ hn0] at this
        push_cast at hnv
        linarith
      · rfl
      · rw [abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
    simp [hz]
  rw [Finset.sum_congr rfl fun m hm => by rw [hext m hm]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [letterY, letterX, Letter.eval]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n' hn' => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n' = 0
  · simp [hΛ]
  · have hu : 0 < un T n' / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    have hu1 : un T n' / ψ ≤ 1 / 2 := by
      rw [div_le_iff₀ hψ]
      have := WPA.un_le_of_mem hT hn'
      linarith
    have hon : ∀ σ : ℝ → ℝ, onHalf σ (un T n' / ψ) = σ (un T n' / ψ) := fun σ => if_pos ⟨hu, hu1⟩
    rw [hon, hon]
    have key := WPA.interp_half hn heven hu hu1
    have e : ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * 1) / Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) -
        2 * (((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * (un T n' / ψ)) / Real.log T : ℝ) : ℂ) *
          (n' : ℂ) ^ (-s)) =
        ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * (1 - 2 * (un T n' / ψ))) / Real.log T : ℝ) : ℂ) *
          (n' : ℂ) ^ (-s) := by push_cast; ring
    rw [e, key]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

end Distinct67
end
end Src_Distinct67_WPA_Hats
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
