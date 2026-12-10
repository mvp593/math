/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part18
import Lean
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

section Src_LowBand_Defs

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

def bcoefP (P : ℝ → ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * P (Real.log (ymol θ T / k) / Real.log (ymol θ T))

def BmolP (P : ℝ → ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Krange θ T, (bcoefP P θ T k : ℂ) * (k : ℂ) ^ (-s)

def primeSet (s₀ T : ℝ) : Finset ℕ := (Krange s₀ T).filter Nat.Prime

def vcoef (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  Real.log n / Real.log T * f (Real.log n / Real.log T)

def primePoly (f : ℝ → ℝ) (s₀ T : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet s₀ T, (vcoef f T p : ℂ) * (p : ℂ) ^ (-s)

def ptaper (P : ℝ → ℝ) (θ t : ℝ) : ℝ := P (1 - t / θ)

structure Data where
  P : ℝ → ℝ
  f : ℝ → ℝ
  θ : ℝ
  s₀ : ℝ
  hP : ContDiff ℝ 1 P
  hf : ContDiff ℝ 1 f
  hθ : 0 < θ
  hθ' : θ < 1 / 2
  hs : 0 < s₀
  hs' : s₀ < 1 / 2

namespace Data
variable (D : Data)

def θs : ℝ := max D.θ D.s₀

abbrev b (T : ℝ) (k : ℕ) : ℝ := bcoefP D.P D.θ T k

abbrev S (T : ℝ) : Finset ℕ := primeSet D.s₀ T

def v (T : ℝ) (n : ℕ) : ℝ := if n ∈ primeSet D.s₀ T then vcoef D.f T n else 0

abbrev B (T : ℝ) (s : ℂ) : ℂ := BmolP D.P D.θ T s

abbrev V (T : ℝ) (s : ℂ) : ℂ := primePoly D.f D.s₀ T s

end Data

def ZV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * D.B T s * (starRingEnd ℂ) (D.V T s))

def ZD (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def Zp (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def ZE (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def cc (D : Data) (T : ℝ) (k m p : ℕ) : ℝ := D.b T k * dco (Xtr T) m * D.v T p

def tri (D : Data) (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T), F k m p

def ccs (D : Data) (T : ℝ) (k m p : ℕ) : ℂ :=
  ((cc D T k m p / Real.sqrt ((m : ℝ) * k * p) : ℝ) : ℂ)

def PoleV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))

def GamV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * Gam w T ((m : ℝ) * k / p)

def PsV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * Pside w T ((m : ℝ) * k / p)

def ReflV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((p : ℝ) * n))))

def GdiagV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  (D.b T 1 : ℂ) * ∑ p ∈ D.S T, ((D.v T p * Real.log p / p : ℝ) : ℂ) * Gam w T 1

def GoffV (w : Weight) (D : Data) (T : ℝ) : ℂ := GamV w D T - GdiagV w D T

def pois (D : Data) (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
    ∑' n : ℕ, (Λ n : ℂ) * F k (n * p)

def J0V (w : Weight) (D : Data) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0

def JneV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j

def LsumV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j

def acoefV (k p M : ℕ) : ℝ := ∑ n ∈ M.divisors, Λ n * Real.log ((n : ℝ) * p / k)

def LinVp (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)

def AV (D : Data) (T : ℝ) (k u : ℕ) : ℝ :=
  ∑ p ∈ D.S T, if p ∣ u then D.v T p * acoefV k p (u / p) else 0

def LinV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) * ∑' u : ℕ, (AV D T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)

def MainV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (AV D T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)

def F1 (D : Data) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf

def F2 (D : Data) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)

def kred (k p : ℕ) : ℕ := k / Nat.gcd k p

def Iper (w : Weight) (K : ℕ) (Y c : ℝ) : ℝ :=
  ∑' M : ℕ, (BHB.MT.kap2 M + c * Real.log M) * rmean K M * BHB.MT.Hsym w.h (M / Y)

def Qpoly (β₀ β₁ t : ℝ) : ℝ := t ^ 2 / 2 + β₁ * t + β₀

def Aadd (d : ℕ) : ℝ := ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((q : ℝ) / ((q : ℝ) - 1))

structure Betas where
  β₀ : ℝ
  β₁ : ℝ
  βL : ℝ

def Gdiv (β : Betas) (K : ℕ) (Y c : ℝ) : ℝ :=
  ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) *
    (Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL))

abbrev δ : ℝ := 1 / 65536

structure SmoothSums (w : Weight) (β : Betas) : Prop where
  kap2 : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * Qpoly β.β₀ β.β₁ (Real.log Y)|
      ≤ C * Y ^ (1 - δ)
  one : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y| ≤ C
  log : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * (Real.log Y + β.βL)|
      ≤ C * (1 + Real.log Y)
  val : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ q : ℕ, q.Prime →
    Summable (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y / ((q : ℝ) - 1)|
      ≤ C * (1 + Real.log Y)

def Phi (D : Data) (β : Betas) (T : ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ Krange D.θ T, D.b T k *
    Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) / (Nat.totient (kred k p) : ℝ)

end LowBand
end
end Src_LowBand_Defs

section Src_LowBand_Bounds

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace BoundsAux

theorem exists_bound_C1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |g x| ≤ M ∧ |deriv g x| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨max (max M₁ M₂) 1, le_max_right _ _, fun x hx => ⟨?_, ?_⟩⟩
  · have h := hM₁ x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h := hM₂ x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem norm_term_eq (c : ℝ) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ‖(c : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ = |c| / Real.sqrt k := by
  have hs : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hk,
    Complex.neg_re, hs, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg k)]
  exact (div_eq_mul_inv _ _).symm

theorem sum_Krange_inv_sqrt_le {a T : ℝ} (hT0 : 0 ≤ T) :
    ∑ k ∈ Krange a T, 1 / Real.sqrt k ≤ 2 * T ^ (a / 2) := by
  calc ∑ k ∈ Krange a T, 1 / Real.sqrt k ≤ 2 * Real.sqrt (⌊ymol a T⌋₊ : ℝ) :=
        BHB.Red.sum_Icc_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt (T ^ a) := by
        have h1 : ((⌊ymol a T⌋₊ : ℕ) : ℝ) ≤ T ^ a := Nat.floor_le (Real.rpow_nonneg hT0 a)
        have := Real.sqrt_le_sqrt h1
        linarith
    _ = 2 * T ^ (a / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
        congr 2
        ring

theorem norm_sum_le_of_subset {a T M : ℝ} (hT0 : 0 ≤ T) (hM0 : 0 ≤ M) {s : Finset ℕ}
    (hs : s ⊆ Krange a T) (c : ℕ → ℝ) (hc : ∀ k ∈ s, |c k| ≤ M) (t : ℝ) :
    ‖∑ k ∈ s, (c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ 2 * M * T ^ (a / 2) := by
  calc ‖∑ k ∈ s, (c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖
      ≤ ∑ k ∈ s, ‖(c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, |c k| / Real.sqrt k :=
        Finset.sum_congr rfl fun k hk => norm_term_eq _ (BHB.Red.one_le_of_mem_Krange (hs hk)) t
    _ ≤ ∑ k ∈ s, M * (1 / Real.sqrt k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hc k hk) (Real.sqrt_nonneg _)
    _ ≤ ∑ k ∈ Krange a T, M * (1 / Real.sqrt k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => by positivity)
    _ = M * ∑ k ∈ Krange a T, 1 / Real.sqrt k := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (2 * T ^ (a / 2)) := mul_le_mul_of_nonneg_left (sum_Krange_inv_sqrt_le hT0) hM0
    _ = 2 * M * T ^ (a / 2) := by ring

theorem sum_primeSet_log_div_le {a T : ℝ} (ha : 0 ≤ a) (hT : 1 ≤ T) :
    ∑ p ∈ primeSet a T, Real.log p / p ≤ a * Real.log T + (Real.log 4 + 4) := by
  have hT0 : 0 < T := by linarith
  have hx : 1 ≤ T ^ a := Real.one_le_rpow hT ha
  have hm := (abs_le.mp (BHB.MT.mertens_Icc hx)).2
  rw [Real.log_rpow hT0] at hm
  have hsub : primeSet a T ⊆ Finset.Icc 1 ⌊T ^ a⌋₊ := fun p hp => (Finset.mem_filter.mp hp).1
  calc ∑ p ∈ primeSet a T, Real.log p / p = ∑ p ∈ primeSet a T, Λ p / p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ a⌋₊, Λ n / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    _ ≤ a * Real.log T + (Real.log 4 + 4) := by linarith

end BoundsAux

variable (D : Data)

theorem Data.exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ M ∧ |deriv D.P x| ≤ M :=
  BoundsAux.exists_bound_C1 D.hP

theorem Data.exists_Mf : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M ∧ |deriv D.f x| ≤ M :=
  BoundsAux.exists_bound_C1 D.hf

theorem mem_S_iff {T : ℝ} (hT : 1 < T) {p : ℕ} : p ∈ D.S T ↔ p.Prime ∧ (p:ℝ) ≤ T ^ D.s₀ := by
  have h0 : (0:ℝ) ≤ T ^ D.s₀ := Real.rpow_nonneg (by linarith) _
  show p ∈ (Finset.Icc 1 ⌊T ^ D.s₀⌋₊).filter Nat.Prime ↔ _
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff h0).mp h2⟩
  · rintro ⟨hp, h2⟩
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff h0).mpr h2⟩, hp⟩

theorem abs_b_le {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange D.θ T) : |D.b T k| ≤ M := by
  have hθ := D.hθ
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hky : (k : ℝ) ≤ T ^ D.θ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) D.θ)).mp (Finset.mem_Icc.mp hk).2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 < T ^ D.θ := Real.one_lt_rpow hT hθ
  have hly : 0 < Real.log (T ^ D.θ) := Real.log_pos hy1
  show |bcoefP D.P D.θ T k| ≤ M
  unfold bcoefP ymol
  rw [abs_mul]
  have h1 : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hx0 : 0 ≤ Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr hky)) hly.le
  have hx1 : Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ) ≤ 1 := by
    rw [div_le_one hly]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) hk1')
  have hP := hM _ ⟨hx0, hx1⟩
  calc _ ≤ 1 * |D.P (Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ))| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ M := by rw [one_mul]; exact hP

theorem b_eq_zero_of_not_squarefree {T : ℝ} {k : ℕ} (hk : ¬ Squarefree k) : D.b T k = 0 := by
  show bcoefP D.P D.θ T k = 0
  unfold bcoefP
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk, Int.cast_zero, zero_mul]

theorem abs_v_le {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    |D.v T n| ≤ M * (Real.log n / Real.log T) ∧ |D.v T n| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hL : 0 < Real.log T := Real.log_pos hT
  have hx0 : 0 ≤ Real.log n / Real.log T := div_nonneg (Real.log_natCast_nonneg n) hL.le
  by_cases hn : n ∈ D.S T
  · have hv : D.v T n = vcoef D.f T n := if_pos hn
    obtain ⟨hp, hpT⟩ := (mem_S_iff D hT).mp hn
    have hx1 : Real.log n / Real.log T ≤ 1 := by
      rw [div_le_one hL]
      have hp0 : (0:ℝ) < n := by exact_mod_cast hp.pos
      calc Real.log n ≤ Real.log (T ^ D.s₀) := Real.log_le_log hp0 hpT
        _ = D.s₀ * Real.log T := Real.log_rpow (by linarith) _
        _ ≤ 1 * Real.log T := mul_le_mul_of_nonneg_right (by linarith [D.hs']) hL.le
        _ = Real.log T := one_mul _
    have hf := hM _ ⟨hx0, hx1⟩
    have h1 : |D.v T n| ≤ M * (Real.log n / Real.log T) := by
      rw [hv]
      unfold vcoef
      rw [abs_mul, abs_of_nonneg hx0, mul_comm M]
      exact mul_le_mul_of_nonneg_left hf hx0
    refine ⟨h1, h1.trans ?_⟩
    calc M * (Real.log n / Real.log T) ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM0
      _ = M := mul_one M
  · have hv : D.v T n = 0 := if_neg hn
    rw [hv, abs_zero]
    exact ⟨mul_nonneg hM0 hx0, hM0⟩

theorem v_of_mem {T : ℝ} {n : ℕ} (hn : n ∈ D.S T) : D.v T n = vcoef D.f T n :=
  if_pos hn

theorem norm_B_le : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖D.B T (1/2 + t*I)‖ ≤ C * T ^ (D.θ/2) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_MP
  refine ⟨2 * M, fun T hT t => ?_⟩
  have hT1 : 1 < T := by linarith
  exact BoundsAux.norm_sum_le_of_subset (by linarith) (by linarith) subset_rfl (fun k => D.b T k)
    (fun k hk => abs_b_le D (fun x hx => (hM x hx).1) hT1 hk) t

theorem norm_V_le : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖D.V T (1/2 + t*I)‖ ≤ C * T ^ (D.s₀/2) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  refine ⟨2 * M, fun T hT t => ?_⟩
  have hT1 : 1 < T := by linarith
  refine BoundsAux.norm_sum_le_of_subset (by linarith) (by linarith) (Finset.filter_subset _ _)
    (fun p => vcoef D.f T p) (fun p hp => ?_) t
  rw [← v_of_mem D hp]
  exact (abs_v_le D (fun x hx => (hM x hx).1) hT1 p).2

theorem sums_k : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange D.θ T, |D.b T k| ≤ C * T ^ D.θ ∧
    ∑ k ∈ Krange D.θ T, |D.b T k| / k ≤ C * Real.log T := by
  obtain ⟨M, hM1, hM⟩ := D.exists_MP
  refine ⟨3 * M, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hb : ∀ k ∈ Krange D.θ T, |D.b T k| ≤ M := fun k hk =>
    abs_b_le D (fun x hx => (hM x hx).1) hT1 hk
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hy0 : 0 ≤ T ^ D.θ := Real.rpow_nonneg hT0.le _
  have hθ0 := D.hθ
  have hθ1 := D.hθ'
  constructor
  · calc ∑ k ∈ Krange D.θ T, |D.b T k| ≤ ∑ k ∈ Krange D.θ T, M := Finset.sum_le_sum hb
      _ = (Krange D.θ T).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.θ * M := mul_le_mul_of_nonneg_right (BHB.Red.BD.card_Krange_le hT0.le) hM0
      _ ≤ 3 * M * T ^ D.θ := by nlinarith [mul_nonneg hM0 hy0]
  · have hN : 0 < ⌊ymol D.θ T⌋₊ := Nat.floor_pos.mpr (Real.one_lt_rpow hT1 D.hθ).le
    calc ∑ k ∈ Krange D.θ T, |D.b T k| / k ≤ ∑ k ∈ Krange D.θ T, M * (1 / (k:ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hb k hk) (Nat.cast_nonneg k)
      _ = M * ∑ k ∈ Krange D.θ T, 1 / (k:ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (BHB.Arith.sum_Icc_one_div_le_one_add_log _) hM0
      _ ≤ M * (1 + D.θ * Real.log T) := by
          have h1 : ((⌊ymol D.θ T⌋₊ : ℕ) : ℝ) ≤ T ^ D.θ := Nat.floor_le hy0
          have h2 := Real.log_le_log (by exact_mod_cast hN) h1
          rw [Real.log_rpow hT0] at h2
          exact mul_le_mul_of_nonneg_left (by linarith) hM0
      _ ≤ 3 * M * Real.log T := by
          have h3 : 1 + D.θ * Real.log T ≤ 3 * Real.log T := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h3 hM0]

theorem sums_p (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ∑ p ∈ D.S T, |D.v T p| / p ≤ C ∧ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ p ∈ D.S T, |D.v T p| ≤ C * T ^ D.s₀ ∧ ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ C * Real.log T := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  have hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M := fun x hx => (hM x hx).1
  have hK0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  refine ⟨M * (1 + 2 * (Real.log 4 + 4)), 2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : 0 < Real.log T := by linarith
  have hs0 := D.hs
  have hs1 := D.hs'
  have hmert := BoundsAux.sum_primeSet_log_div_le D.hs.le hT1.le
  have hlogp : ∀ p ∈ D.S T, 0 ≤ Real.log p / (p:ℝ) := fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have h1 : ∑ p ∈ D.S T, |D.v T p| / p ≤ M * (1 + 2 * (Real.log 4 + 4)) := by
    have hKL : M * (Real.log 4 + 4) / Real.log T ≤ M * (2 * (Real.log 4 + 4)) := by
      rw [div_le_iff₀ hL]
      have : 0 ≤ M * (Real.log 4 + 4) := mul_nonneg hM0 hK0
      nlinarith [mul_nonneg this (show 0 ≤ 2 * Real.log T - 1 by linarith)]
    have hsM : M * D.s₀ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith) hM0
    calc ∑ p ∈ D.S T, |D.v T p| / p ≤ ∑ p ∈ D.S T, M / Real.log T * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          calc |D.v T p| / p ≤ M * (Real.log p / Real.log T) / p :=
                div_le_div_of_nonneg_right (abs_v_le D hMf hT1 p).1 (Nat.cast_nonneg p)
            _ = M / Real.log T * (Real.log p / p) := by ring
      _ = M / Real.log T * ∑ p ∈ D.S T, Real.log p / p := (Finset.mul_sum _ _ _).symm
      _ ≤ M / Real.log T * (D.s₀ * Real.log T + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left hmert (div_nonneg hM0 hL.le)
      _ = M * D.s₀ + M * (Real.log 4 + 4) / Real.log T := by
          field_simp
      _ ≤ M * (1 + 2 * (Real.log 4 + 4)) := by linarith
  have h2 : ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1+η)) ≤ ∑ p ∈ D.S T, |D.v T p| / p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast ((mem_S_iff D hT1).mp hp).1.one_lt.le
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have h3 : ∑ p ∈ D.S T, |D.v T p| ≤ M * (1 + 2 * (Real.log 4 + 4)) * T ^ D.s₀ := by
    have hc0 : (D.S T).card ≤ (Krange D.s₀ T).card := Finset.card_filter_le _ _
    have hc : ((D.S T).card : ℝ) ≤ T ^ D.s₀ :=
      (Nat.cast_le.mpr hc0).trans (BHB.Red.BD.card_Krange_le hT0.le)
    have hy : 0 ≤ T ^ D.s₀ := Real.rpow_nonneg hT0.le _
    calc ∑ p ∈ D.S T, |D.v T p| ≤ ∑ p ∈ D.S T, M :=
          Finset.sum_le_sum fun p _ => (abs_v_le D hMf hT1 p).2
      _ = (D.S T).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.s₀ * M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ M * (1 + 2 * (Real.log 4 + 4)) * T ^ D.s₀ := by
          nlinarith [mul_nonneg (mul_nonneg hM0 hK0) hy]
  have h4 : ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ M * (1 + 2 * (Real.log 4 + 4)) * Real.log T := by
    have hlin : D.s₀ * Real.log T + (Real.log 4 + 4) ≤ (1 + 2 * (Real.log 4 + 4)) * Real.log T := by
      nlinarith [mul_nonneg hK0 (show 0 ≤ 2 * Real.log T - 1 by linarith),
        mul_nonneg (show 0 ≤ 1 - D.s₀ by linarith) hL.le]
    calc ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ ∑ p ∈ D.S T, M * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (abs_v_le D hMf hT1 p).2 (hlogp p hp)
      _ = M * ∑ p ∈ D.S T, Real.log p / p := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (D.s₀ * Real.log T + (Real.log 4 + 4)) := mul_le_mul_of_nonneg_left hmert hM0
      _ ≤ M * ((1 + 2 * (Real.log 4 + 4)) * Real.log T) := mul_le_mul_of_nonneg_left hlin hM0
      _ = M * (1 + 2 * (Real.log 4 + 4)) * Real.log T := by ring
  exact ⟨h1, h2.trans h1, h3, h4⟩

end LowBand
end
end Src_LowBand_Bounds

section Src_LowBand_Split

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace SplitAux

theorem norm_BV_le (hRH : RiemannHypothesis) (D : Data) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((D.θ + D.s₀) / 2) := by
  obtain ⟨CB, hCB⟩ := norm_B_le D
  obtain ⟨CV, hCV⟩ := norm_V_le D
  refine ⟨|CB| * |CV|, by positivity, fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := hCV T hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖D.B T ρ‖ ≤ |CB| * T ^ (D.θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h2' : ‖D.V T ρ‖ ≤ |CV| * T ^ (D.s₀ / 2) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  calc ‖D.B T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (D.θ / 2)) * (|CV| * T ^ (D.s₀ / 2)) :=
        mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
    _ = |CB| * |CV| * T ^ ((D.θ + D.s₀) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring

theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le hRH D
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((D.θ + D.s₀) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((D.θ + D.s₀) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((D.θ + D.s₀) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((D.θ + D.s₀) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((D.θ + D.s₀) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem DBV_eq (D : Data) (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ p ∈ D.S T, (vcoef D.f T p : ℂ) * (starRingEnd ℂ) ((p : ℂ) ^ (-s)) := by
    simp only [Data.V, primePoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)
      = (∑ p ∈ D.S T, (vcoef D.f T p : ℂ) * (starRingEnd ℂ) ((p : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange D.θ T, (D.b T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, Data.B, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hv : D.v T p = vcoef D.f T p := by
    unfold Data.v
    rw [if_pos hp]
  dsimp only
  unfold cc
  rw [hv, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem triple_mul (s t u : Finset ℕ) (a b c : ℕ → ℝ) :
    ∑ p ∈ s, ∑ k ∈ t, ∑ m ∈ u, a p * b k * c m
      = (∑ p ∈ s, a p) * (∑ k ∈ t, b k) * (∑ m ∈ u, c m) := by
  have h1 : ∀ p k, ∑ m ∈ u, a p * b k * c m = a p * b k * ∑ m ∈ u, c m :=
    fun p k => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ p, ∑ k ∈ t, a p * b k * ∑ m ∈ u, c m = a p * (∑ k ∈ t, b k) * ∑ m ∈ u, c m := by
    intro p
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [h1, h2]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

theorem triple_two (s t u : Finset ℕ) (a b c a' b' c' : ℕ → ℝ) (e : ℝ) :
    ∑ p ∈ s, ∑ k ∈ t, ∑ m ∈ u, (a p * b k * c m + a' p * b' k * c' m) * e
      = ((∑ p ∈ s, a p) * (∑ k ∈ t, b k) * (∑ m ∈ u, c m)
        + (∑ p ∈ s, a' p) * (∑ k ∈ t, b' k) * (∑ m ∈ u, c' m)) * e := by
  rw [← triple_mul, ← triple_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]

theorem one_le_of_mem_S (D : Data) {T : ℝ} {p : ℕ} (hp : p ∈ D.S T) : 1 ≤ p :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

theorem log_sq_le {T : ℝ} (hT : 1 ≤ T) : Real.log T ^ 2 ≤ 4 * T := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hs0 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have h1 : Real.log (Real.sqrt T) = Real.log T / 2 := Real.log_sqrt hT0.le
  have h2 : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 := Real.log_le_sub_one_of_pos hs0
  have h3 : Real.log T ≤ 2 * Real.sqrt T := by linarith
  have h4 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  calc Real.log T ^ 2 ≤ (2 * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hL0 h3 2
    _ = 4 * T := by rw [mul_pow, h4]; norm_num

end SplitAux

theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZV w D T = -ZD w D T + Zp w D T + ZE w D T := by
  obtain ⟨h1, h2, h3⟩ := SplitAux.summable_pieces hRH w D hT
  unfold ZV ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring

theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp w D T‖ ≤ C * T ^ (3/4 + (D.θ + D.s₀)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := SplitAux.norm_BV_le hRH D
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((D.θ + D.s₀) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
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
    calc ‖ptr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((D.θ + D.s₀) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w (F := fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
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
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (D.θ + D.s₀)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp

theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE w D T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := SplitAux.norm_BV_le hRH D
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((D.θ + D.s₀) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((D.θ + D.s₀) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.hθ', D.hs'])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity

  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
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
      calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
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
  have h1 := (norm_zsum_le w (F := fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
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

theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZD w D T = tri D T fun k m p => ccs D T k m p * Kx w.h T ((m:ℝ) * k / p) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), SplitAux.one_le_of_mem_S D hp⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (SplitAux.DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)))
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

theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZD w D T = PoleV w D T + GamV w D T - PsV w D T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri hRH w D hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast SplitAux.one_le_of_mem_S D hp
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

theorem norm_PoleV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV w D T‖ ≤ C * T ^ (1/2 + D.θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := sums_k D
  obtain ⟨Cp, Tp, hp⟩ := sums_p D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3, -⟩ := hp T hTp

  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCp : 0 ≤ Cp :=
    (Finset.sum_nonneg fun p _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans hp1
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ D.θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 D.θ)
    linarith

  have hS : ‖PoleV w D T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |D.b T k| * dco (Xtr T) m
        + |D.v T p| * (|D.b T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast SplitAux.one_le_of_mem_S D hp
    have hcc : |cc D T k m p| = |D.b T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |D.b T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |D.b T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |D.b T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |D.b T k| * dco (Xtr T) m
            + |D.v T p| * (|D.b T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS

  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange D.θ T, |D.b T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange D.θ T, |D.b T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.θ T, |D.b T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.θ T, |D.b T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.s₀ * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.s₀ * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.s₀ ≤ T ^ (1 / 2 : ℝ) * T ^ D.θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs', D.hθ])
    calc T ^ D.s₀ * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ D.θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV w D T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.θ T, |D.b T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.θ T, |D.b T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.s₀ * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + D.θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end LowBand
end
end Src_LowBand_Split

section Src_LowBand_Gamma

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace GammaAux

theorem kappa_lt_gap (D : Data) (κ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, κ * (T ^ D.s₀ + 1) < T := by
  refine ⟨4 * κ ^ 2 + 4, by nlinarith [sq_nonneg κ], fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by nlinarith [sq_nonneg κ]
  have hT0 : 0 ≤ T := by linarith
  set s := Real.sqrt T with hs
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hT1
  have hκs : 2 * |κ| < s := by
    rw [hs]
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    rw [mul_pow, sq_abs]; linarith
  have hrp : T ^ D.s₀ ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs'])
  have hrp0 : 0 ≤ T ^ D.s₀ := Real.rpow_nonneg hT0 _
  calc κ * (T ^ D.s₀ + 1) ≤ |κ| * (T ^ D.s₀ + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    _ ≤ |κ| * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
    _ = (2 * |κ|) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right hκs (by linarith)
    _ = T := by rw [← hs2]; ring

theorem mem_S {D : Data} {T : ℝ} (hT : 0 ≤ T) {p : ℕ} (hp : p ∈ D.S T) :
    p.Prime ∧ (p : ℝ) ≤ T ^ D.s₀ := by
  unfold Data.S primeSet Krange at hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  refine ⟨hp.2, ?_⟩
  have h1 : (p : ℝ) ≤ (⌊ymol D.s₀ T⌋₊ : ℝ) := by exact_mod_cast hp.1.2
  exact h1.trans (Nat.floor_le (by unfold ymol; positivity))

end GammaAux

theorem norm_Gam_near (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ x : ℝ, 0 < x → w.kappa < T * |Real.log x| →
    ‖Gam w T x‖ ≤ C * T / (1 + T ^ 2 * Real.log x ^ 2) + C / T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  refine ⟨max Cg CR, 2, fun T hT x hx hκ => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -(Real.log x) / Real.log T := ⟨_, rfl⟩
  have hA : TMA.Asc T σ * 1 = -(T * Real.log x) := by
    unfold TMA.Asc; rw [hσ]; field_simp
  rw [← gamma_Fpk w hT0 x, Fpk_eq_Fx w hT1 x, ← hσ,
    TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hpk : TMA.packet w.k T σ 0 1 = 0 := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_neg, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
    rw [abs_mul, abs_of_pos hT0]; exact hκ
  rw [hpk, mul_zero, zero_add]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / (1 + (-(T * Real.log x)) ^ 2) := hCg T hT2 _
  have h2 : (-(T * Real.log x)) ^ 2 = T ^ 2 * Real.log x ^ 2 := by ring
  rw [h2] at hk
  have hR := hCR T hT1.le (-(T * Real.log x))
  have hden : 0 < 1 + T ^ 2 * Real.log x ^ 2 := by positivity
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ max Cg CR * T / (1 + T ^ 2 * Real.log x ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    calc T * ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
        ≤ T * (Cg / (1 + T ^ 2 * Real.log x ^ 2)) := by gcongr
      _ ≤ T * (max Cg CR / (1 + T ^ 2 * Real.log x ^ 2)) := by
          gcongr; exact le_max_left _ _
      _ = max Cg CR * T / (1 + T ^ 2 * Real.log x ^ 2) := by ring
  have hR' : ‖TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖ ≤ max Cg CR / T :=
    hR.trans (by gcongr; exact le_max_right _ _)
  exact (norm_add_le _ _).trans (add_le_add hk' hR')

theorem Gam_one (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Gam w T 1 - ((w.kap1 * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)‖ ≤ C * T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  refine ⟨Cg + CR, 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hσ : -(Real.log 1) / Real.log T = 0 := by simp
  have hA : TMA.Asc T 0 * 1 = 0 := by unfold TMA.Asc; ring
  rw [← gamma_Fpk w hT0 1, Fpk_eq_Fx w hT1 1, hσ, TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hk0 : w.k 0 = ((w.kap1 / (2 * π) : ℝ) : ℂ) := by
    have h := w.inv 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero] at h
    rw [← h, integral_complex_ofReal]
    unfold TMA.HeightWeight.kap1
    push_cast; ring
  have hpk : TMA.packet w.k T 0 0 1 = (T : ℂ) * ((w.kap1 / (2 * π) : ℝ) : ℂ) := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_zero, hk0]
  rw [hpk]
  have hsplit : (Real.log (T / (2 * π)) : ℂ) * ((T : ℂ) * ((w.kap1 / (2 * π) : ℝ) : ℂ))
      + (T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0 + TMA.Kernel.Rterm w.toHeightWeight T 0
      - ((w.kap1 * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)
      = (T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0 + TMA.Kernel.Rterm w.toHeightWeight T 0 := by
    push_cast; ring
  rw [hsplit]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T 0‖ ≤ Cg := by
    have h := hCg T hT2 0
    have h' : Cg / (1 + (0:ℝ) ^ 2) = Cg := by norm_num
    rw [h'] at h
    exact h
  have hR := hCR T hT1.le 0
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0‖ ≤ Cg * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    nlinarith
  have hR' : ‖TMA.Kernel.Rterm w.toHeightWeight T 0‖ ≤ CR * T := by
    refine hR.trans ?_
    have hTT : 1 ≤ T * T := by nlinarith
    rw [div_le_iff₀ hT0]; nlinarith [mul_le_mul_of_nonneg_left hTT hCR0]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Cg * T + CR * T := add_le_add hk' hR'
    _ = (Cg + CR) * T := by ring

theorem GamV_diag (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, GoffV w D T = tri D T fun k m p =>
    if m * k = p then 0 else ccs D T k m p * Gam w T ((m:ℝ) * k / p) := by
  refine ⟨2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h1K : 1 ∈ Krange D.θ T := by
    unfold Krange ymol
    refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
    rw [Nat.cast_one]; exact Real.one_le_rpow hT1 D.hθ.le
  have key : ∀ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m * k = p then ccs D T k m p * Gam w T ((m:ℝ) * k / p) else 0)
      = (D.b T 1 : ℂ) * (((D.v T p * Real.log p / p : ℝ) : ℂ) * Gam w T 1) := by
    intro p hp
    obtain ⟨hpp, hpT⟩ := GammaAux.mem_S hT0.le hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpX : (p : ℝ) ≤ Xtr T := by
      refine hpT.trans ?_
      unfold Xtr
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs'])
    have hX0 : 0 < Xtr T := by unfold Xtr; positivity
    have hpM : p ∈ Mrange (Xtr T) := by
      unfold Mrange
      refine Finset.mem_Icc.mpr ⟨hpp.one_lt.le, Nat.le_floor ?_⟩
      linarith
    rw [Finset.sum_eq_single 1]
    · simp only [mul_one]
      rw [Finset.sum_ite_eq' (Mrange (Xtr T)) p, if_pos hpM]
      have hdco : dco (Xtr T) p = Real.log p := by
        unfold dco
        rw [vcut_of_abs_le_one, mul_one]
        rw [abs_of_nonneg (by positivity), div_le_one hX0]; exact hpX
      have hsq : Real.sqrt ((p : ℝ) * ((1 : ℕ) : ℝ) * p) = p := by
        rw [Nat.cast_one, mul_one]; exact Real.sqrt_mul_self hpR.le
      have hx1 : (p : ℝ) * ((1 : ℕ) : ℝ) / p = 1 := by
        rw [Nat.cast_one, mul_one, div_self hpR.ne']
      unfold ccs cc
      rw [hsq, hx1, hdco]
      push_cast; ring
    · intro k hk hk1
      refine Finset.sum_eq_zero fun m hm => ?_
      split_ifs with h
      · have hdvd : k ∣ p := ⟨m, by rw [← h]; ring⟩
        rcases hpp.eq_one_or_self_of_dvd k hdvd with h1 | h1
        · exact absurd h1 hk1
        · subst h1
          have hm1 : m = 1 := by
            have hk0 : 0 < k := hpp.pos
            have : m * k = 1 * k := by rw [h, one_mul]
            exact Nat.eq_of_mul_eq_mul_right hk0 this
          subst hm1
          simp [ccs, cc, dco_one]
      · rfl
    · intro h; exact absurd h1K h
  unfold GoffV GamV GdiagV
  rw [sub_eq_iff_eq_add, Finset.mul_sum]
  unfold tri
  rw [← Finset.sum_congr rfl key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m * k = p <;> simp [h]

namespace GammaAux

theorem kappa_lt_mul_log {κ T : ℝ} (hT : 0 < T) {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (hne : p ≠ N) (hgap : κ * ((p:ℝ) + 1) < T) : κ < T * |Real.log ((N:ℝ) / p)| := by
  have hg := FejerPrimeMoments.integer_gap hp hN hne
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.log_div hNR.ne' hpR.ne', abs_sub_comm]
  have h2 : κ < T * (1 / ((p : ℝ) + 1)) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]; exact hgap
  exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hg hT.le)

theorem sqrt_rpow_le {T a : ℝ} (hT : 1 ≤ T) (ha : a ≤ 1 / 2) : Real.sqrt (T ^ a) ≤ T ^ (1/4 : ℝ) := by
  have hT0 : 0 ≤ T := by linarith
  have hq : (T ^ (1/4 : ℝ)) ^ 2 = T ^ (1/2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  calc Real.sqrt (T ^ a) ≤ Real.sqrt ((T ^ (1/4 : ℝ)) ^ 2) := by
        rw [hq]; exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le hT ha)
    _ = T ^ (1/4 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hT0 _)

theorem sum_inv_sqrt_floor_le {N : ℝ} (hN : 0 ≤ N) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, 1 / Real.sqrt n ≤ 2 * Real.sqrt N :=
  (sum_Icc_inv_sqrt_le _).trans (by gcongr; exact Nat.floor_le hN)

theorem far_sum (D : Data) {T : ℝ} (hT : 1 ≤ T) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) ≤ 16 * T ^ (1/4 : ℝ) * T := by
  have hT0 : 0 ≤ T := by linarith
  set q := T ^ (1/4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hT0 _
  have hq4 : q ^ 4 = T := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hq6 : q ^ 6 = Xtr T := by
    rw [hq, Xtr, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hSp : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ 2 * q := by
    have h1 : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ ∑ n ∈ Finset.Icc 1 ⌊ymol D.s₀ T⌋₊, 1 / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    refine h1.trans ((sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_)
    have := sqrt_rpow_le hT D.hs'.le
    unfold ymol; linarith
  have hSk : ∑ k ∈ Krange D.θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := sqrt_rpow_le hT D.hθ'.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange D.θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]

theorem near_sum (D : Data) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange D.θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊M / k⌋₊, ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := by
    intro k _
    rw [Finset.sum_comm]
    have hnn : ∀ m : ℕ, 0 ≤ ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := fun m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    calc ∑ m ∈ Mrange (Xtr T), ∑ p ∈ D.S T,
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
        = ∑ m ∈ Mrange (Xtr T), (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ = ∑ m ∈ (Mrange (Xtr T)).filter (fun m => m ∈ Finset.Ioc 0 ⌊M / k⌋₊),
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            (fun m _ _ => hnn m)
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol D.θ T⌋₊ hM hT)

theorem term_le (w : Weight) (D : Data) {T W CG M : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hCG : 0 ≤ CG)
    {k m p : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hpM : 2 * (p:ℝ) ≤ M) (hne : m * k ≠ p)
    (hcc : |cc D T k m p| ≤ W)
    (hG : ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ CG * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG / T) :
    ‖ccs D T k m p * Gam w T ((m:ℝ) * k / p)‖ ≤
      W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hdR : (0:ℝ) < (m:ℝ) * k := mul_pos hmR hkR
  have hdne : (p:ℝ) ≠ (m:ℝ) * k := by
    intro h; apply hne; exact_mod_cast h.symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : 0 < Real.sqrt ((m:ℝ) * k * p) := Real.sqrt_pos.mpr (by positivity)
  have hB : 1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) = 1 / Real.sqrt ((m:ℝ) * k * p) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmR
    have : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hkR
    have : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hpR
    field_simp
  have hccs : ‖ccs D T k m p‖ = |cc D T k m p| / Real.sqrt ((m:ℝ) * k * p) := by
    unfold ccs; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hspos]
  rw [hB, norm_mul, hccs]
  set s := Real.sqrt ((m:ℝ) * k * p) with hs
  set ℓ := Real.log ((m:ℝ) * k / p) with hℓ
  have hden : 0 < 1 + T ^ 2 * ℓ ^ 2 := by positivity
  have h1 : |cc D T k m p| / s * ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T) := by
    have hG0 : 0 ≤ ‖Gam w T ((m:ℝ) * k / p)‖ := norm_nonneg _
    have : |cc D T k m p| / s ≤ W / s := div_le_div_of_nonneg_right hcc hspos.le
    exact mul_le_mul this hG (norm_nonneg _) (div_nonneg hW hspos.le)
  refine h1.trans ?_
  have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
    split_ifs <;> positivity
  have hWC : 0 ≤ W * CG := mul_nonneg hW hCG
  have hc1 : 1 ≤ 1 / Real.log 2 ^ 2 + 1 := by have : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
                                              linarith
  by_cases hnear : (p:ℝ) ≤ 2 * ((m:ℝ) * k) ∧ (m:ℝ) * k ≤ 2 * p
  · have hgn := ReflectedPackets.gamma_near hdR hpR hT hnear.1 hnear.2 hdne
    rw [← Real.log_div hdR.ne' hpR.ne', ← hℓ, ← hs] at hgn
    have hmem : m ∈ Finset.Ioc 0 ⌊M / k⌋₊ := by
      refine Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hkR]; linarith [hnear.2]
    rw [if_pos hmem]
    have e1 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        = W * CG * (T / (s * (1 + (T * ℓ) ^ 2))) + W * CG / T * (1 / s) := by
      field_simp
    have e2 : W * CG * 8 * (((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2))
        = W * CG * (8 * ((m:ℝ) * k) / (T * ((p:ℝ) - (m:ℝ) * k) ^ 2)) := by
      push_cast; field_simp
    rw [e1, e2]
    have h3 : W * CG / T * (1 / s) ≤ W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      have : 0 ≤ W * CG / T * (1 / s) := by positivity
      calc W * CG / T * (1 / s) = 1 * (W * CG / T * (1 / s)) := by ring
        _ ≤ (1 / Real.log 2 ^ 2 + 1) * (W * CG / T * (1 / s)) := mul_le_mul_of_nonneg_right hc1 this
        _ = _ := by ring
    exact add_le_add (mul_le_mul_of_nonneg_left hgn hWC) h3
  · have hfar : Real.log 2 ≤ |ℓ| := by
      rcases not_and_or.mp hnear with h | h
      · push Not at h
        have hx : (m:ℝ) * k / p ≤ 1 / 2 := by
          rw [div_le_iff₀ hpR]; linarith
        have hl : ℓ ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) hx
        rw [one_div, Real.log_inv] at hl
        exact le_trans (by linarith) (neg_le_abs ℓ)
      · push Not at h
        have hx : 2 ≤ (m:ℝ) * k / p := by
          rw [le_div_iff₀ hpR]; linarith
        have hl : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hx
        exact le_trans hl (le_abs_self ℓ)
    have hsq : Real.log 2 ^ 2 ≤ ℓ ^ 2 := by
      rw [← sq_abs ℓ]; exact pow_le_pow_left₀ hlog2.le hfar 2
    have hT2 : T ^ 2 * Real.log 2 ^ 2 ≤ 1 + T ^ 2 * ℓ ^ 2 := by nlinarith [sq_nonneg T]
    have h4 : CG * T / (1 + T ^ 2 * ℓ ^ 2) ≤ CG * (1 / Real.log 2 ^ 2) / T := by
      rw [div_le_iff₀ hden]
      have : CG * (1 / Real.log 2 ^ 2) / T * (1 + T ^ 2 * ℓ ^ 2)
          ≥ CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have e : CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) = CG * T := by
        field_simp
      linarith
    have h5 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        ≤ W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hW hspos.le)
    have e3 : W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T)
        = W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      field_simp
    have h6 : 0 ≤ W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := mul_nonneg (by positivity) hind0
    linarith

end GammaAux

theorem norm_GoffV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖GoffV w D T‖ ≤ C * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
  obtain ⟨T₁, hT₁⟩ := GamV_diag w D
  obtain ⟨CG, TG, hG⟩ := norm_Gam_near w
  obtain ⟨MP, hMP1, hMP⟩ := D.exists_MP
  obtain ⟨Mf, hMf1, hMf⟩ := D.exists_Mf
  obtain ⟨T₂, hT₂1, hT₂⟩ := GammaAux.kappa_lt_gap D w.kappa
  set CG' := max CG 0 with hCG'
  have hCG'0 : 0 ≤ CG' := le_max_right _ _
  set c₀ : ℝ := 1 / Real.log 2 ^ 2 + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨MP * Mf * CG' * 3 * (1152 + 16 * c₀), max (max T₁ TG) (max T₂ 3), fun T hT => ?_⟩
  have hTa : max T₁ TG ≤ T := le_trans (le_max_left _ _) hT
  have hTb : max T₂ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1' : T ≥ T₁ := le_trans (le_max_left _ _) hTa
  have hTG : T ≥ TG := le_trans (le_max_right _ _) hTa
  have hT2' : T ≥ T₂ := le_trans (le_max_left _ _) hTb
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hTb
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  set q := T ^ (1/4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hT1.le (by norm_num)
  have hX0 : 0 < Xtr T := by unfold Xtr; positivity
  set W := MP * (3 * L) * Mf with hW
  have hW0 : 0 ≤ W := by positivity
  set M := 2 * T ^ D.s₀ with hM
  have hM0 : 0 ≤ M := by positivity
  rw [hT₁ T hT1']

  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ ≤
      W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
    intro p hp k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨hpp, hpT⟩ := GammaAux.mem_S hT0.le hp
    have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
      split_ifs <;> positivity
    by_cases hmk : m * k = p
    · rw [if_pos hmk, norm_zero]; positivity
    · rw [if_neg hmk]
      have hcc : |cc D T k m p| ≤ W := by
        unfold cc
        rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
        have hb := abs_b_le D (fun x hx => (hMP x hx).1) hT1 hk
        have hv := (abs_v_le D (fun x hx => (hMf x hx).1) hT1 p).2
        have hd : dco (Xtr T) m ≤ 3 * L :=
          (dco_le_log_two_mul hX0.le hm).trans (S1Aux.log_two_Xtr_le (by linarith))
        exact mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) (by linarith)) hv (abs_nonneg _)
          (by positivity)
      have hκ : w.kappa < T * |Real.log ((m:ℝ) * k / p)| := by
        have hN : 0 < m * k := by positivity
        have h1 : w.kappa * ((p:ℝ) + 1) < T := by
          have := hT₂ T hT2'
          have := w.kappa_pos
          nlinarith
        have := GammaAux.kappa_lt_mul_log hT0 hpp.pos hN (Ne.symm hmk) h1
        rwa [Nat.cast_mul] at this
      have hxpos : 0 < (m:ℝ) * k / p := by
        have : (0:ℝ) < m := by exact_mod_cast hm1
        have : (0:ℝ) < k := by exact_mod_cast hk1
        have : (0:ℝ) < p := by exact_mod_cast hpp.pos
        positivity
      have hGb := hG T hTG _ hxpos hκ
      have hGb' : ‖Gam w T ((m:ℝ) * k / p)‖
          ≤ CG' * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG' / T := by
        refine hGb.trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le)
            (by positivity)
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hT0.le
      have hpM : 2 * (p:ℝ) ≤ M := by rw [hM]; linarith
      exact GammaAux.term_le w D hT0 hW0 hCG'0 hk1 hm1 hpp.pos hpM hmk hcc hGb'

  have hnear := GammaAux.near_sum D hT0 hM0
  have hfar := GammaAux.far_sum D hT1.le
  have hM2 : M ^ 2 / T ≤ 4 := by
    have h1 : (T ^ D.s₀) ^ 2 ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      calc T ^ (D.s₀ * ((2:ℕ):ℝ)) ≤ T ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1.le (by push_cast; linarith [D.hs'])
        _ = T := Real.rpow_one T
    rw [div_le_iff₀ hT0, hM]; nlinarith
  have hlogK : 1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol D.θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol D.θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ D.θ ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.hθ'])
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol D.θ T⌋₊; linarith
  unfold tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) := by ring
            _ ≤ 18 * 4 * (2 * L) := by gcongr
        exact add_le_add_left (mul_le_mul_of_nonneg_left hfac (by positivity)) _
    _ = MP * Mf * CG' * 3 * (1152 * L ^ 2 + 16 * c₀ * (q * L)) := by
        rw [hW]; field_simp; ring
    _ ≤ MP * Mf * CG' * 3 * (1152 * (q * L ^ 3) + 16 * c₀ * (q * L ^ 3)) := by
        have hL2 : L ^ 2 ≤ q * L ^ 3 := by
          have h1 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          have h2 : L ^ 3 ≤ q * L ^ 3 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 3]
          linarith
        have hL3 : q * L ≤ q * L ^ 3 := by
          have : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          exact mul_le_mul_of_nonneg_left this (by linarith)
        gcongr
    _ = MP * Mf * CG' * 3 * (1152 + 16 * c₀) * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
        rw [← hq, ← hL]; ring

end LowBand
end
end Src_LowBand_Gamma

section Src_LowBand_PoissonAux1

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand.PoissonAux

theorem mem_S {D : Data} {T : ℝ} (hT : 0 ≤ T) {p : ℕ} (hp : p ∈ D.S T) :
    1 ≤ p ∧ (p : ℝ) ≤ T ^ D.s₀ := by
  have h : p ∈ Krange D.s₀ T := (Finset.mem_filter.mp hp).1
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange hT h⟩

theorem rpow_le_self' {T a : ℝ} (hT : 1 ≤ T) (ha : a ≤ 1) : T ^ a ≤ T :=
  (Real.rpow_le_rpow_of_exponent_le hT ha).trans_eq (Real.rpow_one T)

theorem tsum_sub_le_of_finite {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {I L : ℕ → ℤ → ℂ}
    (hI : ∀ n, lam n ≠ 0 → Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else I n j))
    (hL : ∀ n, lam n ≠ 0 → Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else L n j))
    (hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, I n j = 0)
    {B : ℝ} (hB : ∀ (N : Finset ℕ) (J : Finset ℤ), (∀ j ∈ J, j ≠ 0) →
      ∑ n ∈ N, lam n * ∑ j ∈ J, ‖I n j - L n j‖ ≤ B) :
    ‖(∑' n : ℕ, (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else I n j)
      - ∑' n : ℕ, (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else L n j‖ ≤ B := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ → ℝ, f = fun n j =>
      ‖(if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j)‖ := ⟨_, rfl⟩
  have hf0 : ∀ n j, 0 ≤ f n j := fun n j => by rw [hf]; exact norm_nonneg _

  have hpart : ∀ (N : Finset ℕ) (J : Finset ℤ), ∑ n ∈ N, lam n * ∑ j ∈ J, f n j ≤ B := by
    intro N J
    have hJ : ∀ n, ∑ j ∈ J, f n j = ∑ j ∈ J.filter (fun j => j ≠ 0), ‖I n j - L n j‖ := by
      intro n
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = 0
      · simp [hf, hj]
      · simp [hf, hj]
    simp only [hJ]
    exact hB N _ (fun j hj => (Finset.mem_filter.mp hj).2)
  have hB0 : 0 ≤ B := by simpa using hpart ∅ ∅

  have hsj : ∀ n, Summable (fun j => lam n * f n j) := by
    intro n
    refine summable_of_sum_le (c := B) (fun j => mul_nonneg (hlam n) (hf0 n j)) (fun J => ?_)
    have h := hpart {n} J
    rw [Finset.sum_singleton, Finset.mul_sum] at h
    exact h
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => ∑' j, lam n * f n j := ⟨_, rfl⟩
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    rw [hg]; exact tsum_nonneg (fun j => mul_nonneg (hlam n) (hf0 n j))
  have hgN : ∀ N : Finset ℕ, ∑ n ∈ N, g n ≤ B := by
    intro N
    rw [hg]
    simp only
    rw [← Summable.tsum_finsetSum (fun n _ => hsj n)]
    refine tsum_le_of_sum_le' hB0 (fun J => ?_)
    rw [Finset.sum_comm]
    have h := hpart N J
    simp only [Finset.mul_sum] at h
    exact h
  have hgs : Summable g := summable_of_sum_le hg0 hgN
  have hgB : ∑' n, g n ≤ B := tsum_le_of_sum_le' hB0 hgN

  have hdiff : ∀ n, ‖(lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else I n j)
      - (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else L n j)‖ ≤ g n := by
    intro n
    by_cases hl : lam n = 0
    · rw [hl]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      exact hg0 n
    · have hsf : Summable (f n) := by
        have h := (hsj n).mul_left (lam n)⁻¹
        refine h.congr (fun j => ?_)
        field_simp
      rw [← mul_sub, ← (hI n hl).tsum_sub (hL n hl), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hlam n)]
      have h1 : ‖∑' j : ℤ, ((if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j))‖
          ≤ ∑' j, f n j := by
        refine norm_tsum_le_tsum_norm ?_ |>.trans_eq ?_
        · rw [hf] at hsf; exact hsf
        · rw [hf]
      calc lam n * ‖∑' j : ℤ, ((if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j))‖
          ≤ lam n * ∑' j, f n j := mul_le_mul_of_nonneg_left h1 (hlam n)
        _ = g n := by rw [hg]; exact tsum_mul_left.symm

  obtain ⟨N0, hN0⟩ := hfin
  have ha : Summable (fun n : ℕ => (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else I n j) := by
    apply summable_of_ne_finset_zero (s := Finset.range (N0 + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h0 : ∀ j : ℤ, (if j = 0 then (0 : ℂ) else I n j) = 0 := fun j => by
      rw [hN0 n (by omega) j, ite_self]
    simp only [h0, tsum_zero, mul_zero]
  have hab : Summable (fun n : ℕ => (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else I n j)
      - (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else L n j)) := Summable.of_norm_bounded hgs hdiff
  have hb : Summable (fun n : ℕ => (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else L n j) :=
    (ha.sub hab).congr (fun n => by ring)
  rw [← ha.tsum_sub hb]
  exact tsum_of_norm_bounded hgs.hasSum hdiff |>.trans hgB

theorem summable_double (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Summable (fun q : ℕ × ℕ => ‖((Λ q.1 * Real.log ((q.1 : ℝ) * p / k) : ℝ) : ℂ)‖
      * ‖wtwo w.h T ((((q.2 + 1) * q.1 : ℕ) : ℝ) * p / k)‖) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  set a : ℝ := 2 * π * p / (k * T) with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := 2 * C * (1 + Real.log p + Real.log k) / a ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hG : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hF
  have hFG := (hF.mul_of_nonneg hG (fun n => by positivity) (fun i => by positivity)).mul_left K
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_) hFG
  obtain ⟨n, i⟩ := q
  simp only
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero, norm_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      have : 1 ≤ i + 1 := by omega
      exact_mod_cast this

    have h1 : ‖((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)‖
        ≤ (n : ℝ) ^ 2 * (1 + Real.log p + Real.log k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have e1 : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have e2 : |Real.log ((n : ℝ) * p / k)| ≤ n * (1 + Real.log p + Real.log k) := by
        rw [Real.log_div (by positivity) hk0.ne', Real.log_mul hn0.ne' hp0.ne']
        have hln := Real.log_natCast_nonneg n
        have hln' := Real.log_le_self hn0.le
        have m1 := mul_le_mul_of_nonneg_right hn1 hlp
        have m2 := mul_le_mul_of_nonneg_right hn1 hlk
        rw [abs_le]
        constructor <;> nlinarith
      calc Λ n * |Real.log ((n : ℝ) * p / k)| ≤ n * (n * (1 + Real.log p + Real.log k)) :=
            mul_le_mul e1 e2 (abs_nonneg _) hn0.le
        _ = (n : ℝ) ^ 2 * (1 + Real.log p + Real.log k) := by ring

    have hx : 2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T = a * (((i + 1 : ℕ) : ℝ) * n) := by
      rw [ha]
      push_cast
      field_simp
    have hpos : 0 < a * (((i + 1 : ℕ) : ℝ) * n) := by positivity
    have hdec : ∀ s : ℝ, |s| = a * (((i + 1 : ℕ) : ℝ) * n) →
        |w.h s| ≤ C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) := by
      intro s hs
      refine (hC s).trans ?_
      rw [hs]
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      calc a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
          ≤ a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4 := by
            have e : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((i + 1 : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_right₀ hi1 (by norm_num)
            gcongr
        _ = (a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by ring
        _ ≤ (1 + a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by
            gcongr
            linarith
    have h2 : ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)‖
        ≤ 2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4)) := by
      refine (Lin1Aux.norm_wtwo_le _ _ _).trans ?_
      have e1 := hdec (-(2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T))
        (by rw [abs_neg, hx, abs_of_pos hpos])
      have e2 := hdec (2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T)
        (by rw [hx, abs_of_pos hpos])
      linarith
    calc ‖((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)‖
          * ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)‖
        ≤ ((n : ℝ) ^ 2 * (1 + Real.log p + Real.log k))
          * (2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K * (((n : ℝ) ^ 2)⁻¹ * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [hK]
          field_simp

theorem zero_mode_pos (w : Weight) : ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → (k:ℝ) ≤ T →
    1 ≤ p → (p:ℝ) ≤ T → ∀ N : Finset ℕ,
      ∑ n ∈ N, Λ n * ‖Iterm1 w T k (n * p) 0‖ ≤ C * Xtr T / (p * T) * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h₁⟩ := norm_Iterm1_zero_le w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |C| + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  have hC : C ≤ K := by rw [hKdef]; linarith [le_abs_self C]
  refine ⟨64 * K, max 4 (max T₁ T₂), by positivity, ?_⟩
  intro T hT k p hk hkT hp hpT N
  have hT4 : 4 ≤ T := (le_max_left ..).trans hT
  have hTpos : 0 < T := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have hX : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hX0 : 0 < Xtr T := by linarith
  have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hlog4X : Real.log (4 * Xtr T) ≤ 5 / 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hX0.ne', log_Xtr hTpos]
    linarith
  have hlk : Real.log k ≤ Real.log T := Real.log_le_log hkpos hkT
  have hlk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * k * Xtr T / p := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = N.filter (fun n : ℕ => n ∈ Finset.Ioc 0 ⌊R⌋₊) := ⟨_, rfl⟩
  have hz : ∀ n ∈ N, n ∉ S → Λ n * ‖Iterm1 w T k (n * p) 0‖ = 0 := by
    intro n hn hns
    by_cases hn₀ : n = 0
    · simp [hn₀]
    have hnR : R < (n:ℝ) := by
      by_contra! hh
      exact hns (by
        rw [hSdef]
        exact Finset.mem_filter.mpr ⟨hn, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, Nat.le_floor hh⟩⟩)
    have hnp : 4 * (k:ℝ) * Xtr T < ((n * p : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      rw [hRdef] at hnR
      exact (div_lt_iff₀ hppos).mp hnR
    have he := h₂ T ((le_max_right ..).trans ((le_max_right ..).trans hT)) k (n * p) hk hnp 0
    simp [he]
  have hterm (n : ℕ) (hn : n ∈ S) :
      Λ n * ‖Iterm1 w T k (n * p) 0‖ ≤ (4 * Real.log T) * (K / (k * T) * (4 * Real.log T)) := by
    rw [hSdef] at hn
    have hnr := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).2
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnr.1
    have hnR : (n:ℝ) ≤ R := (Nat.le_floor_iff hR0).mp hnr.2
    have hnp1 : 1 ≤ n * p := Nat.mul_pos hnr.1 hp
    have hnp0 : (0:ℝ) < ((n * p : ℕ) : ℝ) := by exact_mod_cast hnp1
    have hu : ((n * p : ℕ) : ℝ) / k ≤ 4 * Xtr T := by
      rw [div_le_iff₀ hkpos, Nat.cast_mul]
      rw [hRdef] at hnR
      linarith only [(le_div_iff₀ hppos).mp hnR]
    have hlogu : Real.log (((n * p : ℕ) : ℝ) / k) ≤ 5 / 2 * Real.log T :=
      (Real.log_le_log (div_pos hnp0 hkpos) hu).trans hlog4X
    have hlognp : 0 ≤ Real.log ((n * p : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hdiv : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n * p : ℕ) : ℝ) - Real.log k :=
      Real.log_div hnp0.ne' hkpos.ne'
    have habs : |Real.log (((n * p : ℕ) : ℝ) / k)| ≤ 5 / 2 * Real.log T := by
      rw [abs_le]; constructor <;> linarith
    have hnnp : (n:ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp
    have hwgt : Λ n ≤ 4 * Real.log T := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have := Real.log_le_log hn₀ hnnp
      linarith
    have he := h₁ T ((le_max_left ..).trans ((le_max_right ..).trans hT)) k (n * p) hk hnp1
    apply mul_le_mul hwgt (he.trans _) (norm_nonneg _) (by linarith)
    exact mul_le_mul (div_le_div_of_nonneg_right hC (by positivity)) (by linarith)
      (by positivity) (by positivity)
  have hsub : S ⊆ Finset.Ioc 0 ⌊R⌋₊ := fun n hn => by
    rw [hSdef] at hn; exact (Finset.mem_filter.mp hn).2
  have hcard : (S.card:ℝ) ≤ R := by
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hh
    exact (show (S.card:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hh).trans (Nat.floor_le hR0)
  have hSN : S ⊆ N := fun n hn => by rw [hSdef] at hn; exact (Finset.mem_filter.mp hn).1
  rw [← Finset.sum_subset hSN hz]
  have hL0 : 0 ≤ Real.log T := by linarith
  calc
    _ ≤ ∑ _n ∈ S, (4 * Real.log T) * (K / (k * T) * (4 * Real.log T)) := Finset.sum_le_sum hterm
    _ = (S.card:ℝ) * ((4 * Real.log T) * (K / (k * T) * (4 * Real.log T))) := by simp
    _ ≤ R * ((4 * Real.log T) * (K / (k * T) * (4 * Real.log T))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [hRdef]; field_simp; ring

theorem linearization_pos (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → (k:ℝ) ≤ T → 1 ≤ p → (p:ℝ) ≤ T →
      2 ≤ (k:ℝ) * T / p → ∀ (N : Finset ℕ) (J : Finset ℤ), (∀ j ∈ J, j ≠ 0) →
      ∑ n ∈ N, Λ n * ∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖ ≤
        C / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε) *
          Real.log ((k:ℝ) * T / p) := by
  obtain ⟨C₀, T₀, h₀⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨C₁, h₁⟩ := major1_le hε hε'
  let K := |C₀| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hC₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀]
  refine ⟨K * (|C₁| + 1), max 2 T₀, by positivity, ?_⟩
  intro T hT k p hk hkT hp hpT hS N J hJ
  have hT₂ : 2 ≤ T := (le_max_left ..).trans hT
  have hTpos : 0 < T := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have hlog := Real.log_nonneg (by linarith : 1 ≤ T)
  let S := (k:ℝ) * T / p
  have hSpos : 0 < S := by dsimp [S]; positivity
  let v := fun (n : ℕ) (j : ℤ) =>
    if j = 0 then (0:ℝ) else (1 + |(j:ℝ)| * n / S) ^ (-(3/2):ℝ)
  have hv (n : ℕ) (j : ℤ) : 0 ≤ v n j := by dsimp [v]; split <;> positivity
  let M := fun n : ℕ => Λ n * (|Real.log n| + 1) * ∑' j : ℤ, v n j
  have hM₀ (n : ℕ) : 0 ≤ M n := by
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (tsum_nonneg (hv n))
  obtain ⟨hM, hMb⟩ := h₁ S hS 1 le_rfl (by rw [Nat.cast_one]; linarith : ((1:ℕ):ℝ) ≤ S)
  simp only [Nat.cast_one, one_mul, div_one] at hM hMb
  change Summable M at hM
  change ∑' n, M n ≤ C₁ * S ^ (1 + ε) * Real.log S at hMb
  let B := K / k * T ^ (-(1/2):ℝ) * (1 + Real.log T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn (n : ℕ) : Λ n * (∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖) ≤ B * M n := by
    by_cases hz : n = 0
    · simp [hz, M]
    have hnpos := Nat.pos_of_ne_zero hz
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have hnlog := Real.log_natCast_nonneg n
    have hl : |Real.log (((n * p : ℕ) : ℝ) / k)| + 1 ≤ (1 + Real.log T) * (|Real.log n| + 1) := by
      rw [Real.log_div (by exact_mod_cast (Nat.mul_pos hnpos hp).ne') hkpos.ne', Nat.cast_mul,
        Real.log_mul hn₀.ne' hppos.ne', abs_of_nonneg hnlog]
      have hlp := Real.log_le_log hppos hpT
      have hlk := Real.log_le_log hkpos hkT
      have hlp0 := Real.log_natCast_nonneg p
      have hlk0 := Real.log_natCast_nonneg k
      have habs : |Real.log n + Real.log p - Real.log k| ≤ Real.log n + Real.log T := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [mul_nonneg hlog hnlog]
    obtain ⟨Cj, hj⟩ := tsum_major_j hε hε'
    have hsj := (hj ((n:ℝ) / S) (div_pos hn₀ hSpos)).1
    have has : Summable (v n) := hsj.congr (fun j => by simp [v, mul_div_assoc])
    have hjbound (j : ℤ) (hjJ : j ∈ J) :
        ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖ ≤ B * (|Real.log n| + 1) * v n j := by
      have he := h₀ T ((le_max_right ..).trans hT) k (n * p) hk
        (Nat.mul_pos hnpos hp) j (hJ j hjJ)
      have hv' : 1 + |(j:ℝ)| * ((n * p : ℕ) : ℝ) / (k * T) = 1 + |(j:ℝ)| * n / S := by
        dsimp [S]; push_cast; field_simp
      rw [hv'] at he
      have h := mul_le_mul (div_le_div_of_nonneg_right hC₀ hkpos.le) hl (by positivity) (by positivity)
      dsimp [v]
      rw [if_neg (hJ j hjJ)]
      exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)).trans_eq (by dsimp [B]; ring))
    have hsum : (∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖) ≤
        B * (|Real.log n| + 1) * ∑' j, v n j := (Finset.sum_le_sum hjbound).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (has.sum_le_tsum J (fun j _ => hv n j)) (by positivity))
    exact (mul_le_mul_of_nonneg_left hsum ArithmeticFunction.vonMangoldt_nonneg).trans_eq
      (by dsimp [M]; ring)
  calc
    _ ≤ ∑ n ∈ N, B * M n := Finset.sum_le_sum (fun n _ => hn n)
    _ ≤ B * (C₁ * S ^ (1 + ε) * Real.log S) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hM.sum_le_tsum N (fun n _ => hM₀ n)).trans hMb) hB
    _ ≤ B * ((|C₁| + 1) * S ^ (1 + ε) * Real.log S) := by
      have hslog := Real.log_nonneg (show 1 ≤ S by linarith)
      gcongr
      linarith [le_abs_self C₁]
    _ = _ := by dsimp [B, S]; ring

end LowBand.PoissonAux
end
end Src_LowBand_PoissonAux1

section Src_LowBand_Poisson

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem ReflV_eq (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV w D T = J0V w D T + JneV w D T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 1 T₂, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (PoissonAux.mem_S hT0.le hp).1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))))
      (fun n j => Iterm1 w T k (n * p) j) ?_ ?_ ?_
  · beta_reduce
    rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have hlog : (m : ℝ) * k / ((p : ℝ) * n) = (m : ℝ) * k / ((n * p : ℕ) : ℝ) := by
      push_cast; ring
    have hsq : Real.sqrt ((m : ℝ) * k * p) * Real.sqrt n
        = Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hreal : D.b T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (D.b T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((D.b T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
            * (Λ n / Real.sqrt n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))) := by
          push_cast; ring
      _ = _ := by rw [hreal]; push_cast; ring
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hnp : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    have hnp' : (m : ℝ) * k * Real.exp (w.kappa / T) < ((n * p : ℕ) : ℝ) := hn'.trans_le hnp
    have hn0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := lt_trans (by positivity) hnp'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnp'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT1 hk1 (n := n * p) (Nat.mul_pos hn1 hp1)
  · refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
    have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
    have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    exact hT₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j

theorem norm_J0V_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V w D T‖ ≤ C * T ^ (1/2 + D.θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k D
  obtain ⟨Cp, Tp, hCp⟩ := sums_p D 1 one_pos
  refine ⟨C₀ * max Ck 0 * max Cp 0, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : D.θ ≤ 1 := by linarith [D.hθ']
  have hs1 : D.s₀ ≤ 1 := by linarith [D.hs']
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hCp0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := PoissonAux.mem_S hT0.le hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkT : (k : ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans (PoissonAux.rpow_le_self' hT1 hθ1)
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 hs1)
    have hppos : (0:ℝ) < p := by exact_mod_cast hp1
    have hzero : ∀ n ∉ Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1),
        (Λ n : ℂ) * Iterm1 w T k (n * p) 0 = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt (by omega)
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      rw [h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) 0, mul_zero]
    rw [tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    have hb := h₀ T hTT₀ k p hk1 hkT hp1 hpT' (Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
    have heq : ∀ n : ℕ, ‖(Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ = Λ n * ‖Iterm1 w T k (n * p) 0‖ := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [heq]
    refine hb.trans (le_of_eq ?_)
    rw [hA, Lin1Aux.Xtr_eq hT0]
    field_simp

  have hks : ∑ k ∈ Krange D.θ T, |D.b T k| ≤ max Ck 0 * T ^ D.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ D.θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (PoissonAux.mem_S hT0.le hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.θ T, (D.b T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange D.θ T, |D.b T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ D.θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ D.θ)) := by rw [Finset.sum_mul]
    _ ≤ max Cp 0 * (A * (max Ck 0 * T ^ D.θ)) :=
        mul_le_mul_of_nonneg_right ((hCp T hTTp).1.trans (le_max_left _ _)) (by positivity)
    _ = C₀ * max Ck 0 * max Cp 0 * T ^ (1/2 + D.θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring

theorem norm_JneV_sub_LsumV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV w D T - LsumV w D T‖ ≤ C * T ^ (7/8 + D.θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - D.θ) / 2 := ⟨_, rfl⟩
  have hθ0 := D.hθ
  have hθ1 := D.hθ'
  have hs1 := D.hs'
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k D
  obtain ⟨Cp, Tp, hCp⟩ := sums_p D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * max Cp 0, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hCp0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hL1 : 1 ≤ Real.log T := by
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hsq2 : 2 ≤ T ^ (1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) hT4 (by norm_num : (0:ℝ) ≤ 1/2)
    have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hsqsq : T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (D.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := PoissonAux.mem_S hT0.le hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ D.θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T := hkθ.trans (PoissonAux.rpow_le_self' hT1 (by linarith))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (by linarith))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le]
    have hB := h₁ T hTT₁ k p hk1 hkT hp1 hpT' hS
    have hnpos : ∀ n : ℕ, Λ n ≠ 0 → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn
      · exact h
    have hI : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm1 w T k (n * p) j) := fun n hn =>
      Lin1Aux.summable_ite_ne_zero
        (summable_Iterm1 w hT1 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1))
    have hL : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Lterm1 w T k (n * p) j) := fun n hn =>
      (tsum_Lterm1 w hT0 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1)).1
    have hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, Iterm1 w T k (n * p) j = 0 := by
      refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      exact h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
    have hdiff := PoissonAux.tsum_sub_le_of_finite (lam := fun n => Λ n)
      (I := fun n j => Iterm1 w T k (n * p) j) (L := fun n j => Lterm1 w T k (n * p) j)
      (fun n => ArithmeticFunction.vonMangoldt_nonneg) hI hL hfin hB
    refine hdiff.trans ?_
    have hlogS : Real.log ((k:ℝ) * T / p) ≤ 2 * Real.log T := by
      have h1 : (k:ℝ) * T / p ≤ T * T := by
        rw [div_le_iff₀ hppos]
        nlinarith [mul_le_mul_of_nonneg_right hkT hT0.le,
          mul_le_mul_of_nonneg_left hp1' (by positivity : (0:ℝ) ≤ T * T)]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hT0.ne' hT0.ne'] at this
      linarith
    have hlogS0 : 0 ≤ Real.log ((k:ℝ) * T / p) := Real.log_nonneg (by linarith)
    have hpow : ((k:ℝ) * T / p) ^ (1 + ε) = k * (k:ℝ) ^ ε * T ^ (1 + ε) * (p:ℝ) ^ (-(1 + ε)) := by
      rw [Real.div_rpow (by positivity) hppos.le, Real.mul_rpow hkpos.le hT0.le,
        Real.rpow_neg hppos.le, Real.rpow_add hkpos, Real.rpow_one]
      ring
    have hkε : (k:ℝ) ^ ε ≤ T ^ (D.θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hkpos.le hkθ hε0.le
    have hTT : T ^ (-(1/2):ℝ) * T ^ (1 + ε) = T ^ (1/2 + ε) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have hkk : (k:ℝ) * (k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    calc C₁ / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε)
          * Real.log ((k:ℝ) * T / p)
        = C₁ * (k:ℝ) ^ ε * (T ^ (-(1/2):ℝ) * T ^ (1 + ε)) * (1 + Real.log T)
          * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hpow]
          linear_combination (C₁ * (k:ℝ) ^ ε * T ^ (-(1/2):ℝ) * T ^ (1 + ε) * (1 + Real.log T)
            * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε))) * hkk
      _ ≤ C₁ * T ^ (D.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]

  have hks : ∑ k ∈ Krange D.θ T, |D.b T k| ≤ max Ck 0 * T ^ D.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.θ T, ((D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange D.θ T, |D.b T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : D.θ * ε + (1/2 + ε) + D.θ ≤ 7/8 + D.θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (D.θ - 1/2)]
  have hTe : T ^ (D.θ * ε) * T ^ (1/2 + ε) * T ^ D.θ ≤ T ^ (7/8 + D.θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ D.θ)) := by
        rw [Finset.sum_mul]
    _ ≤ max Cp 0 * (Q * (max Ck 0 * T ^ D.θ)) :=
        mul_le_mul_of_nonneg_right ((hCp T hTTp).2.1.trans (le_max_left _ _)) (by positivity)
    _ = (C₁ * max Ck 0 * max Cp 0) * (T ^ (D.θ * ε) * T ^ (1/2 + ε) * T ^ D.θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * max Cp 0) * T ^ (7/8 + D.θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * max Cp 0 * T ^ (7/8 + D.θ/4) * Real.log T ^ 2 := by ring

theorem LsumV_eq_LinVp (w : Weight) (D : Data) {T : ℝ} (hT : 0 < T) : LsumV w D T = LinVp w D T := by
  unfold LsumV LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (PoissonAux.mem_S hT.le hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT hk1 hp1)]
    refine tsum_congr fun m => ?_
    unfold acoefV
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hnp1 : 1 ≤ n * p := Nat.mul_pos hn hp1
      rw [(tsum_Lterm1 w hT hk1 hnp1).2]
      have e1 : ∀ i : ℕ, (((i + 1) * (n * p) : ℕ) : ℝ) / k = (((i + 1) * n : ℕ) : ℝ) * p / k := by
        intro i; push_cast; ring
      have e2 : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n : ℝ) * p / k) := by
        rw [Nat.cast_mul]
      simp only [e1, e2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring

end LowBand
end
end Src_LowBand_Poisson

section Src_LowBand_Reduction

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem eventually_rpow_log_le {a c : ℝ} (hac : a < c) (b : ℕ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, T ^ a * Real.log T ^ b ≤ T ^ c := by
  obtain ⟨T₀, h⟩ := BHB.Red.eventually_power_le (a := 1 + a - c) (by linarith) b 1 (δ := 1) one_pos
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have h1 := h T (le_trans (le_max_left _ _) hT)
  have hTc : 0 < T ^ (c - 1) := Real.rpow_pos_of_pos hT0 _
  have h2 := mul_le_mul_of_nonneg_right h1 hTc.le
  have e1 : T ^ (1 + a - c) * T ^ (c - 1) = T ^ a := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have e2 : T ^ (1:ℝ) * T ^ (c - 1) = T ^ c := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  rw [Real.rpow_one] at e2
  calc T ^ a * Real.log T ^ b = (1 * T ^ (1 + a - c) * Real.log T ^ b) * T ^ (c - 1) := by
        rw [← e1]; ring
    _ ≤ (1 * T) * T ^ (c - 1) := h2
    _ = T ^ c := by rw [one_mul, e2]

theorem norm_six_le (a b c d e f : ℂ) :
    ‖-a - b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  calc ‖-a - b + c + d + e + f‖ ≤ ‖-a - b + c + d + e‖ + ‖f‖ := norm_add_le _ _
    _ ≤ ‖-a - b + c + d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-a - b + c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-a - b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_neg])

theorem mul_le_abs_mul {C X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : C * X ≤ |C| * Y :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) hX).trans
    (mul_le_mul_of_nonneg_left hXY (abs_nonneg C))

end LowBand
end
end Src_LowBand_Reduction

section Src_LowBand_Arith

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

variable (D : Data)

namespace ArithAux

theorem v_eq_zero_of_not_mem' (D : Data) {T : ℝ} {n : ℕ} (hn : n ∉ primeSet D.s₀ T) : D.v T n = 0 := by
  unfold Data.v
  rw [if_neg hn]

theorem v_zero (D : Data) (T : ℝ) : D.v T 0 = 0 := by
  refine v_eq_zero_of_not_mem' D ?_
  intro h
  unfold primeSet at h
  exact Nat.not_prime_zero (Finset.mem_filter.mp h).2

theorem le_of_mem_S (D : Data) {T : ℝ} {n : ℕ} (hn : n ∈ primeSet D.s₀ T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.s₀ := by
  unfold primeSet at hn
  exact BHB.Arith.Asm.mem_Krange (Finset.mem_filter.mp hn).1

theorem v_eq_zero_of_gt (D : Data) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : T ^ D.θs < (n : ℝ)) :
    D.v T n = 0 := by
  refine v_eq_zero_of_not_mem' D ?_
  intro hmem
  have h1 := (le_of_mem_S D hmem).2
  have hθ : D.s₀ ≤ D.θs := le_max_right _ _
  have h2 : T ^ D.s₀ ≤ T ^ D.θs := Real.rpow_le_rpow_of_exponent_le hT.le hθ
  linarith

theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem acoefV_eq {k p : ℕ} (hk : (k : ℝ) ≠ 0) (hp : (p : ℝ) ≠ 0) (M : ℕ) :
    acoefV k p M = (∑ e ∈ M.divisors, BHB.Arith.vm 1 e)
      + (Real.log p - Real.log k) * ∑ e ∈ M.divisors, BHB.Arith.vm 0 e := by
  unfold acoefV BHB.Arith.vm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div (mul_ne_zero hn0 hp) hk, Real.log_mul hn0 hp]
  ring

theorem seqA_zero_eq (F : ℕ → ℝ) (j u : ℕ) :
    BHB.Arith.seqA F [0] j u = ∑ d ∈ u.divisors, F d * ∑ e ∈ (u / d).divisors, BHB.Arith.vm j e := by
  rw [BHB.Arith.Asm.seqA_one, BHB.Arith.Asm.dconv_eq_sum_divisors']
  simp only [BHB.Arith.Asm.dconv_lg_zero]

theorem sum_lin (s : Finset ℕ) (a b c : ℕ → ℝ) (m x y : ℝ) :
    m * (∑ d ∈ s, a d + x * ∑ d ∈ s, b d - y * ∑ d ∈ s, c d)
      = ∑ d ∈ s, m * (a d + x * b d - y * c d) := by
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem AV_eq_sum_divisors (D : Data) (T : ℝ) (k u : ℕ) :
    AV D T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [v_eq_zero_of_not_mem' D, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)

theorem DB_acoefV {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    BHB.Arith.DB (2 + 2) (1 * 1 + |Real.log p - Real.log k| * (1 * 1)) (acoefV k p) := by
  have h1 : BHB.Arith.DB (2 + 2) (1 * 1) (BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 1)) :=
    (BHB.Arith.DB_lg (by norm_num)).dconv (BHB.Arith.DB_vm le_rfl) zero_le_one zero_le_one
  have h0 : BHB.Arith.DB (2 + 2) (1 * 1) (BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 0)) :=
    (BHB.Arith.DB_lg (by norm_num)).dconv (BHB.Arith.DB_vm (by norm_num)) zero_le_one zero_le_one
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hfun : acoefV k p = fun M => BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 1) M
      + (Real.log p - Real.log k) * BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 0) M := by
    funext M
    rw [BHB.Arith.Asm.dconv_lg_zero, BHB.Arith.Asm.dconv_lg_zero, acoefV_eq hk0 hp0]
  rw [hfun]
  exact h1.add (h0.smul _)

theorem h_bound (w : Weight) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : ℝ, |w.h x| ≤ C / (1 + |x|) ^ 2)
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (u : ℕ) :
    |w.h (2 * π * ((u : ℝ) / k) / T)| ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 ∧
      |w.h (-(2 * π * ((u : ℝ) / k) / T))| ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy0 : 0 ≤ (u : ℝ) / (k * T) := by positivity
  have hX : |2 * π * ((u : ℝ) / k) / T| = 2 * π * ((u : ℝ) / (k * T)) := by
    rw [abs_of_nonneg (by positivity)]
    ring
  have hmono : C / (1 + 2 * π * ((u : ℝ) / (k * T))) ^ 2 ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 := by
    refine div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith [Real.pi_gt_three]
  have h1 := hC (-(2 * π * ((u : ℝ) / k) / T))
  have h2 := hC (2 * π * ((u : ℝ) / k) / T)
  rw [abs_neg, hX] at h1
  rw [hX] at h2
  exact ⟨h2.trans hmono, h1.trans hmono⟩

theorem wtwo_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ CW : ℝ, ∀ u : ℕ, ‖wtwo w.h T ((u : ℝ) / k)‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  refine ⟨2 * C, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := h_bound w hC0 hC hT hk u
  have h3 := BHB.Arith.Asm.norm_wtwo_le_abs w.h T ((u : ℝ) / k)
  have e : 2 * C / (1 + (u : ℝ) / (k * T)) ^ 2
      = C / (1 + (u : ℝ) / (k * T)) ^ 2 + C / (1 + (u : ℝ) / (k * T)) ^ 2 := by ring
  rw [e]
  linarith

theorem norm_wmean_le (h : ℝ → ℝ) (T x r : ℝ) :
    ‖wmean h T x r‖ ≤ |r| * (|h (2 * π * x / T)| + |h (-(2 * π * x / T))|) := by
  unfold wmean
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem wmean_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ CW : ℝ, ∀ u : ℕ, ‖wmean w.h T ((u : ℝ) / k) (rmean k u)‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  refine ⟨2 * C, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := h_bound w hC0 hC hT hk u
  have h3 := norm_wmean_le w.h T ((u : ℝ) / k) (rmean k u)
  have hr := BHB.Arith.Reduce.abs_rmean_le_one k u
  have hnn : 0 ≤ |w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))| := by
    positivity
  have h4 : |rmean k u| * (|w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))|)
      ≤ 1 * (|w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))|) :=
    mul_le_mul_of_nonneg_right hr hnn
  have e : 2 * C / (1 + (u : ℝ) / (k * T)) ^ 2
      = C / (1 + (u : ℝ) / (k * T)) ^ 2 + C / (1 + (u : ℝ) / (k * T)) ^ 2 := by ring
  rw [e]
  linarith

theorem DB_congr {s : ℕ} {B : ℝ} {a b : ℕ → ℝ} (h : BHB.Arith.DB s B a) (hab : ∀ n, a n = b n) :
    BHB.Arith.DB s B b := fun n => by rw [← hab n]; exact h n

theorem Dev_lin3 (w : Weight) {s₁ s₂ s₃ : ℕ} {B₁ B₂ B₃ : ℝ} {a b c : ℕ → ℝ} (ha : BHB.Arith.DB s₁ B₁ a)
    (hb : BHB.Arith.DB s₂ B₂ b) (hc : BHB.Arith.DB s₃ B₃ c) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (m x y : ℝ) :
    BHB.Arith.Dev w.h T (fun u => m * (a u + x * b u - y * c u)) k s
      = (m : ℂ) * (BHB.Arith.Dev w.h T a k s + (x : ℂ) * BHB.Arith.Dev w.h T b k s
          - (y : ℂ) * BHB.Arith.Dev w.h T c k s) := by
  have sa := BHB.Arith.Asm.summable_Dev_term w ha hk hT hs
  have sb := BHB.Arith.Asm.summable_Dev_term w hb hk hT hs
  have sc := BHB.Arith.Asm.summable_Dev_term w hc hk hT hs
  have h := ((sa.hasSum.add (sb.hasSum.mul_left (x : ℂ))).sub (sc.hasSum.mul_left (y : ℂ))).mul_left (m : ℂ)
  unfold BHB.Arith.Dev
  rw [← h.tsum_eq]
  exact tsum_congr fun u => by push_cast; ring

end ArithAux

theorem DB_F1 {Mf : ℝ} (hMf : 1 ≤ Mf) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (F1 D T Mf) := by
  have hT1 : (1 : ℝ) < T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold F1
    rw [ArithAux.v_zero, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := (abs_v_le D hf hT1 n).2
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith
    unfold F1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith

theorem DB_F2 {Mf : ℝ} (hMf : 1 ≤ Mf) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (F2 D T Mf) := by
  have hT1 : (1 : ℝ) < T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold F2
    rw [ArithAux.v_zero, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := (abs_v_le D hf hT1 n).2
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith
    have hL := ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold F2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith

theorem AV_eq (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => AV D T k u) = fun u => Mf * (BHB.Arith.seqA (F1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (F2 D T Mf) [0] 0 u - Real.log k * BHB.Arith.seqA (F1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [ArithAux.seqA_zero_eq]
  rw [ArithAux.sum_lin, ArithAux.AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [ArithAux.acoefV_eq hk0 hd0]
  unfold F1 F2
  field_simp
  ring

theorem reindex {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑' M : ℕ, (acoefV k p M : ℂ) * W (M * p) =
      ∑' u : ℕ, (AV D T k u : ℂ) * W u := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ p ∈ D.S T, Summable fun u : ℕ =>
      (BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u := by
    intro p hp
    have hp1 := (ArithAux.le_of_mem_S D hp).1
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity) (ArithAux.DB_acoefV hk hp1) hp1
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq p (acoefV k p) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq p (acoefV k p) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq p (acoefV k p) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
  calc ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑' M : ℕ, (acoefV k p M : ℂ) * W (M * p)
      = ∑ p ∈ D.S T, ∑' u : ℕ,
          (D.v T p : ℂ) * ((BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [BHB.Arith.Asm.tsum_shiftSeq (ArithAux.le_of_mem_S D hp).1 (acoefV k p) W, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ p ∈ D.S T,
          (D.v T p : ℂ) * ((BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun p hp => (hsum p hp).mul_left _).symm
    _ = ∑' u : ℕ, (AV D T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

theorem LinVp_eq_LinV (w : Weight) {T : ℝ} (hT : 1 < T) : LinVp w D T = LinV w D T := by
  unfold LinVp LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← reindex D hT hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem MainV_eq_perp (w : Weight) {T : ℝ} (hT : 1 < T) : MainV w D T =
    ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k p M : ℂ) * wmean w.h T ((M:ℝ) * p / k) (rmean k (M * p)) := by
  unfold MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← reindex D hT hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.cast_mul]
  ring

namespace ArithAux

def E1 (w : Weight) (D : Data) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F1 D T Mf) [0] 0) k s‖

def Esum (w : Weight) (D : Data) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))

theorem Esum_nonneg (w : Weight) (D : Data) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity

theorem sum_Esum (w : Weight) (D : Data) (θ T Mf : ℝ) :
    ∑ k ∈ Krange θ T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring

theorem norm_inner_le (w : Weight) (D : Data) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP) (hMf1 : 1 ≤ Mf)
    (hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange D.θ T) :
    ‖((D.b T k / k : ℝ) : ℂ) * (∑' u : ℕ, (AV D T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (AV D T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : D.θ ≤ 1 := by linarith [D.hθ']
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith
  have hF1 := DB_F1 D hMf1 hMf hT
  have hF2 := DB_F2 D hMf1 hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (AV D T k) := by
    refine DB_congr (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf)
      fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 → ‖BHB.Arith.Dev w.h T (AV D T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (AV D T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (F1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (F2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (F1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |D.b T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le D hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (AV D T k) k 1 + BHB.Arith.Dev w.h T (AV D T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |D.b T k / k| * ‖BHB.Arith.Dev w.h T (AV D T k) k 1 + BHB.Arith.Dev w.h T (AV D T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring

end ArithAux

end LowBand
end
end Src_LowBand_Arith

section Src_LowBand_SmoothAux1

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LowBand.SmoothAux

open BHB.MT ReflectedPrincipal

def Q0 (b c s : ℝ) : ℝ := s ^ 2 / 2 + b * s + c

def P0 (b c s : ℝ) : ℝ := s ^ 2 / 2 + (b + 1) * s + (b + c)

def Mmod (b c t : ℝ) : ℝ := t * Q0 b c (Real.log t)

def Eerr (b c t : ℝ) : ℝ := partialSum kap2 t - Mmod b c t

def mom2 (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x * Real.log x ^ 2

def Gint (F : ℝ → ℝ) (b c L u : ℝ) : ℝ :=
  (L ^ 2 / 2 + (b + 1) * L + (b + c)) * F u + (L + b + 1) * (F u * Real.log u) + F u * Real.log u ^ 2 / 2

theorem kap2_zero : kap2 0 = 0 := by simp [kap2]

theorem partialSum_kap2_mono : Monotone (partialSum kap2) := by
  intro x y hxy
  unfold partialSum below
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hxy)) (fun i _ _ => RE.kap2_nonneg i)

theorem hasDerivAt_Mmod (b c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Mmod b c) (P0 b c (Real.log t)) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun t => Q0 b c (Real.log t)) (Real.log t * t⁻¹ + b * t⁻¹) t := by
    have h := (((hl.pow 2).div_const 2).add (hl.const_mul b)).add_const c
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h2 := (hasDerivAt_id' t).mul h1
  refine h2.congr_deriv ?_
  unfold P0 Q0
  field_simp
  ring

theorem hasDerivAt_scale {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (Y t : ℝ) :
    HasDerivAt (fun t => F (t / Y)) (deriv F (t / Y) / Y) t := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have h := (hd (t / Y)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const Y)
  refine h.congr_deriv ?_
  ring

theorem continuous_scale_deriv {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (Y : ℝ) :
    Continuous (fun t => deriv F (t / Y) / Y) :=
  ((hF.contDiff.continuous_deriv (by norm_num)).comp (continuous_id.div_const Y)).div_const Y

theorem continuousOn_Mmod (b c : ℝ) {a N : ℝ} (ha : 0 < a) :
    ContinuousOn (Mmod b c) (Set.Icc a N) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0
  have : ContinuousAt (fun t => t * Q0 b c (Real.log t)) t := by
    unfold Q0
    exact continuousAt_id.mul (((hl.pow 2).div_const 2).add (continuousAt_const.mul hl) |>.add
      continuousAt_const)
  exact this.continuousWithinAt

theorem continuousOn_P0log (b c : ℝ) {a N : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => P0 b c (Real.log t)) (Set.Icc a N) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0
  have : ContinuousAt (fun t => P0 b c (Real.log t)) t := by
    unfold P0
    exact ((hl.pow 2).div_const 2).add (continuousAt_const.mul hl) |>.add continuousAt_const
  exact this.continuousWithinAt

theorem finite_identity {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c Y : ℝ) {N : ℝ} (hN : 1 ≤ N) :
    partialSum (fun n => F (n / Y) * kap2 n) N
      = F (N / Y) * Eerr b c N + c * F (1 / Y) + (∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y))
        - ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
  have hps := partial_summation kap2 kap2_zero (w := fun t => F (t / Y))
    (w' := fun t => deriv F (t / Y) / Y) hN (fun u _ => hasDerivAt_scale hF Y u)
    (continuous_scale_deriv hF Y).continuousOn
  have huIcc : Set.uIcc (1 : ℝ) N = Set.Icc 1 N := Set.uIcc_of_le hN

  have hK2 : IntervalIntegrable (partialSum kap2) volume 1 N :=
    (partialSum_kap2_mono.monotoneOn _).intervalIntegrable
  have hwK : IntervalIntegrable (fun t => deriv F (t / Y) / Y * partialSum kap2 t) volume 1 N :=
    hK2.continuousOn_mul (continuous_scale_deriv hF Y).continuousOn
  have hMc : ContinuousOn (Mmod b c) (Set.uIcc 1 N) := by
    rw [huIcc]; exact continuousOn_Mmod b c one_pos
  have hwM : IntervalIntegrable (fun t => deriv F (t / Y) / Y * Mmod b c t) volume 1 N :=
    ((continuous_scale_deriv hF Y).continuousOn.mul hMc).intervalIntegrable
  have hwE : IntervalIntegrable (fun t => deriv F (t / Y) / Y * Eerr b c t) volume 1 N := by
    refine (hwK.sub hwM).congr ?_
    intro t _
    simp only [Eerr]
    ring
  have hsplit : (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * partialSum kap2 t)
      = (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Mmod b c t)
        + ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
    rw [← intervalIntegral.integral_add hwM hwE]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Eerr]
    ring

  have hP : IntervalIntegrable (fun t => P0 b c (Real.log t)) volume 1 N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]; exact continuousOn_P0log b c one_pos
  have hw' : IntervalIntegrable (fun t => deriv F (t / Y) / Y) volume 1 N :=
    (continuous_scale_deriv hF Y).intervalIntegrable 1 N
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := N)
    (u := Mmod b c) (v := fun t => F (t / Y)) (u' := fun t => P0 b c (Real.log t))
    (v' := fun t => deriv F (t / Y) / Y)
    (fun x hx => by
      rw [huIcc] at hx
      exact hasDerivAt_Mmod b c (by linarith [hx.1]))
    (fun x _ => hasDerivAt_scale hF Y x) hP hw'
  have hcomm : (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Mmod b c t)
      = ∫ t in (1 : ℝ)..N, Mmod b c t * (deriv F (t / Y) / Y) :=
    intervalIntegral.integral_congr fun t _ => by ring
  have hM1 : Mmod b c 1 = c := by simp [Mmod, Q0]
  rw [hps, hsplit, hcomm, hibp, hM1]
  simp only [Eerr]
  ring

theorem mul_log_sq_le {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : v * Real.log v ^ 2 ≤ 4 := by
  set r := Real.sqrt v with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr h1
  have hrv : r ^ 2 = v := Real.sq_sqrt h0.le
  have hlog : Real.log v = 2 * Real.log r := by rw [← hrv, Real.log_pow]; norm_num
  have h := Real.abs_log_mul_self_lt r hr0 hr1
  have h2 : (Real.log r * r) ^ 2 < 1 := by
    have := sq_abs (Real.log r * r)
    nlinarith [abs_nonneg (Real.log r * r)]
  rw [hlog, ← hrv]
  nlinarith

theorem mul_abs_log_le {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : v * |Real.log v| ≤ 1 := by
  have h := Real.abs_log_mul_self_lt v h0 h1
  rw [abs_mul, abs_of_pos h0] at h
  linarith

theorem integrableOn_mul_log_sq {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) :
    IntegrableOn (fun x => F x * Real.log x ^ 2) (Set.Ioi 0) := by
  have hC := hF.nonneg
  have hi := (SM1.integrableOn_inv_pow 0).const_mul (16 * C₀)
  refine Integrable.mono' hi
    ((hF.contDiff.continuous.measurable.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.log x))]
  simp only [zero_add]
  rcases le_or_gt x 1 with h1 | h1
  · have hFx : |F x| ≤ C₀ * x := hF.abs_le_mul hx0.le
    have h4 := mul_log_sq_le hx0 h1
    have h5 : (1 + x) ^ 2 ≤ 4 := by nlinarith
    have h6 : 4 * C₀ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc |F x| * Real.log x ^ 2 ≤ C₀ * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right hFx (sq_nonneg _)
      _ = C₀ * (x * Real.log x ^ 2) := by ring
      _ ≤ C₀ * 4 := mul_le_mul_of_nonneg_left h4 hC
      _ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by linarith
  · have hFx : |F x| ≤ C₀ / (1 + x) ^ 4 := hF.abs_le hx0.le
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg h1.le
    have hl1 : Real.log x ≤ 1 + x := by linarith [Real.log_le_sub_one_of_pos hx0]
    have hl2 : Real.log x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    calc |F x| * Real.log x ^ 2 ≤ C₀ / (1 + x) ^ 4 * (1 + x) ^ 2 :=
          mul_le_mul hFx hl2 (sq_nonneg _) (by positivity)
      _ = C₀ * (1 / (1 + x) ^ 2) := by field_simp
      _ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by
          have : 0 ≤ C₀ * (1 / (1 + x) ^ 2) := by positivity
          linarith

theorem Gint_eq (F : ℝ → ℝ) (b c L u : ℝ) : Gint F b c L u = P0 b c (L + Real.log u) * F u := by
  unfold Gint P0
  ring

theorem integrableOn_Gint {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c L : ℝ) :
    IntegrableOn (Gint F b c L) (Set.Ioi 0) := by
  have h1 := hF.integrableOn.const_mul (L ^ 2 / 2 + (b + 1) * L + (b + c))
  have h2 := hF.integrableOn_log.const_mul (L + b + 1)
  have h3 := (integrableOn_mul_log_sq hF).div_const 2
  exact (h1.add h2).add h3

theorem integral_Gint {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c L : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Gint F b c L u
      = (L ^ 2 / 2 + (b + 1) * L + (b + c)) * kapF F + (L + b + 1) * mom1 F + mom2 F / 2 := by
  have h1 := hF.integrableOn.const_mul (L ^ 2 / 2 + (b + 1) * L + (b + c))
  have h2 := hF.integrableOn_log.const_mul (L + b + 1)
  have h3 := (integrableOn_mul_log_sq hF).div_const 2
  have h12 : IntegrableOn (fun u => (L ^ 2 / 2 + (b + 1) * L + (b + c)) * F u
      + (L + b + 1) * (F u * Real.log u)) (Set.Ioi 0) := h1.add h2
  unfold Gint
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_div]
  rfl

theorem change_var (F : ℝ → ℝ) (b c : ℝ) {Y : ℝ} (hY : 0 < Y) {N : ℝ} (hN : 1 ≤ N) :
    ∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y)
      = Y * ∫ u in (1 / Y)..(N / Y), Gint F b c (Real.log Y) u := by
  have h : (∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y))
      = ∫ t in (1 : ℝ)..N, Gint F b c (Real.log Y) (t / Y) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Gint_eq, Real.log_div ht0.ne' hY.ne']
    ring_nf
  rw [h, intervalIntegral.integral_comp_div (fun u => Gint F b c (Real.log Y) u) hY.ne', smul_eq_mul]

theorem small_piece {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c : ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ C₀ * (2 + |b + 1| + |b + c|) / Y ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (1 / Y),
      ‖Gint F b c (Real.log Y) u‖ ≤ C₀ * (2 + |b + 1| + |b + c|) / Y := by
    intro u hu
    rw [Set.uIoc_of_le (by positivity)] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 / Y := hu.2
    set v := Y * u with hv
    have hv0 : 0 < v := by positivity
    have hv1 : v ≤ 1 := by
      rw [hv]
      calc Y * u ≤ Y * (1 / Y) := mul_le_mul_of_nonneg_left hu1 hY0.le
        _ = 1 := by field_simp
    have hs : Real.log Y + Real.log u = Real.log v := (Real.log_mul hY0.ne' hu0.ne').symm
    rw [Real.norm_eq_abs, Gint_eq, hs, abs_mul]
    have hFu : |F u| ≤ C₀ * u := hF.abs_le_mul hu0.le
    have hP : |P0 b c (Real.log v)| ≤ Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c| := by
      unfold P0
      calc |Real.log v ^ 2 / 2 + (b + 1) * Real.log v + (b + c)|
          ≤ |Real.log v ^ 2 / 2 + (b + 1) * Real.log v| + |b + c| := abs_add_le _ _
        _ ≤ |Real.log v ^ 2 / 2| + |(b + 1) * Real.log v| + |b + c| := by
            gcongr; exact abs_add_le _ _
        _ = Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log v ^ 2 / 2)]
    have h1 := mul_log_sq_le hv0 hv1
    have h2 := mul_abs_log_le hv0 hv1
    have hu' : u = v / Y := by rw [hv]; field_simp
    calc |P0 b c (Real.log v)| * |F u|
        ≤ (Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c|) * (C₀ * u) :=
          mul_le_mul hP hFu (abs_nonneg _) (by positivity)
      _ = C₀ / Y * (v * Real.log v ^ 2 / 2 + |b + 1| * (v * |Real.log v|) + |b + c| * v) := by
          rw [hu']; field_simp
      _ ≤ C₀ / Y * (4 / 2 + |b + 1| * 1 + |b + c| * 1) := by
          gcongr
      _ = C₀ * (2 + |b + 1| + |b + c|) / Y := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / Y)] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem rpow_le_mul_one_add {t Y e : ℝ} (ht : 0 ≤ t) (hY : 0 < Y) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    t ^ e ≤ Y ^ e * (1 + t / Y) := by
  have htY : 0 ≤ t / Y := div_nonneg ht hY.le
  have e1 : t = Y * (t / Y) := by field_simp
  have h : (t / Y) ^ e ≤ 1 + t / Y := by
    rcases le_total (t / Y) 1 with h1 | h1
    · linarith [Real.rpow_le_one htY h1 he0]
    · linarith [Real.rpow_le_self_of_one_le h1 he1]
  calc t ^ e = (Y * (t / Y)) ^ e := by rw [← e1]
    _ = Y ^ e * (t / Y) ^ e := Real.mul_rpow hY.le htY
    _ ≤ Y ^ e * (1 + t / Y) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hY.le e)

theorem error_integral {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 1 ≤ Y) {N : ℝ} (hN : 1 ≤ N) :
    |∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t| ≤ D * C₀ * Y ^ (1 - 1 / 65536 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  set e : ℝ := 1 - 1 / 65536 with he
  have he0 : 0 ≤ e := by norm_num [he]
  have he1 : e ≤ 1 := by norm_num [he]
  set B : ℝ := D * C₀ * Y ^ e with hB
  have hB0 : 0 ≤ B := by positivity

  have hder : ∀ t ∈ Set.uIcc (1 : ℝ) N,
      HasDerivAt (fun t => -(1 + t / Y)⁻¹) (1 / Y / (1 + t / Y) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 ≤ t / Y := div_nonneg (by linarith [ht.1]) hY0.le
    have h1 : HasDerivAt (fun t => 1 + t / Y) (1 / Y) t := by
      simpa using ((hasDerivAt_id' t).div_const Y).const_add 1
    have h2 := (h1.inv (by positivity)).neg
    refine h2.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t => 1 / Y / (1 + t / Y) ^ 2) (Set.uIcc 1 N) := by
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 ≤ t / Y := div_nonneg (by linarith [ht.1]) hY0.le
    have : (1 + t / Y) ^ 2 ≠ 0 := by positivity
    exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_id.div_const Y)).pow 2)
      this).continuousWithinAt
  have hint : IntervalIntegrable (fun t => 1 / Y / (1 + t / Y) ^ 2) volume 1 N :=
    hcont.intervalIntegrable
  have hval : ∫ t in (1 : ℝ)..N, 1 / Y / (1 + t / Y) ^ 2 ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    have h0 : 0 < 1 / Y := by positivity
    have h1 : (1 + 1 / Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : 0 ≤ (1 + N / Y)⁻¹ := by positivity
    linarith
  have hbound : ∀ t ∈ Set.Ioc (1 : ℝ) N,
      ‖deriv F (t / Y) / Y * Eerr b c t‖ ≤ B * (1 / Y / (1 + t / Y) ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    have htY : 0 ≤ t / Y := div_nonneg ht0.le hY0.le
    have hE : |Eerr b c t| ≤ D * t ^ e := by
      have := hK t ht1
      simpa [Eerr, Mmod, Q0] using this
    have hd : |deriv F (t / Y)| ≤ C₀ / (1 + t / Y) ^ 4 := hF.abs_deriv_le htY
    have hr := rpow_le_mul_one_add ht0.le hY0 he0 he1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hY0]
    have h1 : 1 ≤ 1 + t / Y := by linarith
    calc |deriv F (t / Y)| / Y * |Eerr b c t| ≤ C₀ / (1 + t / Y) ^ 4 / Y * (D * (Y ^ e * (1 + t / Y))) :=
          mul_le_mul (div_le_div_of_nonneg_right hd hY0.le)
            (hE.trans (mul_le_mul_of_nonneg_left hr hD.le)) (abs_nonneg _) (by positivity)
      _ = B * (1 / Y / (1 + t / Y) ^ 3) := by
          rw [hB]; field_simp
      _ ≤ B * (1 / Y / (1 + t / Y) ^ 2) := by
          have h3 : (1 + t / Y) ^ 2 ≤ (1 + t / Y) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
          gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le hN
    (Filter.Eventually.of_forall fun t ht => hbound t ht) (hint.const_mul B)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
  calc |∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t| ≤ B * ∫ t in (1 : ℝ)..N, 1 / Y / (1 + t / Y) ^ 2 := h
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hval hB0
    _ = D * C₀ * Y ^ (1 - 1 / 65536 : ℝ) := by rw [mul_one, hB, he]

theorem boundary_tendsto {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun N : ℕ => F ((N : ℝ) / Y) * Eerr b c N) atTop (𝓝 0) := by
  have hC := hF.nonneg
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C₀ * D * Y ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx : 0 ≤ (N : ℝ) / Y := by positivity
  have hE : |Eerr b c N| ≤ D * N := by
    have h := hK N hN1
    have h' : |Eerr b c N| ≤ D * (N : ℝ) ^ (1 - 1 / 65536 : ℝ) := by simpa [Eerr, Mmod, Q0] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hN1 (by norm_num)) hD.le)
  have hF' : |F (N / Y)| ≤ C₀ / (1 + N / Y) ^ 4 := hF.abs_le hx
  have hpow : ((N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 4 := by
    have h1 : ((N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
    have h2 : (1 + (N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  rw [Real.norm_eq_abs, abs_mul]
  calc |F (N / Y)| * |Eerr b c N| ≤ C₀ / (1 + N / Y) ^ 4 * (D * N) :=
        mul_le_mul hF' hE (abs_nonneg _) (by positivity)
    _ ≤ C₀ / ((N : ℝ) / Y) ^ 2 * (D * N) := by
        gcongr
    _ = C₀ * D * Y ^ 2 / N := by field_simp

theorem sum_tendsto {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun j : ℕ => F (j / Y) * kap2 j) ∧
    Tendsto (fun N : ℕ => partialSum (fun n => F (n / Y) * kap2 n) N) atTop
      (𝓝 (∑' j : ℕ, F (j / Y) * kap2 j)) := by
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hs0 := hF.summable_mul hu (a := kap2) (B := 1) (fun m => by rw [one_mul]; exact abs_kap2_le m)
  have hs : Summable (fun j : ℕ => F (j / Y) * kap2 j) :=
    hs0.congr (fun j => by rw [mul_one_div])
  refine ⟨hs, ?_⟩
  have h := (hs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr (fun N => ?_)
  simp only [Function.comp_apply, partialSum, below, Nat.floor_natCast]
  have e : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [e, Finset.sum_insert (by simp), kap2_zero, mul_zero, zero_add]

theorem kap2_general {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (fun j : ℕ => kap2 j * F (j / Y)) ∧
    |∑' j : ℕ, kap2 j * F (j / Y) - Y * ((Real.log Y ^ 2 / 2 + (b + 1) * Real.log Y + (b + c)) * kapF F
        + (Real.log Y + b + 1) * mom1 F + mom2 F / 2)|
      ≤ (|c| * C₀ + C₀ * (2 + |b + 1| + |b + c|) + D * C₀) * Y ^ (1 - 1 / 65536 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  have hIG : IntegrableOn (Gint F b c (Real.log Y)) (Set.Ioi 0) := integrableOn_Gint hF b c _
  have hII : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (Gint F b c (Real.log Y)) volume 0 x := fun x hx =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 (hIG.mono_set Set.Ioc_subset_Ioi_self)
  obtain ⟨hs, hT⟩ := sum_tendsto hF hY0

  have hid : ∀ N : ℕ, 1 ≤ N →
      F ((N : ℝ) / Y) * Eerr b c N + c * F (1 / Y)
        + Y * ((∫ u in (0 : ℝ)..((N : ℝ) / Y), Gint F b c (Real.log Y) u)
          - ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u)
        - partialSum (fun n => F (n / Y) * kap2 n) N
      = ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := finite_identity hF b c Y hN1
    have h2 := change_var F b c hY0 hN1
    have h3 := intervalIntegral.integral_interval_sub_left (hII ((N : ℝ) / Y) (by positivity))
      (hII (1 / Y) (by positivity))
    rw [h3]
    linarith

  have hT1 := boundary_tendsto hF hD hK hY0
  have hT2 : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..((N : ℝ) / Y), Gint F b c (Real.log Y) u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), Gint F b c (Real.log Y) u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hIG (tendsto_natCast_atTop_atTop.atTop_div_const hY0)
  have hT3 := ((hT1.add (tendsto_const_nhds (x := c * F (1 / Y)))).add
    ((hT2.sub (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u))).const_mul
      Y)).sub hT
  have hJ := hT3.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => hid N hN⟩)
  have hJb := le_of_tendsto hJ.abs (Filter.eventually_atTop.2 ⟨1, fun N hN =>
    error_integral hF hD hK hY (by exact_mod_cast hN : (1 : ℝ) ≤ N)⟩)

  have hS : ∑' j : ℕ, kap2 j * F (j / Y) = ∑' j : ℕ, F (j / Y) * kap2 j := tsum_congr fun j => mul_comm _ _
  refine ⟨hs.congr fun j => mul_comm _ _, ?_⟩
  rw [hS, ← integral_Gint hF b c (Real.log Y)]
  have hF1 : |F (1 / Y)| ≤ C₀ :=
    (hF.abs_le (by positivity)).trans (SM1.div_one_add_pow_le hC (by positivity) 4)
  have hsm := small_piece hF b c hY
  have hYe : 1 ≤ Y ^ (1 - 1 / 65536 : ℝ) := Real.one_le_rpow hY (by norm_num)
  set K : ℝ := 2 + |b + 1| + |b + c| with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hsm' : Y * |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ C₀ * K := by
    calc Y * |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ Y * (C₀ * K / Y ^ 2) :=
          mul_le_mul_of_nonneg_left hsm hY0.le
      _ = C₀ * K / Y := by field_simp
      _ ≤ C₀ * K := div_le_self (by positivity) hY
  set S := ∑' j : ℕ, F (j / Y) * kap2 j
  set I0 := ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u
  set Iinf := ∫ u in Set.Ioi (0 : ℝ), Gint F b c (Real.log Y) u
  set Ye := Y ^ (1 - 1 / 65536 : ℝ)
  have he : S - Y * Iinf = c * F (1 / Y) - Y * I0 - (0 + c * F (1 / Y) + Y * (Iinf - I0) - S) := by ring
  rw [he]
  have hcF : |c * F (1 / Y)| ≤ |c| * C₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF1 (abs_nonneg c)
  have hYI : |Y * I0| ≤ C₀ * K := by rw [abs_mul, abs_of_pos hY0]; exact hsm'
  calc |c * F (1 / Y) - Y * I0 - (0 + c * F (1 / Y) + Y * (Iinf - I0) - S)|
      ≤ |c * F (1 / Y)| + |Y * I0| + |0 + c * F (1 / Y) + Y * (Iinf - I0) - S| := by
        have := abs_sub (c * F (1 / Y) - Y * I0) (0 + c * F (1 / Y) + Y * (Iinf - I0) - S)
        have := abs_sub (c * F (1 / Y)) (Y * I0)
        linarith
    _ ≤ |c| * C₀ + C₀ * K + D * C₀ * Ye := by linarith
    _ ≤ (|c| * C₀ + C₀ * K + D * C₀) * Ye := by
        have h0 : 0 ≤ |c| * C₀ + C₀ * K := by positivity
        nlinarith

theorem le_absC {A C m : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : A * C * m ≤ |A| * C := by
  nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self A)) (mul_nonneg hC hm0),
    mul_nonneg (mul_nonneg (abs_nonneg A) hC) (sub_nonneg.2 hm1)]

theorem Hsym_nonneg (w : BHB.Weight) (x : ℝ) : 0 ≤ Hsym w.h x :=
  add_nonneg (w.h_nonneg x) (w.h_nonneg (-x))

theorem sum_min_geom {Y : ℝ} (hY : 1 ≤ Y) {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun a : ℕ => min 1 (Y / (q : ℝ) ^ (a + 1))) ∧
    ∑' a : ℕ, min 1 (Y / (q : ℝ) ^ (a + 1)) ≤ 2 * (1 + Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
  have hr1 : (1 : ℝ) / q < 1 := by rw [div_lt_one hq0]; linarith
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have hgeo : ∀ a : ℕ, Y / (q : ℝ) ^ (a + 1) = Y / q * (1 / q) ^ a := by
    intro a; rw [one_div_pow, pow_succ]; field_simp
  have hsumY : Summable (fun a : ℕ => Y / (q : ℝ) ^ (a + 1)) := by
    simpa only [hgeo] using hg.summable.mul_left (Y / q)
  have hf0 : ∀ a : ℕ, 0 ≤ min 1 (Y / (q : ℝ) ^ (a + 1)) := fun a => le_min zero_le_one (by positivity)
  have hs : Summable (fun a : ℕ => min 1 (Y / (q : ℝ) ^ (a + 1))) :=
    Summable.of_nonneg_of_le hf0 (fun a => min_le_right _ _) hsumY
  refine ⟨hs, ?_⟩
  set N : ℕ := ⌈Real.log Y / Real.log 2⌉₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hN1 : Real.log Y / Real.log 2 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < Real.log Y / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2N : Y ≤ (2 : ℝ) ^ N := by
    rw [← Real.log_le_log_iff hY0 (by positivity), Real.log_pow]
    rw [div_le_iff₀ hl2] at hN1
    linarith
  have hlogb : Real.log Y / Real.log 2 ≤ 2 * Real.log Y := by
    rw [div_le_iff₀ hl2]; nlinarith
  rw [← hs.sum_add_tsum_nat_add N]
  have hA : ∑ i ∈ Finset.range N, min 1 (Y / (q : ℝ) ^ (i + 1)) ≤ N := by
    calc ∑ i ∈ Finset.range N, min 1 (Y / (q : ℝ) ^ (i + 1)) ≤ ∑ i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = N := by simp
  have hB : ∑' i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ 1 := by
    have hle : ∀ i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ 1 / q * (1 / q) ^ i := by
      intro i
      refine (min_le_right _ _).trans ?_
      have hqN : (2 : ℝ) ^ N ≤ (q : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hq2 N
      have e : (q : ℝ) ^ (i + N + 1) = (q : ℝ) ^ N * (q : ℝ) ^ (i + 1) := by ring
      rw [e, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) / q * (1 / q) ^ i * ((q : ℝ) ^ N * (q : ℝ) ^ (i + 1)) = (q : ℝ) ^ N := by
        rw [one_div_pow, pow_succ]; field_simp
      rw [this]; linarith
    have hs2 : Summable (fun i : ℕ => 1 / (q : ℝ) * (1 / q) ^ i) := hg.summable.mul_left _
    calc ∑' i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ ∑' i : ℕ, 1 / (q : ℝ) * (1 / q) ^ i :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff N).mpr hs) hs2
      _ = 1 / (q : ℝ) * (1 - 1 / (q : ℝ))⁻¹ := by rw [tsum_mul_left, hg.tsum_eq]
      _ ≤ 1 := by
          rw [show (1 : ℝ) / q * (1 - 1 / (q : ℝ))⁻¹ = 1 / ((q : ℝ) - 1) by field_simp]
          rw [div_le_one (by linarith)]; linarith
  linarith

end LowBand.SmoothAux
end
end Src_LowBand_SmoothAux1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
