/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51f
section Src_Distinct67_WPD_LongDev_SCUWindow
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall
namespace SCU
theorem wvar_le (w : ℝ → ℝ) {Mw : ℝ} (hMw : 0 ≤ Mw) (hvar : eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw)
    {D : ℝ} (hD : 0 < D) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| ≤ Mw := by
  set u : ℕ → ℝ := fun k => Real.log ((a : ℝ) + 1 + k) / D with hu
  have hmono : Monotone u := by
    intro k₁ k₂ hk
    have h1 : (0 : ℝ) < (a : ℝ) + 1 + k₁ := by positivity
    have h2 : ((a : ℝ) + 1 + k₁) ≤ (a : ℝ) + 1 + k₂ := by
      have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
      linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hD.le
  have hmem : ∀ k, u k ∈ Set.Ici (0 : ℝ) := fun k =>
    div_nonneg (Real.log_nonneg (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)) hD.le
  have hs := eVariationOn.sum_le (f := w) (n := b - 1 - a) hmono hmem
  have hconv : ∑ i ∈ Finset.range (b - 1 - a), edist (w (u (i + 1))) (w (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, Real.dist_eq]
  rw [hconv] at hs
  have hs' := (ENNReal.ofReal_le_ofReal_iff hMw).mp (hs.trans hvar)
  have hre : ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| =
      ∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)| := by
    rcases Nat.lt_or_ge a (b - 1) with hlt | hge
    · have hI : Finset.Ioc a (b - 1) = Finset.Ico (a + 1) (b - 1 + 1) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hI, Finset.sum_Ico_eq_sum_range]
      have hn : b - 1 + 1 - (a + 1) = b - 1 - a := by omega
      rw [hn]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [u]
      push_cast
      ring_nf
    · rw [Finset.Ioc_eq_empty (by omega), show b - 1 - a = 0 by omega]
      simp
  rw [hre]
  exact hs'
theorem taper_dyad_gen (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
              (w (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
            C*Mw*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := D9.prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(6*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv w Mw hMw hwb hvar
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
  let hf := fun y : ℝ => H (v*y)
  let hf' := fun y : ℝ => H' (v*y)*v
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |hf y| ≤ U ∧ HasDerivAt hf (hf' y) y ∧ |hf' y| ≤ U/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨hH₀, ?_, ?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      exact (hd (v*y)).comp y inner
    · dsimp [hf']
      rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_right hdH hv).trans hd₁
  have hvsum := D9.L3.variation_on_dyad hXpos ha hab hb hf hf' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) hU (fun y hy => (hpair y hy).2.2)
  have ha1 : 1 ≤ a := by
    have : (1:ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hwv := wvar_le w hMw hvar hDpos a b ha1
  let f := fun y : ℝ => w (Real.log y/D)*H (v*y)
  have hwy : ∀ y : ℝ, 1 ≤ y → |w (Real.log y/D)| ≤ Mw := fun y hy =>
    hwb _ (div_nonneg (Real.log_nonneg hy) hDpos.le)
  have hfb : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ Mw*U := by
    intro y hy
    have hy1 : 1 ≤ y := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                           linarith [hy.1]
    show |w (Real.log y/D)*H (v*y)| ≤ Mw*U
    rw [abs_mul]
    exact mul_le_mul (hwy y hy1) (hpair y hy).1 (abs_nonneg _) hMw
  have hfvar : |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 6*Mw*U := by
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have e1 := hfb b ⟨by exact_mod_cast hab.le, le_rfl⟩
    have e2 := hfb ((a:ℝ)+1) ⟨by linarith, hab'⟩
    have hstep : ∀ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i| ≤
        Mw*|hf ((i:ℝ)+1)-hf i| + U*|w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D)| := by
      intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hi1 : (1:ℝ) ≤ i := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                                 linarith
      have e : f ((i:ℝ)+1)-f i = w (Real.log ((i:ℝ)+1)/D)*(hf ((i:ℝ)+1)-hf i)
          + (w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D))*hf i := by
        simp only [f, hf]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hwy _ (by linarith)) (abs_nonneg _)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpair i ⟨hlo, by linarith⟩).1 (abs_nonneg _)
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hhv : ∑ i ∈ Finset.Ioc a (b-1), |hf ((i:ℝ)+1)-hf i| ≤ 3*U := by
      have := hvsum
      linarith [abs_nonneg (hf b), abs_nonneg (hf ((a:ℝ)+1))]
    have t1 := mul_le_mul_of_nonneg_left hhv hMw
    have t2 := mul_le_mul_of_nonneg_left hwv hU
    nlinarith
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ Mw*U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact hfb n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) (Mw*U) ha hab hb hMf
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
  have hmask : (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) ≤ Mw*U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) = (Mw*U)*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ (Mw*U)*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  apply hm.trans
  calc
    _ ≤ (6*Mw*U)*(C*X/Real.log X^P)+Mw*U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hfvar (by positivity)) hmask
    _ = _ := by dsimp [U]; ring
theorem taper_series_gen (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*Mw*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad_gen P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY w Mw hMw hwb hvar
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*Mw*(X/Real.log X^P)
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
        (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity) w Mw hMw
      hwb hvar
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
def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (w (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n
theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm w D S a c j = blk H χ g r Dm w D S a b j + blk H χ g r Dm w D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]
theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm w D S a u) ∧ ‖∑' j, blk H χ g r Dm w D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm w D S b U) ∧
      ‖∑' j, blk H χ g r Dm w D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm w D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm w D S b x) ∧ ‖∑' j, blk H χ g r Dm w D S b x j‖ ≤ (n:ℝ)*E := by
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
        (fun j => add_blk H χ g r Dm w D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))
theorem window_gen (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, blk H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series_gen P hP H hH
  let κ : ℝ := max 1 (1 / c)
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκc : 1 ≤ κ * c := by
    have : 1 / c ≤ κ := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (6*κ^2)),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro w Mw hMw hwb hvar g r Dm q χ S b₀ U hg hgT hDm hDmT hq hqL hχ hb₀ hUS hUT hS0 hST
  let L := Real.log T
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 6*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^c := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^c := (le_max_right _ _).trans hx
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)
  by_cases hUb : U ≤ b₀
  · have hz : blk H χ g r Dm w L S b₀ U = 0 := by
      funext j; simp [blk, Finset.Ioc_eq_empty_of_le hUb]
    rw [hz]
    refine ⟨summable_zero, ?_⟩
    simp only [Pi.zero_apply, tsum_zero, norm_zero]
    positivity
  have hUb' : b₀ < U := lt_of_not_ge hUb
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by exact_mod_cast (hb.trans hUb')
    linarith
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := D9.L3.natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 6*L := by
    have hT3 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ hT₁.le
    have h := D9.L3.natLog_le hT3 hDmT
    rw [Real.log_pow] at h
    push_cast at h; dsimp [L]; linarith
  let E := K₀*Mw*S/L^(B+2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm w L S a u) ∧ ‖∑' j, blk H χ g r Dm w L S a u j‖ ≤ E := by
    have hax : T^c ≤ (a:ℝ) := hb₀.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by
      have : κ * (c * L) ≤ κ * Real.log a := mul_le_mul_of_nonneg_left hla (by linarith)
      dsimp [L] at this ⊢; nlinarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by linarith)
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 6*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 6*L ≤ Real.log a^2 := by
        have : 6*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu w Mw hMw hwb hvar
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
      _ = C*Mw*(1+Real.log g)^2*(S/Real.log a^P)*(1+Real.log (S/a))^4 := by ring
      _ ≤ C*Mw*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) (by positivity))
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm w L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*Mw*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp
end SCU
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUWindow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
