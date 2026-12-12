/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part24
section Src_BHB_Arith_SmallCondAux7
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem dconv_sum_left {ι : Type*} (S : Finset ι) (a : ι → ℕ → ℝ) (b : ℕ → ℝ) :
    dconv (fun n => ∑ i ∈ S, a i n) b = fun n => ∑ i ∈ S, dconv (a i) b n := by
  funext n
  simp only [dconv, Finset.sum_mul]
  exact Finset.sum_comm
theorem sml_zero (i g D : ℕ) : sml i g D 0 = 0 := by simp [sml]
theorem lg_zero (i : ℕ) : lg i 0 = 0 := by simp [lg]
theorem convL_singleton {f : ℕ → ℝ} (hf : f 0 = 0) : convL [f] = f := dconv_delta hf
theorem convL_pair (f : ℕ → ℝ) {g : ℕ → ℝ} (hg : g 0 = 0) : convL [f, g] = dconv f g := by
  show dconv f (dconv g delta) = dconv f g
  rw [dconv_delta hg]
theorem _root_.BHB.Arith.DB.nonneg_const_wp9 {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : DB s (max B 0) a := by
  intro n
  refine le_trans (h n) ?_
  have h1 : 0 ≤ (1 + Real.log n) ^ s :=
    pow_nonneg (by have := Real.log_natCast_nonneg n; linarith) s
  have h2 := dtau_nonneg s n
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1) h2
theorem exists_DB_dconv {a b : ℕ → ℝ} (ha : ∃ (s : ℕ) (B : ℝ), DB s B a)
    (hb : ∃ (s : ℕ) (B : ℝ), DB s B b) : ∃ (s : ℕ) (B : ℝ), DB s B (dconv a b) := by
  obtain ⟨s, B, h1⟩ := ha
  obtain ⟨t, B', h2⟩ := hb
  exact ⟨_, _, h1.nonneg_const_wp9.dconv h2.nonneg_const_wp9 (le_max_right _ _) (le_max_right _ _)⟩
theorem exists_DB_rd {a : ℕ → ℝ} (ha : ∃ (s : ℕ) (B : ℝ), DB s B a) {g : ℕ} (hg : 1 ≤ g)
    (r : ℕ) : ∃ (s : ℕ) (B : ℝ), DB s B (rd a g r) := by
  obtain ⟨s, B, h1⟩ := ha
  exact ⟨_, _, h1.nonneg_const_wp9.rd (le_max_right _ _) hg r⟩
theorem exists_DB_smoothConv {is : List ℕ} (his : ∀ i ∈ is, i ≤ 2) :
    ∃ (s : ℕ) (B : ℝ), DB s B (smoothConv is) :=
  ⟨_, _, DB_convL (le_refl (1 : ℝ)) (is.map lg) (fun f hf => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact DB_lg (his i hi))⟩
theorem rd_smoothConv (is : List ℕ) (hlen : is.length ≤ 2) (his : ∀ i ∈ is, i ≤ 2) {h : ℕ}
    (hh : 1 ≤ h) {R : ℕ} (hR : 1 ≤ R) :
    ∃ (S : Finset ℕ) (L' : ℕ → List (ℕ → ℝ)), (S.card : ℝ) ≤ dtau 2 h ∧
      rd (smoothConv is) h R = (fun m => ∑ t ∈ S, convL (L' t) m) ∧
      ∀ t ∈ S, (L' t).length ≤ 2 ∧ ∀ f ∈ L' t, ∃ i g₃ D₃ : ℕ, i ≤ 2 ∧ 1 ≤ g₃ ∧ g₃ ∣ h ∧
        1 ≤ D₃ ∧ D₃ ∣ R * h ∧ f = sml i g₃ D₃ := by
  have hτ1 : 1 ≤ dtau 2 h := one_le_dtau (by norm_num) (by omega)
  match is, hlen, his with
  | [], _, _ =>
    by_cases h1 : h = 1
    · refine ⟨{0}, fun _ => [], by simpa using hτ1, ?_, ?_⟩
      · show rd delta h R = _
        rw [rd_delta hh R]
        funext m
        simp [h1, convL]
      · intro t _
        exact ⟨by simp, by simp⟩
    · refine ⟨∅, fun _ => [], by simpa using le_trans zero_le_one hτ1, ?_, ?_⟩
      · show rd delta h R = _
        rw [rd_delta hh R]
        funext m
        simp [h1]
      · intro t ht
        simp at ht
  | [i₁], _, his =>
    have hi₁ : i₁ ≤ 2 := his i₁ (by simp)
    refine ⟨{0}, fun _ => [sml i₁ h R], by simpa using hτ1, ?_, ?_⟩
    · show rd (convL [lg i₁]) h R = _
      rw [convL_singleton (lg_zero i₁), rd_lg hh i₁ R]
      funext m
      simp [convL_singleton (sml_zero i₁ h R)]
    · intro t _
      refine ⟨by simp, ?_⟩
      intro f hf
      simp only [List.mem_singleton] at hf
      exact ⟨i₁, h, R, hi₁, hh, dvd_rfl, hR, dvd_mul_right R h, hf⟩
  | [i₁, i₂], _, his =>
    have hi₁ : i₁ ≤ 2 := his i₁ (by simp)
    have hi₂ : i₂ ≤ 2 := his i₂ (by simp)
    refine ⟨h.divisors, fun h₁ => [sml i₁ h₁ (R * (h / h₁)), sml i₂ (h / h₁) R], ?_, ?_, ?_⟩
    · rw [dtau_two]
    · show rd (convL [lg i₁, lg i₂]) h R = _
      rw [convL_pair _ (lg_zero i₂), rd_dconv _ _ hh R]
      funext m
      apply Finset.sum_congr rfl
      intro h₁ hh₁
      have hd := Nat.dvd_of_mem_divisors hh₁
      have hh₁pos : 1 ≤ h₁ := Nat.pos_of_dvd_of_pos hd (by omega)
      have hq : 1 ≤ h / h₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hh₁pos
      rw [rd_lg hh₁pos, rd_lg hq, convL_pair _ (sml_zero _ _ _)]
    · intro h₁ hh₁
      have hd := Nat.dvd_of_mem_divisors hh₁
      have hh₁pos : 1 ≤ h₁ := Nat.pos_of_dvd_of_pos hd (by omega)
      have hq : 1 ≤ h / h₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hh₁pos
      refine ⟨by simp, ?_⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨i₁, h₁, R * (h / h₁), hi₁, hh₁pos, hd, Nat.mul_pos hR hq,
          Nat.mul_dvd_mul_left R (Nat.div_dvd_of_dvd hd), rfl⟩
      · exact ⟨i₂, h / h₁, R, hi₂, hq, Nat.div_dvd_of_dvd hd, hR, dvd_mul_right R h, rfl⟩
  | _ :: _ :: _ :: _, hlen, _ =>
    exfalso
    simp only [List.length_cons] at hlen
    omega
theorem SCB_F_smooth_prime {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {A B'' T Cr : ℝ} (hT : 3 ≤ T)
    (hCr : 0 < Cr)
    (hred : ∀ (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (l : List (ℕ → ℝ)) (j g' D : ℕ), 1 ≤ g₀ → 1 ≤ B →
      DB 2 B F → SuppLe (T ^ θ) F → l.length ≤ 2 → (∀ f ∈ l, IsSmooth B f) → j ≤ 1 → 1 ≤ g' →
      (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 →
      SCB θ H T A g₀ (dconv (dconv F (convL l)) (rd (vm j) g' D))
        (Cr * B ^ 3 * dtau 2 g' / Real.log T ^ B''))
    {g₀ : ℕ} {B : ℝ} {F' : ℕ → ℝ} {is : List ℕ} {j g' D h R : ℕ} (hg₀ : 1 ≤ g₀) (hB : 1 ≤ B)
    (hF' : DB 2 B F') (hsupp : SuppLe (T ^ θ) F') (hlen : is.length ≤ 2)
    (his : ∀ i ∈ is, i ≤ 2) (hh : 1 ≤ h) (hR : 1 ≤ R)
    (hBh : (1 + Real.log h) ^ 2 * dtau 2 (R * h) ≤ B) (hj : j ≤ 1) (hg' : 1 ≤ g')
    (hg'T : (g' : ℝ) ≤ T) (hD : 1 ≤ D) (hDT : (D : ℝ) ≤ T ^ 2) :
    SCB θ H T A g₀ (dconv (dconv F' (rd (smoothConv is) h R)) (rd (vm j) g' D))
      (dtau 2 h * (Cr * B ^ 3 * dtau 2 g' / Real.log T ^ B'')) := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hB0 : 0 ≤ B := by linarith
  have hK0 : 0 ≤ Cr * B ^ 3 * dtau 2 g' / Real.log T ^ B'' :=
    div_nonneg (mul_nonneg (by positivity) (dtau_nonneg 2 g')) (Real.rpow_nonneg hL0.le _)
  obtain ⟨S, L', hcard, hrd, hatoms⟩ := rd_smoothConv is hlen his hh hR
  rw [hrd, dconv_sum_right, dconv_sum_left]
  have hsm : ∀ t ∈ S, ∀ f ∈ L' t, IsSmooth B f := by
    intro t ht f hf
    obtain ⟨i, g₃, D₃, hi, hg₃, hg₃h, hD₃, hD₃R, rfl⟩ := (hatoms t ht).2 f hf
    refine ⟨i, g₃, D₃, hi, hg₃, hD₃, rfl, le_trans ?_ hBh⟩
    have h1 : Real.log g₃ ≤ Real.log h :=
      Real.log_le_log (by exact_mod_cast hg₃) (by exact_mod_cast Nat.le_of_dvd (by omega) hg₃h)
    have hRh : R * h ≠ 0 := by
      have := Nat.mul_pos hR hh
      omega
    have h2 : dtau 2 D₃ ≤ dtau 2 (R * h) := dtau_dvd_le (by norm_num) hD₃R hRh
    have h3 : 0 ≤ Real.log g₃ := Real.log_natCast_nonneg _
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) h2 (dtau_nonneg _ _)
      (by positivity)
  have hP : DB 2 (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')) (rd (vm j) g' D) :=
    (DB_vm hj).rd zero_le_one hg' D
  have h := SCB.sum (θ := θ) hH (A := A) hT0 (g₀ := g₀) S
    (fun t => dconv (dconv F' (convL (L' t))) (rd (vm j) g' D))
    (fun _ => Cr * B ^ 3 * dtau 2 g' / Real.log T ^ B'')
    (by
      intro t ht
      exact exists_DB_dconv (exists_DB_dconv ⟨_, _, hF'⟩
        ⟨_, _, DB_convL hB (L' t) (fun f hf => (hsm t ht f hf).DB_wp9)⟩) ⟨_, _, hP⟩)
    (by
      intro t ht
      exact hred g₀ B F' (L' t) j g' D hg₀ hB hF' hsupp (hatoms t ht).1 (hsm t ht) hj hg' hg'T
        hD hDT)
  refine h.mono ?_ hT0
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hK0
theorem SCU_seqA_core {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {A B'' T Cr : ℝ} (hT : 3 ≤ T)
    (hCr : 0 < Cr)
    (hred : ∀ (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (l : List (ℕ → ℝ)) (j g' D : ℕ), 1 ≤ g₀ → 1 ≤ B →
      DB 2 B F → SuppLe (T ^ θ) F → l.length ≤ 2 → (∀ f ∈ l, IsSmooth B f) → j ≤ 1 → 1 ≤ g' →
      (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 →
      SCB θ H T A g₀ (dconv (dconv F (convL l)) (rd (vm j) g' D))
        (Cr * B ^ 3 * dtau 2 g' / Real.log T ^ B''))
    {F : ℕ → ℝ} {is : List ℕ} {j : ℕ} (hF : DB 1 1 F) (hsupp : SuppLe (T ^ θ) F)
    (hlen : is.length ≤ 2) (his : ∀ i ∈ is, i ≤ 2) (hj : j ≤ 1) {g r : ℕ} (hg : 1 ≤ g)
    (hr : 1 ≤ r) (hgT : (g : ℝ) ≤ T) (hrT : (r : ℝ) ≤ T ^ 2) :
    SCB θ H T A g (rd (seqA F is j) g r)
      (dtau 2 g ^ 3 * (Cr * ((1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r) ^ 3 * dtau 2 g
        / Real.log T ^ B'')) := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hLB : 0 < Real.log T ^ B'' := Real.rpow_pos_of_pos hL0 _
  have hτg : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
  have hτr : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
  have hTθ0 : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le θ
  set B := (1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r with hBdef
  have hL2 : 1 ≤ (1 + Real.log T) ^ 2 := one_le_pow₀ (by linarith)
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ (1 + Real.log T) ^ 2 * dtau 2 g := one_le_mul_of_one_le_of_one_le hL2 hτg
    exact one_le_mul_of_one_le_of_one_le h1 hτr
  have hB0 : 0 ≤ B := by linarith
  have hCB : 0 ≤ Cr * B ^ 3 := by positivity
  set K₀ := Cr * B ^ 3 * dtau 2 g / Real.log T ^ B'' with hK₀
  have hK₀0 : 0 ≤ K₀ := div_nonneg (mul_nonneg hCB (by linarith)) hLB.le
  have hSdb := exists_DB_smoothConv his
  have hFdb : ∃ (s : ℕ) (B : ℝ), DB s B F := ⟨_, _, hF⟩
  unfold seqA
  rw [rd_dconv _ _ hg r]
  have h1 := SCB.sum (θ := θ) hH (A := A) hT0 (g₀ := g) g.divisors
    (fun g₁ => dconv (rd (dconv F (smoothConv is)) g₁ (r * (g / g₁))) (rd (vm j) (g / g₁) r))
    (fun _ => dtau 2 g ^ 2 * K₀) ?_ ?_
  · refine h1.mono ?_ hT0
    rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two]
    apply le_of_eq
    ring
  · intro g₁ hg₁
    have hd := Nat.dvd_of_mem_divisors hg₁
    have hg₁pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hd (by omega)
    have hq : 1 ≤ g / g₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg₁pos
    exact exists_DB_dconv (exists_DB_rd (exists_DB_dconv hFdb hSdb) hg₁pos _)
      (exists_DB_rd ⟨_, _, DB_vm hj⟩ hq r)
  · intro g₁ hg₁
    have hd := Nat.dvd_of_mem_divisors hg₁
    have hg₁pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hd (by omega)
    have hg₁g : g₁ ≤ g := Nat.le_of_dvd (by omega) hd
    have hq : 1 ≤ g / g₁ := Nat.div_pos hg₁g hg₁pos
    have hg'T : ((g / g₁ : ℕ) : ℝ) ≤ T :=
      le_trans (by exact_mod_cast Nat.div_le_self g g₁) hgT
    have hR₁ : 1 ≤ r * (g / g₁) := Nat.mul_pos hr hq
    have hτq : dtau 2 (g / g₁) ≤ dtau 2 g :=
      dtau_dvd_le (by norm_num) (Nat.div_dvd_of_dvd hd) (by omega)
    show SCB θ H T A g
      (dconv (rd (dconv F (smoothConv is)) g₁ (r * (g / g₁))) (rd (vm j) (g / g₁) r))
      (dtau 2 g ^ 2 * K₀)
    rw [rd_dconv F (smoothConv is) hg₁pos (r * (g / g₁)), dconv_sum_left]
    have h2 := SCB.sum (θ := θ) hH (A := A) hT0 (g₀ := g) g₁.divisors
      (fun g₂ => dconv (dconv (rd F g₂ (r * (g / g₁) * (g₁ / g₂)))
        (rd (smoothConv is) (g₁ / g₂) (r * (g / g₁)))) (rd (vm j) (g / g₁) r))
      (fun _ => dtau 2 g * K₀) ?_ ?_
    · refine h2.mono ?_ hT0
      rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two]
      have h3 : dtau 2 g₁ ≤ dtau 2 g := dtau_dvd_le (by norm_num) hd (by omega)
      calc dtau 2 g₁ * (dtau 2 g * K₀) ≤ dtau 2 g * (dtau 2 g * K₀) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith) hK₀0)
        _ = dtau 2 g ^ 2 * K₀ := by ring
    · intro g₂ hg₂
      have hd₂ := Nat.dvd_of_mem_divisors hg₂
      have hg₂pos : 1 ≤ g₂ := Nat.pos_of_dvd_of_pos hd₂ (by omega)
      have hh : 1 ≤ g₁ / g₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₂) hg₂pos
      exact exists_DB_dconv (exists_DB_dconv (exists_DB_rd hFdb hg₂pos _)
        (exists_DB_rd hSdb hh _)) (exists_DB_rd ⟨_, _, DB_vm hj⟩ hq r)
    · intro g₂ hg₂
      have hd₂ := Nat.dvd_of_mem_divisors hg₂
      have hg₂pos : 1 ≤ g₂ := Nat.pos_of_dvd_of_pos hd₂ (by omega)
      have hg₂g₁ : g₂ ≤ g₁ := Nat.le_of_dvd (by omega) hd₂
      have hh : 1 ≤ g₁ / g₂ := Nat.div_pos hg₂g₁ hg₂pos
      have hg₂T : (g₂ : ℝ) ≤ T := le_trans (by exact_mod_cast le_trans hg₂g₁ hg₁g) hgT
      have hhT : ((g₁ / g₂ : ℕ) : ℝ) ≤ T :=
        le_trans (by exact_mod_cast le_trans (Nat.div_le_self g₁ g₂) hg₁g) hgT
      have hF' : DB 2 B (rd F g₂ (r * (g / g₁) * (g₁ / g₂))) := by
        have h0 := hF.rd zero_le_one hg₂pos (r * (g / g₁) * (g₁ / g₂))
        have hlog0 : 0 ≤ Real.log g₂ := Real.log_natCast_nonneg g₂
        have hlog : Real.log g₂ ≤ Real.log T :=
          Real.log_le_log (by exact_mod_cast hg₂pos) hg₂T
        refine h0.mono (by norm_num) ?_ (by rw [dtau_one (by omega)]; positivity)
        rw [dtau_one (by omega), one_mul, mul_one, pow_one]
        have h4 : 1 + Real.log g₂ ≤ (1 + Real.log T) ^ 2 := by nlinarith
        have h5 : (1 + Real.log T) ^ 2 ≤ (1 + Real.log T) ^ 2 * dtau 2 g :=
          le_mul_of_one_le_right (by positivity) hτg
        have h6 : (1 + Real.log T) ^ 2 * dtau 2 g ≤ B :=
          le_mul_of_one_le_right (by positivity) hτr
        linarith
      have hsupp' : SuppLe (T ^ θ) (rd F g₂ (r * (g / g₁) * (g₁ / g₂))) :=
        (hsupp.rd hg₂pos _).mono_wp9 (div_le_self hTθ0 (by exact_mod_cast hg₂pos))
      have hBh : (1 + Real.log ((g₁ / g₂ : ℕ) : ℝ)) ^ 2 * dtau 2 (r * (g / g₁) * (g₁ / g₂))
          ≤ B := by
        have hlog0 : 0 ≤ Real.log ((g₁ / g₂ : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hlog : Real.log ((g₁ / g₂ : ℕ) : ℝ) ≤ Real.log T :=
          Real.log_le_log (by exact_mod_cast hh) hhT
        have hdvd : r * (g / g₁) * (g₁ / g₂) ∣ r * g := by
          rw [mul_assoc]
          apply Nat.mul_dvd_mul_left
          have h7 : g / g₁ * (g₁ / g₂) ∣ g / g₁ * g₁ :=
            Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd₂)
          rwa [Nat.div_mul_cancel hd] at h7
        have hrg : r * g ≠ 0 := by
          have := Nat.mul_pos hr hg
          omega
        have h8 : dtau 2 (r * (g / g₁) * (g₁ / g₂)) ≤ dtau 2 r * dtau 2 g :=
          le_trans (dtau_dvd_le (by norm_num) hdvd hrg) (dtau_mul_le 2 r g)
        calc (1 + Real.log ((g₁ / g₂ : ℕ) : ℝ)) ^ 2 * dtau 2 (r * (g / g₁) * (g₁ / g₂))
            ≤ (1 + Real.log T) ^ 2 * (dtau 2 r * dtau 2 g) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) h8 (dtau_nonneg _ _)
                (by positivity)
          _ = B := by rw [hBdef]; ring
      have h3 := SCB_F_smooth_prime hH hT hCr hred hg hB1 hF' hsupp' hlen his hh hR₁ hBh hj hq
        hg'T hr hrT
      refine h3.mono ?_ hT0
      have hτh : dtau 2 (g₁ / g₂) ≤ dtau 2 g :=
        dtau_dvd_le (by norm_num) (dvd_trans (Nat.div_dvd_of_dvd hd₂) hd) (by omega)
      have h9 : Cr * B ^ 3 * dtau 2 (g / g₁) / Real.log T ^ B'' ≤ K₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτq hCB) hLB.le
      exact mul_le_mul hτh h9
        (div_nonneg (mul_nonneg hCB (dtau_nonneg _ _)) hLB.le) (by linarith)
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux7
section Src_BHB_Arith_SmallCond
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem SCB_reduced {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (A B' : ℝ) (hA : 0 < A) (hB' : 0 < B') :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (l : List (ℕ → ℝ))
      (j g' D : ℕ), 1 ≤ g₀ → 1 ≤ B → DB 2 B F → SuppLe (T ^ θ) F → l.length ≤ 2 →
      (∀ f ∈ l, IsSmooth B f) → j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 →
      SCB θ H T A g₀ (dconv (dconv F (convL l)) (rd (vm j) g' D))
        (C * B ^ 3 * dtau 2 g' / Real.log T ^ B') := by
  obtain ⟨Cp, Tp, hCp, hprime⟩ := SC9.SCB_prime_aux hθ hθ' H hH 6 A B' hA hB'
  obtain ⟨Ct, Tt, hCt, hTt3, htype⟩ := SC9.SCB_typeI_term hθ hθ' H hH A B' hA
  refine ⟨Cp + 2 * Ct, max Tp Tt, by positivity, ?_⟩
  intro T hT g₀ B F l j g' D hg₀ hB hF hsupp hlen hl hj hg' hg'T hD hDT
  have hTp : Tp ≤ T := le_trans (le_max_left _ _) hT
  have hTt : Tt ≤ T := le_trans (le_max_right _ _) hT
  exact SC9.SCB_reduced_core hθ hθ' hH (le_trans hTt3 hTt) hCp hCt (hprime T hTp) (htype T hTt)
    g₀ B F l j g' D hg₀ hB hF hsupp hlen hl hj hg' hg'T hD hDT
theorem SCU_seqA {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (A B' : ℝ) (hA : 0 < A) (hB' : 0 < B') :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ), DB 1 1 F →
      SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      SCU θ H T A (seqA F is j) (C / Real.log T ^ B') := by
  obtain ⟨Cr, Tr, hCr, hred⟩ := SCB_reduced hθ hθ' H hH A (B' + 6) hA (by linarith)
  refine ⟨64 * Cr, max Tr 3, by positivity, ?_⟩
  intro T hT F is j hF hsupp hlen his hj g r q ψ hg hr hq hqA hgrq hψ
  have hTr : Tr ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log T := by linarith
  have hLB : 0 < Real.log T ^ B' := Real.rpow_pos_of_pos hL0 _
  have hTθT : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one T
  have hgq : g ≤ g * r * q := by
    calc g = g * 1 * 1 := by ring
      _ ≤ g * r * q := Nat.mul_le_mul (Nat.mul_le_mul_left g hr) (by omega)
  have hrq : r ≤ g * r * q := by
    calc r = 1 * r * 1 := by ring
      _ ≤ g * r * q := Nat.mul_le_mul (Nat.mul_le_mul_right r hg) (by omega)
  have hgT : (g : ℝ) ≤ T := le_trans (le_trans (by exact_mod_cast hgq) hgrq) hTθT
  have hrT : (r : ℝ) ≤ T ^ 2 := by
    have h1 : (r : ℝ) ≤ T := le_trans (le_trans (by exact_mod_cast hrq) hgrq) hTθT
    nlinarith
  have hcore := SC9.SCU_seqA_core hH hT3 hCr (hred T hTr) hF hsupp hlen his hj hg hr hgT hrT
  refine le_trans (hcore r q ψ hr hq hqA hgrq hψ) ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hτg : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
  have hτr : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
  have hτg0 : 0 ≤ dtau 2 g := by linarith
  have hτr0 : 0 ≤ dtau 2 r := by linarith
  have h1 : ((1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r) ^ 3
      ≤ 64 * Real.log T ^ 6 * (dtau 2 g ^ 3 * dtau 2 r ^ 3) := by
    have h2 : (1 + Real.log T) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
    have h3 : (1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r
        ≤ 4 * Real.log T ^ 2 * dtau 2 g * dtau 2 r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hτg0) hτr0
    calc ((1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r) ^ 3
        ≤ (4 * Real.log T ^ 2 * dtau 2 g * dtau 2 r) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h3 3
      _ = 64 * Real.log T ^ 6 * (dtau 2 g ^ 3 * dtau 2 r ^ 3) := by ring
  have h4 : Real.log T ^ (B' + 6) = Real.log T ^ B' * Real.log T ^ 6 := by
    rw [Real.rpow_add hL0, ← Real.rpow_natCast (Real.log T) 6]
    norm_num
  have h5 : dtau 2 g ^ 7 ≤ dtau 2 g ^ 16 := pow_le_pow_right₀ hτg (by norm_num)
  have h6 : dtau 2 r ^ 3 ≤ dtau 2 r ^ 8 := pow_le_pow_right₀ hτr (by norm_num)
  have hL6 : 0 < Real.log T ^ 6 := by positivity
  calc dtau 2 g ^ 3 * (Cr * ((1 + Real.log T) ^ 2 * dtau 2 g * dtau 2 r) ^ 3 * dtau 2 g
        / Real.log T ^ (B' + 6))
      ≤ dtau 2 g ^ 3 * (Cr * (64 * Real.log T ^ 6 * (dtau 2 g ^ 3 * dtau 2 r ^ 3)) * dtau 2 g
        / Real.log T ^ (B' + 6)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCr.le) hτg0
    _ = 64 * Cr / Real.log T ^ B' * (dtau 2 g ^ 7 * dtau 2 r ^ 3) := by
        rw [h4]
        field_simp
    _ ≤ 64 * Cr / Real.log T ^ B' * wt g r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold wt
        exact mul_le_mul h5 h6 (by positivity) (by positivity)
end BHB.Arith
end
end Src_BHB_Arith_SmallCond
section Src_BHB_Arith_AssemblyAux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.Asm
theorem Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 := by
  unfold Ppoly
  constructor
  · nlinarith
  · nlinarith
theorem mem_Krange {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) : 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ := by
  unfold Krange at hk
  rw [Finset.mem_Icc] at hk
  refine ⟨hk.1, ?_⟩
  have h2 : (k : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hk.2
  have h3 : 0 ≤ ymol θ T := by
    by_contra hneg
    have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hneg).le
    omega
  have h4 := le_trans h2 (Nat.floor_le h3)
  unfold ymol at h4
  exact h4
theorem abs_bcoef_le_one {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) : |bcoef θ T k| ≤ 1 := by
  obtain ⟨hk1, hky⟩ := mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 ≤ ymol θ T := le_trans hk1' hky
  have hy0 : 0 < ymol θ T := by linarith
  have hlogy : 0 ≤ Real.log (ymol θ T) := Real.log_nonneg hy1
  have h1 : 0 ≤ Real.log (ymol θ T / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; unfold ymol; linarith)
  have h2 : Real.log (ymol θ T / k) ≤ Real.log (ymol θ T) :=
    Real.log_le_log (by positivity) (div_le_self hy0.le hk1')
  have hx0 : 0 ≤ Real.log (ymol θ T / k) / Real.log (ymol θ T) := div_nonneg h1 hlogy
  have hx1 : Real.log (ymol θ T / k) / Real.log (ymol θ T) ≤ 1 := div_le_one_of_le₀ h2 hlogy
  obtain ⟨hP0, hP1⟩ := Ppoly_mem_Icc hx0 hx1
  have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    have := @ArithmeticFunction.abs_moebius_le_one k
    exact_mod_cast this
  unfold bcoef
  rw [abs_mul, abs_of_nonneg hP0]
  calc |(ArithmeticFunction.moebius k : ℝ)| * Ppoly (Real.log (ymol θ T / k) / Real.log (ymol θ T))
      ≤ 1 * 1 := mul_le_mul hmu hP1 hP0 zero_le_one
    _ = 1 := one_mul 1
theorem abs_bT_le_one (θ T : ℝ) (k : ℕ) : |bT θ T k| ≤ 1 := by
  unfold bT
  split_ifs with h
  · exact abs_bcoef_le_one h
  · rw [abs_zero]
    exact zero_le_one
theorem bT_zero (θ T : ℝ) : bT θ T 0 = 0 := by
  unfold bT
  rw [if_neg]
  intro h
  have := (mem_Krange h).1
  omega
theorem dtau_one_aux {n : ℕ} (hn : n ≠ 0) : dtau 1 n = 1 := by
  have h : dtau 1 n = ∑ d ∈ n.divisors, (if d = 1 then (1 : ℝ) else 0) := by
    unfold dtau
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold dtau
    rfl
  rw [h, Finset.sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr hn)]
theorem DB_bT_aux (θ T : ℝ) : DB 1 1 (bT θ T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [bT_zero, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one_aux hn.ne', mul_one, one_mul, pow_one]
    have h1 := abs_bT_le_one θ T n
    have h2 := Real.log_natCast_nonneg n
    linarith
theorem DB_bTlog_aux (θ T : ℝ) : DB 1 1 (bTlog θ T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold bTlog
    rw [bT_zero, zero_mul, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one_aux hn.ne', mul_one, one_mul, pow_one]
    unfold bTlog
    have h1 := abs_bT_le_one θ T n
    have h2 := Real.log_natCast_nonneg n
    rw [abs_mul, abs_of_nonneg h2]
    nlinarith [abs_nonneg (bT θ T n)]
theorem DB_seqA_aux {F : ℕ → ℝ} (hF : DB 1 1 F) {is : List ℕ} (his : is.length ≤ 2)
    (his' : ∀ i ∈ is, i ≤ 2) {j : ℕ} (hj : j ≤ 1) : DB 7 1 (seqA F is j) := by
  unfold seqA smoothConv
  have h1 : DB (2 * (is.map lg).length) (1 ^ (is.map lg).length) (convL (is.map lg)) :=
    DB_convL le_rfl _ (by
      intro f hf
      rw [List.mem_map] at hf
      obtain ⟨i, hi, rfl⟩ := hf
      exact DB_lg (his' i hi))
  rw [one_pow, List.length_map] at h1
  have h2 := (hF.dconv h1 zero_le_one zero_le_one).dconv (DB_vm hj) (by norm_num) zero_le_one
  exact h2.mono (by omega) (by norm_num) (by norm_num)
theorem summable_Dev_term (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun u : ℕ =>
      (a u : ℂ) * (cdev k s u * (w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) :=
  (summable_Dev w ha hk hT hs).of_norm
theorem Dev_add (w : Weight) {s₀ s₁ : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s₀ B a)
    (hb : DB s₁ B' b) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Dev w.h T (fun u => a u + b u) k s = Dev w.h T a k s + Dev w.h T b k s := by
  unfold Dev
  rw [← (summable_Dev_term w ha hk hT hs).tsum_add (summable_Dev_term w hb hk hT hs)]
  refine tsum_congr fun u => ?_
  push_cast
  ring
theorem Dev_smul (h : ℝ → ℝ) (T : ℝ) (c : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : ℤ) :
    Dev h T (fun u => c * a u) k s = (c : ℂ) * Dev h T a k s := by
  unfold Dev
  rw [← tsum_mul_left]
  refine tsum_congr fun u => ?_
  push_cast
  ring
theorem Dev_sum (w : Weight) {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a : ι → ℕ → ℝ)
    (ha : ∀ i ∈ S, ∃ (s₀ : ℕ) (B : ℝ), DB s₀ B (a i)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Dev w.h T (fun u => ∑ i ∈ S, c i * a i u) k s = ∑ i ∈ S, (c i : ℂ) * Dev w.h T (a i) k s := by
  have h1 : ∀ i ∈ S, Summable fun u : ℕ => (c i : ℂ) * ((a i u : ℂ) *
      (cdev k s u * (w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))) := by
    intro i hi
    obtain ⟨s₀, B, hDB⟩ := ha i hi
    exact (summable_Dev_term w hDB hk hT hs).mul_left _
  unfold Dev
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum h1]
  refine tsum_congr fun u => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem norm_wtwo_le_abs (h : ℝ → ℝ) (T x : ℝ) :
    ‖wtwo h T x‖ ≤ |h (-(2 * π * x / T))| + |h (2 * π * x / T)| := by
  unfold wtwo
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
theorem summable_wtwo_term (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    Summable fun u : ℕ => (a u : ℂ) * wtwo w.h T ((u : ℝ) / k) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < 2 * π / (k * T) := by positivity
  have hsum := (ha.summable_decay hc).mul_left (2 * C)
  refine Summable.of_norm_bounded hsum fun u => ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * π * ((u : ℝ) / k) / T := ⟨_, rfl⟩
  have hx : X = 2 * π / (k * T) * u := by rw [hX]; field_simp
  have hx0 : 0 ≤ 2 * π / (k * T) * (u : ℝ) := by positivity
  have habs : |X| = 2 * π / (k * T) * u := by rw [hx]; exact abs_of_nonneg hx0
  have h1 := hC (-X)
  have h2 := hC X
  rw [abs_neg, habs] at h1
  rw [habs] at h2
  have h3 := norm_wtwo_le_abs w.h T ((u : ℝ) / k)
  rw [← hX] at h3
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |a u| * ‖wtwo w.h T ((u : ℝ) / k)‖
      ≤ |a u| * (C / (1 + 2 * π / (k * T) * u) ^ 2 + C / (1 + 2 * π / (k * T) * u) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 2 * C * (|a u| / (1 + 2 * π / (k * T) * u) ^ 2) := by ring
theorem tsum_wtwo_sub_tsum_wmean (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    ∑' u : ℕ, (a u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (a u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)
      = Dev w.h T a k 1 + Dev w.h T a k (-1) := by
  have h1 := summable_wtwo_term w ha hk hT
  have d1 : HasSum (fun u : ℕ => (a u : ℂ) *
      (cdev k 1 u * (w.h (((1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)))
      (Dev w.h T a k 1) := (summable_Dev_term w ha hk hT (s := 1) (Or.inl rfl)).hasSum
  have d2 : HasSum (fun u : ℕ => (a u : ℂ) *
      (cdev k (-1) u * (w.h (((-1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)))
      (Dev w.h T a k (-1)) := (summable_Dev_term w ha hk hT (s := -1) (Or.inr rfl)).hasSum
  have hs : HasSum (fun u : ℕ => (a u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))
      (∑' u : ℕ, (a u : ℂ) * wtwo w.h T ((u : ℝ) / k) - Dev w.h T a k 1 - Dev w.h T a k (-1)) := by
    have h := (h1.hasSum.sub d1).sub d2
    have hfun : (fun u : ℕ => (a u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))
        = fun u : ℕ => (a u : ℂ) * wtwo w.h T ((u : ℝ) / k)
          - (a u : ℂ) * (cdev k 1 u * (w.h (((1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))
          - (a u : ℂ) *
            (cdev k (-1) u * (w.h (((-1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) := by
      funext u
      unfold wmean wtwo cdev
      push_cast
      simp only [one_mul, neg_mul, neg_div]
      ring
    rw [hfun]
    exact h
  rw [hs.tsum_eq]
  ring
theorem dconv_eq_sum_divisors (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = ∑ e ∈ m.divisors, a (m / e) * b e :=
  Nat.sum_divisorsAntidiagonal' (fun x y => a x * b y)
theorem dconv_eq_sum_divisors' (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = ∑ d ∈ m.divisors, a d * b (m / d) :=
  Nat.sum_divisorsAntidiagonal (fun x y => a x * b y)
theorem lg_zero_right (i : ℕ) : lg i 0 = 0 := by
  unfold lg
  rw [if_pos rfl]
theorem div_ne_zero_of_mem_divisors {m e : ℕ} (he : e ∈ m.divisors) : m / e ≠ 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2
  have hd : e ∣ m := (Nat.mem_divisors.mp he).1
  exact (Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)).ne'
theorem dconv_lg_zero (G : ℕ → ℝ) (m : ℕ) : dconv (lg 0) G m = ∑ e ∈ m.divisors, G e := by
  rw [dconv_eq_sum_divisors]
  refine Finset.sum_congr rfl fun e he => ?_
  unfold lg
  rw [if_neg (div_ne_zero_of_mem_divisors he), pow_zero, one_mul]
theorem dconv_lg_vm (i j d : ℕ) :
    dconv (lg i) (vm j) d
      = ∑ n ∈ d.divisors, Real.log ((d : ℝ) / n) ^ i * (Λ n * Real.log n ^ j) := by
  rw [dconv_eq_sum_divisors]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd : n ∣ d := Nat.dvd_of_mem_divisors hn
  have hn0 : n ≠ 0 := (Nat.pos_of_mem_divisors hn).ne'
  unfold lg vm
  rw [if_neg (div_ne_zero_of_mem_divisors hn), Nat.cast_div hd (by exact_mod_cast hn0)]
theorem delta_dconv {a : ℕ → ℝ} (ha : a 0 = 0) : dconv delta a = a := by
  rw [dconv_comm, dconv_delta ha]
theorem seqA_one (F : ℕ → ℝ) (i j : ℕ) : seqA F [i] j = dconv F (dconv (lg i) (vm j)) := by
  unfold seqA smoothConv
  simp only [List.map, convL]
  rw [dconv_delta (lg_zero_right i), dconv_assoc]
theorem seqA_two (F : ℕ → ℝ) (i₁ i₂ j : ℕ) :
    seqA F [i₁, i₂] j = dconv F (dconv (lg i₁) (dconv (lg i₂) (vm j))) := by
  unfold seqA smoothConv
  simp only [List.map, convL]
  rw [dconv_delta (lg_zero_right i₂), dconv_assoc, dconv_assoc]
theorem acoef_eq {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    acoef k m = seqA delta [0] 1 m + (-Real.log k) * seqA delta [0] 0 m := by
  rw [seqA_one, seqA_one, delta_dconv (dconv_zero_right _ _), delta_dconv (dconv_zero_right _ _),
    dconv_lg_zero, dconv_lg_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold acoef
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := hk
    exact_mod_cast this.ne'
  unfold vm
  rw [Real.log_div hn0 hk0]
  ring
theorem Acoef_eq {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (M : ℕ) :
    Acoef k₁ k₂ M = dconv (lg 0) (dconv (lg 2) (vm 0)) M + dconv (lg 0) (dconv (lg 1) (vm 1)) M
      + (Real.log k₁ - Real.log k₂) * dconv (lg 0) (dconv (lg 1) (vm 0)) M := by
  rw [dconv_lg_zero, dconv_lg_zero, dconv_lg_zero, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  unfold Acoef
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [dconv_lg_vm, dconv_lg_vm, dconv_lg_vm, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  have hk₁0 : (k₁ : ℝ) ≠ 0 := by
    have : 0 < k₁ := hk₁
    exact_mod_cast this.ne'
  have hk₂0 : (k₂ : ℝ) ≠ 0 := by
    have : 0 < k₂ := hk₂
    exact_mod_cast this.ne'
  have e1 : Real.log ((d : ℝ) * k₁ / k₂) = Real.log d + Real.log k₁ - Real.log k₂ := by
    rw [Real.log_div (mul_ne_zero hd0 hk₁0) hk₂0, Real.log_mul hd0 hk₁0]
  have e2 : Real.log d = Real.log ((d : ℝ) / n) + Real.log n := by
    rw [Real.log_div hd0 hn0]
    ring
  have key : ∀ ld ln lq l1 l2 v : ℝ, ld = lq + ln →
      lq * v * (ld + l1 - l2)
        = lq ^ 2 * (v * ln ^ 0) + lq ^ 1 * (v * ln ^ 1) + (l1 - l2) * (lq ^ 1 * (v * ln ^ 0)) := by
    intro ld ln lq l1 l2 v h
    rw [h]
    ring
  rw [e1]
  exact key _ _ _ _ _ _ e2
def shiftSeq (k : ℕ) (G : ℕ → ℝ) (u : ℕ) : ℝ := if k ∣ u then G (u / k) else 0
theorem DB_shiftSeq {s : ℕ} (hs : 1 ≤ s) {B : ℝ} (hB : 0 ≤ B) {G : ℕ → ℝ} (hG : DB s B G)
    {k : ℕ} (hk : 1 ≤ k) : DB s B (shiftSeq k G) := by
  intro u
  unfold shiftSeq
  have hlu : 0 ≤ 1 + Real.log u := by
    have := Real.log_natCast_nonneg u
    linarith
  have hnn : 0 ≤ B * (1 + Real.log u) ^ s * dtau s u :=
    mul_nonneg (mul_nonneg hB (pow_nonneg hlu s)) (dtau_nonneg s u)
  split_ifs with hku
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · rw [Nat.zero_div, hG.zero, abs_zero]
      exact hnn
    · have hq : u / k ∣ u := Nat.div_dvd_of_dvd hku
      have hqpos : 0 < u / k := Nat.div_pos (Nat.le_of_dvd hu hku) hk
      have h1 := hG (u / k)
      have h2 : dtau s (u / k) ≤ dtau s u := dtau_dvd_le hs hq hu.ne'
      have h3 : Real.log ((u / k : ℕ) : ℝ) ≤ Real.log u :=
        Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast Nat.div_le_self u k)
      have h4 : 0 ≤ Real.log ((u / k : ℕ) : ℝ) := Real.log_natCast_nonneg _
      refine le_trans h1 ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) s) hB) h2
        (dtau_nonneg _ _) (mul_nonneg hB (pow_nonneg hlu s))
  · rw [abs_zero]
    exact hnn
theorem sum_Krange_shift (θ T : ℝ) (X : ℕ → ℝ) (G : ℕ → ℝ) (hG : G 0 = 0) (u : ℕ) :
    ∑ k₁ ∈ Krange θ T, bcoef θ T k₁ * (X k₁ * shiftSeq k₁ G u)
      = dconv (fun k => bT θ T k * X k) G u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [dconv_zero_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold shiftSeq
    rw [if_pos (dvd_zero k), Nat.zero_div, hG, mul_zero, mul_zero]
  · rw [dconv_eq_sum_divisors']
    have e1 : ∑ k₁ ∈ Krange θ T, bcoef θ T k₁ * (X k₁ * shiftSeq k₁ G u)
        = ∑ k₁ ∈ (Krange θ T).filter (fun k => k ∣ u), bcoef θ T k₁ * X k₁ * G (u / k₁) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold shiftSeq
      split_ifs <;> ring
    have e2 : ∑ d ∈ u.divisors, bT θ T d * X d * G (u / d)
        = ∑ d ∈ u.divisors.filter (fun k => k ∈ Krange θ T), bcoef θ T d * X d * G (u / d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold bT
      split_ifs <;> ring
    rw [e1]
    show _ = ∑ d ∈ u.divisors, bT θ T d * X d * G (u / d)
    rw [e2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, hu.ne'⟩, h1⟩
    · rintro ⟨⟨h2, _⟩, h1⟩
      exact ⟨h1, h2⟩
theorem sum_Krange_shift_one (θ T : ℝ) (G : ℕ → ℝ) (hG : G 0 = 0) (u : ℕ) :
    ∑ k₁ ∈ Krange θ T, bcoef θ T k₁ * shiftSeq k₁ G u = dconv (bT θ T) G u := by
  have h := sum_Krange_shift θ T (fun _ => 1) G hG u
  simp only [one_mul, mul_one] at h
  exact h
theorem sum_Krange_shift_log (θ T : ℝ) (G : ℕ → ℝ) (hG : G 0 = 0) (u : ℕ) :
    ∑ k₁ ∈ Krange θ T, bcoef θ T k₁ * (Real.log k₁ * shiftSeq k₁ G u)
      = dconv (bTlog θ T) G u :=
  sum_Krange_shift θ T (fun k => Real.log k) G hG u
theorem tsum_shiftSeq {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (G : ℕ → ℝ) (W : ℕ → ℂ) :
    ∑' M : ℕ, (G M : ℂ) * W (M * k₁) = ∑' u : ℕ, (shiftSeq k₁ G u : ℂ) * W u := by
  have hinj : Function.Injective fun M : ℕ => M * k₁ :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right hk₁ hab
  have hsupp : Function.support (fun u : ℕ => (shiftSeq k₁ G u : ℂ) * W u)
      ⊆ Set.range fun M : ℕ => M * k₁ := by
    intro u hu
    rw [Function.mem_support] at hu
    by_contra hnot
    apply hu
    have hdvd : ¬ k₁ ∣ u := by
      rintro ⟨c, hc⟩
      exact hnot ⟨c, by simp only [hc, mul_comm]⟩
    unfold shiftSeq
    rw [if_neg hdvd, Complex.ofReal_zero, zero_mul]
  refine Eq.trans ?_ (hinj.tsum_eq hsupp)
  refine tsum_congr fun M => ?_
  show (G M : ℂ) * W (M * k₁) = (shiftSeq k₁ G (M * k₁) : ℂ) * W (M * k₁)
  unfold shiftSeq
  rw [if_pos (Dvd.intro_left M rfl), Nat.mul_div_cancel M hk₁]
theorem DB_delta_aux : DB 1 1 delta := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold delta
    rw [if_neg (by norm_num), abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one_aux hn.ne', mul_one, one_mul, pow_one]
    have h2 := Real.log_natCast_nonneg n
    unfold delta
    split_ifs
    · rw [abs_one]
      linarith
    · rw [abs_zero]
      linarith
theorem log_le_log_T {θ T : ℝ} (hT : 1 ≤ T) (hθ1 : θ ≤ 1) {k : ℕ} (hk : k ∈ Krange θ T) :
    0 ≤ Real.log k ∧ Real.log k ≤ Real.log T := by
  obtain ⟨hk1, hky⟩ := mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨Real.log_natCast_nonneg k, Real.log_le_log hk0 (le_trans hky ?_)⟩
  calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT hθ1
    _ = T := Real.rpow_one T
theorem abs_bcoef_div_le {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoef θ T k / k| ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Krange hk).1
  rw [abs_div, abs_of_pos hk0]
  exact div_le_div_of_nonneg_right (abs_bcoef_le_one hk) hk0.le
theorem norm_inner_Lin1_le (w : Weight) {θ T : ℝ} (hT : 1 ≤ T) (hθ1 : θ ≤ 1) {k : ℕ}
    (hk : k ∈ Krange θ T) :
    ‖((bcoef θ T k / k : ℝ) : ℂ) *
        (∑' m : ℕ, (acoef k m : ℂ) * wtwo w.h T ((m : ℝ) / k)
          - ∑' m : ℕ, (acoef k m : ℂ) * wmean w.h T ((m : ℝ) / k) (rmean k m))‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ), (1 / (k : ℝ)) *
          (‖Dev w.h T (seqA delta [0] 1) k s‖
            + Real.log T * ‖Dev w.h T (seqA delta [0] 0) k s‖) := by
  obtain ⟨hk1, hky⟩ := mem_Krange hk
  obtain ⟨hlk0, hlkT⟩ := log_le_log_T hT hθ1 hk
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hS1 : DB 7 1 (seqA delta [0] 1) := DB_seqA_aux DB_delta_aux (by simp) (by simp) le_rfl
  have hS0 : DB 7 1 (seqA delta [0] 0) :=
    DB_seqA_aux DB_delta_aux (by simp) (by simp) (by norm_num)
  have hfun : acoef k = fun m => seqA delta [0] 1 m + (-Real.log k) * seqA delta [0] 0 m :=
    funext (acoef_eq hk1)
  have hDBa : DB 7 (1 + |(-Real.log k)| * 1) (acoef k) := by
    rw [hfun]
    exact hS1.add (hS0.smul _)
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 → ‖Dev w.h T (acoef k) k s‖
      ≤ ‖Dev w.h T (seqA delta [0] 1) k s‖
        + Real.log T * ‖Dev w.h T (seqA delta [0] 0) k s‖ := by
    intro s hs
    have h1 : Dev w.h T (acoef k) k s = Dev w.h T (seqA delta [0] 1) k s
        + Dev w.h T (fun m => (-Real.log k) * seqA delta [0] 0 m) k s := by
      rw [hfun]
      exact Dev_add w hS1 (hS0.smul _) hk1 hT0 hs
    rw [h1, Dev_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlk0]
    have := mul_le_mul_of_nonneg_right hlkT (norm_nonneg (Dev w.h T (seqA delta [0] 0) k s))
    linarith
  rw [tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Finset.sum_pair (by norm_num), ← mul_add]
  refine mul_le_mul (abs_bcoef_div_le hk) ?_ (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (add_le_add (hdev 1 (Or.inl rfl)) (hdev (-1) (Or.inr rfl)))
theorem norm_inner_PrimeLin_le (w : Weight) {θ T : ℝ} (hT : 1 ≤ T) (hθ1 : θ ≤ 1) {k₂ : ℕ}
    (hk₂ : k₂ ∈ Krange θ T) :
    ‖∑ k₁ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
        (∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
          - ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) *
              wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁)))‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ), (1 / (k₂ : ℝ)) *
          (‖Dev w.h T (seqA (bT θ T) [0, 2] 0) k₂ s‖ + ‖Dev w.h T (seqA (bT θ T) [0, 1] 1) k₂ s‖
            + ‖Dev w.h T (seqA (bTlog θ T) [0, 1] 0) k₂ s‖
            + Real.log T * ‖Dev w.h T (seqA (bT θ T) [0, 1] 0) k₂ s‖) := by
  obtain ⟨hk1, hky⟩ := mem_Krange hk₂
  obtain ⟨hlk0, hlkT⟩ := log_le_log_T hT hθ1 hk₂
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k₂ := by exact_mod_cast hk1
  have hG : ∀ i j : ℕ, i ≤ 2 → j ≤ 1 → DB 6 1 (dconv (lg 0) (dconv (lg i) (vm j))) := by
    intro i j hi hj
    have h := (DB_lg (by norm_num : 0 ≤ 2)).dconv ((DB_lg hi).dconv (DB_vm hj) zero_le_one
      zero_le_one) zero_le_one (by norm_num)
    exact h.mono (by norm_num) (by norm_num) (by norm_num)
  have hG1 := hG 2 0 le_rfl (by norm_num)
  have hG2 := hG 1 1 (by norm_num) le_rfl
  have hG3 := hG 1 0 (by norm_num) (by norm_num)
  have hE : ∀ k₁ ∈ Krange θ T, ∃ (s₀ : ℕ) (B : ℝ), DB s₀ B (shiftSeq k₁ (Acoef k₁ k₂)) := by
    intro k₁ hk₁
    have hk₁1 := (mem_Krange hk₁).1
    have hfun : Acoef k₁ k₂ = fun M => dconv (lg 0) (dconv (lg 2) (vm 0)) M
        + dconv (lg 0) (dconv (lg 1) (vm 1)) M
        + (Real.log k₁ - Real.log k₂) * dconv (lg 0) (dconv (lg 1) (vm 0)) M :=
      funext (Acoef_eq hk₁1 hk1)
    refine ⟨6, 1 + 1 + |Real.log k₁ - Real.log k₂| * 1, ?_⟩
    rw [hfun]
    exact DB_shiftSeq (by norm_num) (by positivity) ((hG1.add hG2).add (hG3.smul _)) hk₁1
  have hinner : ∀ k₁ ∈ Krange θ T,
      ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
          - ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) *
              wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁))
        = Dev w.h T (shiftSeq k₁ (Acoef k₁ k₂)) k₂ 1
          + Dev w.h T (shiftSeq k₁ (Acoef k₁ k₂)) k₂ (-1) := by
    intro k₁ hk₁
    have hk₁1 := (mem_Krange hk₁).1
    obtain ⟨s₀, B, hDB⟩ := hE k₁ hk₁
    have t1 := tsum_shiftSeq hk₁1 (Acoef k₁ k₂) (fun u => wtwo w.h T ((u : ℝ) / k₂))
    have t2 := tsum_shiftSeq hk₁1 (Acoef k₁ k₂)
      (fun u => wmean w.h T ((u : ℝ) / k₂) (rmean k₂ u))
    simp only [Nat.cast_mul] at t1 t2
    rw [t1, t2]
    exact tsum_wtwo_sub_tsum_wmean w hDB hk1 hT0
  have hcomb : (fun u => ∑ k₁ ∈ Krange θ T, bcoef θ T k₁ * shiftSeq k₁ (Acoef k₁ k₂) u)
      = fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
          + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u := by
    funext u
    have a1 := sum_Krange_shift_one θ T (dconv (lg 0) (dconv (lg 2) (vm 0)))
      (dconv_zero_right _ _) u
    have a2 := sum_Krange_shift_one θ T (dconv (lg 0) (dconv (lg 1) (vm 1)))
      (dconv_zero_right _ _) u
    have a3 := sum_Krange_shift_log θ T (dconv (lg 0) (dconv (lg 1) (vm 0)))
      (dconv_zero_right _ _) u
    have a4 := sum_Krange_shift_one θ T (dconv (lg 0) (dconv (lg 1) (vm 0)))
      (dconv_zero_right _ _) u
    rw [seqA_two, seqA_two, seqA_two, seqA_two, ← a1, ← a2, ← a3, ← a4, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk₁1 := (mem_Krange hk₁).1
    unfold shiftSeq
    split_ifs with hdvd
    · rw [Acoef_eq hk₁1 hk1]
      ring
    · ring
  have hS1 : DB 7 1 (seqA (bT θ T) [0, 2] 0) :=
    DB_seqA_aux (DB_bT_aux θ T) (by simp) (by simp) (by norm_num)
  have hS2 : DB 7 1 (seqA (bT θ T) [0, 1] 1) :=
    DB_seqA_aux (DB_bT_aux θ T) (by simp) (by simp) le_rfl
  have hS3 : DB 7 1 (seqA (bTlog θ T) [0, 1] 0) :=
    DB_seqA_aux (DB_bTlog_aux θ T) (by simp) (by simp) (by norm_num)
  have hS4 : DB 7 1 (seqA (bT θ T) [0, 1] 0) :=
    DB_seqA_aux (DB_bT_aux θ T) (by simp) (by simp) (by norm_num)
  have hsum : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∑ k₁ ∈ Krange θ T, (bcoef θ T k₁ : ℂ) * Dev w.h T (shiftSeq k₁ (Acoef k₁ k₂)) k₂ s
        = Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
          + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ s := by
    intro s hs
    rw [← hcomb]
    exact (Dev_sum w (Krange θ T) (fun k₁ => bcoef θ T k₁)
      (fun k₁ => shiftSeq k₁ (Acoef k₁ k₂)) hE hk1 hT0 hs).symm
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
          + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ s‖
        ≤ ‖Dev w.h T (seqA (bT θ T) [0, 2] 0) k₂ s‖ + ‖Dev w.h T (seqA (bT θ T) [0, 1] 1) k₂ s‖
            + ‖Dev w.h T (seqA (bTlog θ T) [0, 1] 0) k₂ s‖
            + Real.log T * ‖Dev w.h T (seqA (bT θ T) [0, 1] 0) k₂ s‖ := by
    intro s hs
    have h1 : Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
          + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ s
        = Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
            + seqA (bTlog θ T) [0, 1] 0 u) k₂ s
          + Dev w.h T (fun u => (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ s :=
      Dev_add w ((hS1.add hS2).add hS3) (hS4.smul _) hk1 hT0 hs
    have h2 : Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
            + seqA (bTlog θ T) [0, 1] 0 u) k₂ s
        = Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u) k₂ s
          + Dev w.h T (seqA (bTlog θ T) [0, 1] 0) k₂ s :=
      Dev_add w (hS1.add hS2) hS3 hk1 hT0 hs
    have h3 : Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u) k₂ s
        = Dev w.h T (seqA (bT θ T) [0, 2] 0) k₂ s + Dev w.h T (seqA (bT θ T) [0, 1] 1) k₂ s :=
      Dev_add w hS1 hS2 hk1 hT0 hs
    rw [h1, h2, h3, Dev_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlk0]
    have e1 := norm_add₃_le (a := Dev w.h T (seqA (bT θ T) [0, 2] 0) k₂ s)
      (b := Dev w.h T (seqA (bT θ T) [0, 1] 1) k₂ s)
      (c := Dev w.h T (seqA (bTlog θ T) [0, 1] 0) k₂ s)
    have e2 := mul_le_mul_of_nonneg_right hlkT
      (norm_nonneg (Dev w.h T (seqA (bT θ T) [0, 1] 0) k₂ s))
    linarith
  have hmain : ∑ k₁ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
        (∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
          - ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) *
              wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁)))
      = ((bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
        (Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
            + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ 1
          + Dev w.h T (fun u => seqA (bT θ T) [0, 2] 0 u + seqA (bT θ T) [0, 1] 1 u
            + seqA (bTlog θ T) [0, 1] 0 u + (-Real.log k₂) * seqA (bT θ T) [0, 1] 0 u) k₂ (-1)) := by
    rw [← hsum 1 (Or.inl rfl), ← hsum (-1) (Or.inr rfl), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [hinner k₁ hk₁]
    push_cast
    ring
  rw [hmain, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.sum_pair (by norm_num),
    ← mul_add]
  refine mul_le_mul (abs_bcoef_div_le hk₂) ?_ (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (add_le_add (hdev 1 (Or.inl rfl)) (hdev (-1) (Or.inr rfl)))
end BHB.Arith.Asm
end
end Src_BHB_Arith_AssemblyAux1
section Src_BHB_Arith_AssemblyAux2
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.Asm
theorem sum_geom_le_four {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 4) (J : ℕ) :
    ∑ j ∈ Finset.range J, x ^ j ≤ 4 := by
  have h1 := geom_sum_mul_neg x J
  have h2 : 0 ≤ ∑ j ∈ Finset.range J, x ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hx0 j
  have h3 : 0 ≤ x ^ J := pow_nonneg hx0 J
  have h4 := mul_nonneg h2 (sub_nonneg.mpr hx)
  nlinarith
theorem inv_sqrt_mul_two_pow {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) (j : ℕ) :
    1 / Real.sqrt (Q₀ * 2 ^ j) = 1 / Real.sqrt Q₀ * (1 / Real.sqrt 2) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ j ih =>
    have e : Q₀ * 2 ^ (j + 1) = Q₀ * 2 ^ j * 2 := by ring
    rw [e, Real.sqrt_mul (by positivity), ← one_div_mul_one_div, ih, pow_succ]
    ring
theorem inv_sqrt_two_le : 1 / Real.sqrt 2 ≤ 3 / 4 := by
  have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (by linarith)]
  linarith
theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [e, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, rpow_three_halves hx, one_div]
theorem dyadic_sum_le (N : ℕ) {η M₁ M₂ δ : ℝ} (hη : 1 ≤ η) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hδ : 0 ≤ δ) (X : ℕ → ℝ) (hX : ∀ q, 0 ≤ X q)
    (hsmall : ∀ q : ℕ, 2 ≤ q → q ≤ N → (q : ℝ) ≤ η → X q ≤ M₁ * (q : ℝ) ^ 2)
    (hlarge : ∀ Q : ℕ, 1 ≤ Q → Q < N →
      ∑ q ∈ Finset.Ioc Q (2 * Q), X q ≤ M₂ * (Q + Q * Real.sqrt Q * δ)) :
    ∑ q ∈ Finset.Icc 2 N, X q / ((q : ℝ) * Real.sqrt q)
      ≤ M₁ * (η * Real.sqrt η)
        + M₂ * (6 / Real.sqrt η + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) := by
  classical
  have hη0 : 0 ≤ η := by linarith
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun q : ℕ => (q : ℝ) ≤ η)]
  refine add_le_add ?_ ?_
  ·
    have hterm : ∀ q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η),
        X q / ((q : ℝ) * Real.sqrt q) ≤ M₁ * Real.sqrt η := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq2, hqN⟩, hqη⟩ := hq
      have hq0 : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      rw [div_le_iff₀ (mul_pos hq0 hsq)]
      have h1 := hsmall q hq2 hqN hqη
      have h2 : Real.sqrt q ≤ Real.sqrt η := Real.sqrt_le_sqrt hqη
      have h3 : (q : ℝ) ^ 2 = Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by
        have h4 := Real.mul_self_sqrt hq0.le
        calc (q : ℝ) ^ 2 = (q : ℝ) * (Real.sqrt q * Real.sqrt q) := by rw [h4]; ring
          _ = Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by ring
      calc X q ≤ M₁ * (q : ℝ) ^ 2 := h1
        _ = M₁ * Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by rw [h3]; ring
        _ ≤ M₁ * Real.sqrt η * ((q : ℝ) * Real.sqrt q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM₁)
              (mul_nonneg hq0.le hsq.le)
    have hcard : (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ) ≤ η := by
      have hsub : (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η) ⊆ Finset.Icc 1 ⌊η⌋₊ := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        rw [Finset.mem_Icc]
        exact ⟨by omega, Nat.le_floor hq.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((⌊η⌋₊ : ℕ) : ℝ) ≤ η := Nat.floor_le hη0
      have h3 : ((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card ≤ ⌊η⌋₊ := by omega
      have h4 : (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ)
          ≤ (⌊η⌋₊ : ℝ) := by exact_mod_cast h3
      linarith
    calc ∑ q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η),
          X q / ((q : ℝ) * Real.sqrt q)
        ≤ ∑ _q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η), M₁ * Real.sqrt η :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ)
            * (M₁ * Real.sqrt η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ η * (M₁ * Real.sqrt η) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hM₁ hsη.le)
      _ = M₁ * (η * Real.sqrt η) := by ring
  ·
    obtain ⟨Q₀, hQ₀def⟩ : ∃ Q₀ : ℕ, Q₀ = ⌊η⌋₊ := ⟨_, rfl⟩
    have hQ₀ : 1 ≤ Q₀ := by
      rw [hQ₀def]
      exact Nat.floor_pos.mpr hη
    have hQ₀r : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀
    have hηQ : η ≤ 2 * (Q₀ : ℝ) := by
      have h1 : η < (Q₀ : ℝ) + 1 := by
        rw [hQ₀def]
        exact Nat.lt_floor_add_one η
      have h2 : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
      linarith
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 2 N).filter (fun q : ℕ => ¬ (q : ℝ) ≤ η) :=
      ⟨_, rfl⟩
    rw [← hS]
    have hblock : ∀ q ∈ S, Q₀ * 2 ^ Nat.log 2 ((q - 1) / Q₀) < q
        ∧ q ≤ 2 * (Q₀ * 2 ^ Nat.log 2 ((q - 1) / Q₀)) ∧ q ≤ N := by
      intro q hq
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq2, hqN⟩, hqη⟩ := hq
      have hlt : Q₀ < q := by
        rw [hQ₀def]
        exact (Nat.floor_lt hη0).mpr (not_le.mp hqη)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (q - 1) / Q₀ := ⟨_, rfl⟩
      rw [← hm]
      have hm0 : m ≠ 0 := by
        rw [hm]
        exact (Nat.div_pos (by omega) hQ₀).ne'
      obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ Nat.log 2 m := ⟨_, rfl⟩
      rw [← hP]
      have h1 : P ≤ m := by
        rw [hP]
        exact Nat.pow_log_le_self 2 hm0
      have h2 : m < P * 2 := by
        rw [hP, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) m
      have h3 : Q₀ * m ≤ q - 1 := by
        rw [hm]
        exact Nat.mul_div_le _ _
      have h4 : q - 1 < Q₀ * (m + 1) := by
        rw [hm]
        exact Nat.lt_mul_div_succ _ hQ₀
      have h5 : Q₀ * P ≤ Q₀ * m := Nat.mul_le_mul_left _ h1
      have h6 : Q₀ * (m + 1) ≤ Q₀ * (P * 2) := Nat.mul_le_mul_left _ (by omega)
      have h7 : Q₀ * (P * 2) = 2 * (Q₀ * P) := by ring
      refine ⟨by omega, by omega, hqN⟩
    have hmaps : ∀ q ∈ S, Nat.log 2 ((q - 1) / Q₀) ∈ Finset.range (Nat.log 2 N + 1) := by
      intro q hq
      have hqN := (hblock q hq).2.2
      rw [Finset.mem_range]
      have h1 : (q - 1) / Q₀ ≤ N := le_trans (Nat.div_le_self _ _) (by omega)
      exact Nat.lt_succ_of_le (Nat.log_mono_right h1)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j), X q / ((q : ℝ) * Real.sqrt q)
          ≤ M₂ * (1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j) + δ) := by
      intro j _
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = Q₀ * 2 ^ j := ⟨_, rfl⟩
      have hQcast : (Q : ℝ) = (Q₀ : ℝ) * 2 ^ j := by
        rw [hQ]
        push_cast
        ring
      rw [← hQcast]
      have hQ1 : 1 ≤ Q := by
        rw [hQ]
        exact Nat.mul_pos hQ₀ (by positivity)
      have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
      have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQr
      have hbnn : 0 ≤ M₂ * (1 / Real.sqrt Q + δ) :=
        mul_nonneg hM₂ (add_nonneg (by positivity) hδ)
      rcases Finset.eq_empty_or_nonempty
        (S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j)) with hemp | ⟨q₀, hq₀⟩
      · rw [hemp, Finset.sum_empty]
        exact hbnn
      · rw [Finset.mem_filter] at hq₀
        obtain ⟨hq₀S, hq₀j⟩ := hq₀
        have hb := hblock q₀ hq₀S
        rw [hq₀j, ← hQ] at hb
        have hQN : Q < N := lt_of_lt_of_le hb.1 hb.2.2
        have hL := hlarge Q hQ1 hQN
        have hsub : S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j) ⊆ Finset.Ioc Q (2 * Q) := by
          intro q hq
          rw [Finset.mem_filter] at hq
          have hb' := hblock q hq.1
          rw [hq.2, ← hQ] at hb'
          exact Finset.mem_Ioc.mpr ⟨hb'.1, hb'.2.1⟩
        have hterm : ∀ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
            X q / ((q : ℝ) * Real.sqrt q) ≤ X q / ((Q : ℝ) * Real.sqrt Q) := by
          intro q hq
          have hmem := Finset.mem_Ioc.mp (hsub hq)
          have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hmem.1.le
          apply div_le_div_of_nonneg_left (hX q) (mul_pos hQr hsQ)
          exact mul_le_mul hQq (Real.sqrt_le_sqrt hQq) hsQ.le (le_trans hQr.le hQq)
        calc ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
              X q / ((q : ℝ) * Real.sqrt q)
            ≤ ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
                X q / ((Q : ℝ) * Real.sqrt Q) := Finset.sum_le_sum hterm
          _ ≤ ∑ q ∈ Finset.Ioc Q (2 * Q), X q / ((Q : ℝ) * Real.sqrt Q) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun q _ _ => div_nonneg (hX q) (mul_nonneg hQr.le hsQ.le))
          _ = (∑ q ∈ Finset.Ioc Q (2 * Q), X q) / ((Q : ℝ) * Real.sqrt Q) :=
              (Finset.sum_div _ _ _).symm
          _ ≤ M₂ * (Q + Q * Real.sqrt Q * δ) / ((Q : ℝ) * Real.sqrt Q) :=
              div_le_div_of_nonneg_right hL (mul_nonneg hQr.le hsQ.le)
          _ = M₂ * (1 / Real.sqrt Q + δ) := by
              field_simp
    have hgeom : ∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
        ≤ 6 / Real.sqrt η := by
      have hsQ₀ : 0 < Real.sqrt Q₀ := Real.sqrt_pos.mpr hQ₀r
      have h1 : ∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
          = 1 / Real.sqrt Q₀ * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (1 / Real.sqrt 2) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => inv_sqrt_mul_two_pow hQ₀r.le j
      have h2 := sum_geom_le_four (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) inv_sqrt_two_le
        (Nat.log 2 N + 1)
      have h3 : Real.sqrt η ≤ 3 / 2 * Real.sqrt Q₀ := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h4 : (3 / 2 * Real.sqrt Q₀) ^ 2 = 9 / 4 * (Q₀ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hQ₀r.le]
          norm_num
        rw [h4]
        linarith
      have h5 : 1 / Real.sqrt Q₀ ≤ 3 / 2 / Real.sqrt η := by
        rw [div_le_div_iff₀ hsQ₀ hsη]
        linarith
      rw [h1]
      calc 1 / Real.sqrt Q₀ * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (1 / Real.sqrt 2) ^ j
          ≤ 3 / 2 / Real.sqrt η * 4 :=
            mul_le_mul h5 h2 (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = 6 / Real.sqrt η := by ring
    calc ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j), X q / ((q : ℝ) * Real.sqrt q)
        ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1),
            M₂ * (1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j) + δ) := Finset.sum_le_sum hfiber
      _ = M₂ * (∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
            + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ M₂ * (6 / Real.sqrt η + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hM₂
open scoped Classical in
def Xq (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ) / (Nat.totient q : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖
theorem Xq_nonneg (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (q : ℕ) : 0 ≤ Xq H b r T q :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
theorem P0_eq_sum_Xq (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) :
    P0 H b r T Q = ∑ q ∈ Finset.Ioc Q (2 * Q), Xq H b r T q := rfl
theorem wt_nonneg (g r : ℕ) : 0 ≤ wt g r :=
  mul_nonneg (pow_nonneg (dtau_nonneg 2 g) 16) (pow_nonneg (dtau_nonneg 2 r) 8)
theorem inner_q_sum_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) {T : ℝ}
    (hT : Real.exp 2 ≤ T) (a : ℕ → ℝ) {A K₁ K₂ : ℝ} (hA : 1 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hSC : SCU θ H T A a K₁) (hLC : LCU θ H T a K₂) {g r : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ r) :
    ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)),
        Xq H (rd a g r) r T q / ((q : ℝ) * Real.sqrt q)
      ≤ 6 * (wt g r * (r * T)) * (K₁ * Real.log T ^ (2 * A)
          + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hL2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL1 : 1 ≤ Real.log T := by linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hA0 : 0 ≤ A := by linarith
  have hη : 1 ≤ Real.log T ^ A := Real.one_le_rpow hL1 hA0
  have hw : 0 ≤ wt g r := wt_nonneg g r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrT : 0 ≤ (r : ℝ) * T := by positivity
  have hW : 0 ≤ wt g r * ((r : ℝ) * T) := mul_nonneg hw hrT
  have hδ : 0 ≤ T ^ (-eps θ) := Real.rpow_nonneg hT0.le _
  have hgr : 0 < g * r := Nat.mul_pos hg hr
  have hN : ∀ q : ℕ, q ≤ ⌊T ^ θ⌋₊ / (g * r) → ((g * r * q : ℕ) : ℝ) ≤ T ^ θ := by
    intro q hq
    have h1 : q * (g * r) ≤ ⌊T ^ θ⌋₊ := (Nat.le_div_iff_mul_le hgr).mp hq
    have h2 : g * r * q ≤ ⌊T ^ θ⌋₊ := by rw [mul_comm]; exact h1
    have h3 : ((g * r * q : ℕ) : ℝ) ≤ (⌊T ^ θ⌋₊ : ℝ) := by exact_mod_cast h2
    exact le_trans h3 (Nat.floor_le (Real.rpow_nonneg hT0.le θ))
  have hsmall : ∀ q : ℕ, 2 ≤ q → q ≤ ⌊T ^ θ⌋₊ / (g * r) → (q : ℝ) ≤ Real.log T ^ A →
      Xq H (rd a g r) r T q ≤ K₁ * (wt g r * ((r : ℝ) * T)) * (q : ℝ) ^ 2 := by
    classical
    intro q hq2 hqN hqη
    have hq0 : (0 : ℝ) < q := by
      have : 0 < q := by omega
      exact_mod_cast this
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
      have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
      exact_mod_cast this
    have hM : 0 ≤ K₁ * wt g r * ((q : ℝ) * r * T) := by positivity
    have h1 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
        ≤ (Nat.totient q : ℝ) * (K₁ * wt g r * ((q : ℝ) * r * T)) := by
      have h2 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), K₁ * wt g r * ((q : ℝ) * r * T) := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        rw [Finset.mem_filter] at hψ
        exact hSC g r q ψ hg hr hq2 hqη (hN q hqN) hψ.2
      refine h2.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_primitive_le q (by omega)) hM
    unfold Xq
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
            ((Nat.totient q : ℝ) * (K₁ * wt g r * ((q : ℝ) * r * T))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hq0.le hφ.le)
      _ = K₁ * (wt g r * ((r : ℝ) * T)) * (q : ℝ) ^ 2 := by
          field_simp
  have hlarge : ∀ Q : ℕ, 1 ≤ Q → Q < ⌊T ^ θ⌋₊ / (g * r) →
      ∑ q ∈ Finset.Ioc Q (2 * Q), Xq H (rd a g r) r T q
        ≤ K₂ * (wt g r * ((r : ℝ) * T)) * (Q + Q * Real.sqrt Q * T ^ (-eps θ)) := by
    intro Q hQ1 hQN
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
    have h1 := hLC g r Q hg hr hQ1 (hN Q hQN.le)
    rw [P0_eq_sum_Xq, rpow_three_halves hQ0] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hmain := dyadic_sum_le (⌊T ^ θ⌋₊ / (g * r)) hη (mul_nonneg hK₁ hW) (mul_nonneg hK₂ hW) hδ
    (Xq H (rd a g r) r T) (Xq_nonneg H (rd a g r) r T) hsmall hlarge
  refine hmain.trans ?_
  have hsqrt : Real.sqrt (Real.log T ^ A) = Real.log T ^ (A / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
    congr 1
    ring
  have h32 : Real.log T ^ A * Real.sqrt (Real.log T ^ A) ≤ Real.log T ^ (2 * A) := by
    rw [hsqrt, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hinv : 6 / Real.sqrt (Real.log T ^ A) = 6 * Real.log T ^ (-(A / 2)) := by
    rw [hsqrt, Real.rpow_neg hL0, div_eq_mul_inv]
  have hJ : (((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ)) : ℝ) ≤ 2 * Real.log T := by
    have h1 : ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) : ℝ) ≤ Real.log T := by
      rcases Nat.eq_zero_or_pos (⌊T ^ θ⌋₊ / (g * r)) with h0 | hpos
      · rw [h0, Nat.log_zero_right]
        simpa using hL0
      · have h2 : 2 ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) ≤ ⌊T ^ θ⌋₊ / (g * r) :=
          Nat.pow_log_le_self 2 hpos.ne'
        have h3 : ⌊T ^ θ⌋₊ / (g * r) ≤ ⌊T ^ θ⌋₊ := Nat.div_le_self _ _
        have h4 : ((2 ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) : ℝ) ≤ (⌊T ^ θ⌋₊ : ℝ) := by
          exact_mod_cast le_trans h2 h3
        have h5 : (2 : ℝ) ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) ≤ T ^ θ := by
          have h6 := le_trans h4 (Nat.floor_le (Real.rpow_nonneg hT0.le θ))
          push_cast at h6
          exact h6
        have h7 := Real.log_le_log (by positivity) h5
        rw [Real.log_pow, Real.log_rpow hT0] at h7
        have h8 : θ * Real.log T ≤ 1 / 2 * Real.log T :=
          mul_le_mul_of_nonneg_right hθ'.le hL0
        have h9 := Real.log_two_gt_d9
        have h10 : (0 : ℝ) ≤ (Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) := Nat.cast_nonneg _
        nlinarith
    push_cast
    linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.log T ^ (2 * A) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.log T ^ (-(A / 2)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg hL0 _
  rw [hinv, ← hP, ← hR]
  rw [← hP] at h32
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = wt g r * ((r : ℝ) * T) := ⟨_, rfl⟩
  rw [← hWdef] at hW ⊢
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = T ^ (-eps θ) := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have e1 : K₁ * W * (Real.log T ^ A * Real.sqrt (Real.log T ^ A)) ≤ K₁ * W * P :=
    mul_le_mul_of_nonneg_left h32 (mul_nonneg hK₁ hW)
  have e2 : ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ ≤ 2 * Real.log T * δ :=
    mul_le_mul_of_nonneg_right hJ hδ
  have e3 : K₂ * W * (6 * R + ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ)
      ≤ K₂ * W * (6 * R + 2 * Real.log T * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₂ hW)
  have e4 : 0 ≤ K₁ * W * P := mul_nonneg (mul_nonneg hK₁ hW) hP0
  have e5 : 0 ≤ K₂ * W * (Real.log T * δ) :=
    mul_nonneg (mul_nonneg hK₂ hW) (mul_nonneg hL0 hδ)
  calc K₁ * W * (Real.log T ^ A * Real.sqrt (Real.log T ^ A))
        + K₂ * W * (6 * R + ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ)
      ≤ K₁ * W * P + K₂ * W * (6 * R + 2 * Real.log T * δ) := add_le_add e1 e3
    _ ≤ 6 * W * (K₁ * P + K₂ * (R + δ * Real.log T)) := by
        have e6 : 6 * W * (K₁ * P + K₂ * (R + δ * Real.log T))
            - (K₁ * W * P + K₂ * W * (6 * R + 2 * Real.log T * δ))
            = 5 * (K₁ * W * P) + 4 * (K₂ * W * (Real.log T * δ)) := by ring
        linarith
theorem DevSum_le_aux (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (e₁ e₂ : ℕ)
    (he₁ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 16 / n ≤ (1 + Real.log N) ^ e₁)
    (he₂ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 9 / n ≤ (1 + Real.log N) ^ e₂)
    {T : ℝ} (hT : Real.exp 2 ≤ T) (a : ℕ → ℝ) {s₀ : ℕ} {B A K₁ K₂ : ℝ} (ha : DB s₀ B a)
    (hA : 1 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hSC : SCU θ (hside w.h s) T A a K₁)
    (hLC : LCU θ (hside w.h s) T a K₂) :
    DevSum w.h θ T a s ≤ 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) *
      (K₁ * Real.log T ^ (2 * A)
        + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hL2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = K₁ * Real.log T ^ (2 * A)
      + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    have h1 : 0 ≤ Real.log T ^ (2 * A) := Real.rpow_nonneg hL0 _
    have h2 : 0 ≤ Real.log T ^ (-(A / 2)) := Real.rpow_nonneg hL0 _
    have h3 : 0 ≤ T ^ (-eps θ) := Real.rpow_nonneg hT0.le _
    positivity
  rw [← hU]
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = ⌊T ^ θ⌋₊ := ⟨_, rfl⟩
  have h0 : DevSum w.h θ T a s ≤ ∑ g ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, ∑ r ∈ Finset.Icc 1 ⌊T ^ θ⌋₊,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q := DevSum_le_triple w ha (θ := θ) hT1 hs
  rw [← hY] at h0
  refine h0.trans ?_
  have hterm : ∀ g ∈ Finset.Icc 1 Y, ∀ r ∈ Finset.Icc 1 Y,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q
        ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) := by
    intro g hg r hr
    rw [Finset.mem_Icc] at hg hr
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hφ : (0 : ℝ) < (Nat.totient r : ℝ) := by
      have : 0 < Nat.totient r := Nat.totient_pos.mpr hr.1
      exact_mod_cast this
    have h1 : ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q
        = ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w.h s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      have hq0 : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      rw [rpow_neg_three_halves hq0]
      ring
    have h2 := inner_q_sum_le hθ hθ' (hside w.h s) hT a hA hK₁ hK₂ hSC hLC hg.1 hr.1
    rw [← hU, ← hY] at h2
    rw [h1]
    have h3 : r / (Nat.totient r : ℝ) ≤ dtau 2 r := div_totient_le hr.1
    have h4 : 0 ≤ dtau 2 g ^ 16 := pow_nonneg (dtau_nonneg 2 g) 16
    have h5 : 0 ≤ dtau 2 r ^ 8 := pow_nonneg (dtau_nonneg 2 r) 8
    have h6 : dtau 2 r ^ 8 / (Nat.totient r : ℝ) ≤ dtau 2 r ^ 9 / r := by
      rw [div_le_div_iff₀ hφ hr0]
      rw [div_le_iff₀ hφ] at h3
      calc dtau 2 r ^ 8 * (r : ℝ) ≤ dtau 2 r ^ 8 * (dtau 2 r * (Nat.totient r : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 h5
        _ = dtau 2 r ^ 9 * (Nat.totient r : ℝ) := by ring
    calc (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w.h s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q)
        ≤ (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) * (6 * (wt g r * (r * T)) * U) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 8 / (Nat.totient r : ℝ)) * (6 * T * U)) := by
          unfold wt
          field_simp
      _ ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h6 (by positivity)) (div_nonneg h4 hg0.le)
  have hlogY : 1 + Real.log (Y : ℝ) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos Y with h0' | hpos
    · rw [h0']
      simp only [Nat.cast_zero, Real.log_zero, add_zero]
      linarith
    · have hYr : (0 : ℝ) < Y := by exact_mod_cast hpos
      have h1 : (Y : ℝ) ≤ T ^ θ := by
        rw [hY]
        exact Nat.floor_le (Real.rpow_nonneg hT0.le θ)
      have h2 := Real.log_le_log hYr h1
      rw [Real.log_rpow hT0] at h2
      have h3 : θ * Real.log T ≤ 1 / 2 * Real.log T := mul_le_mul_of_nonneg_right hθ'.le hL0
      linarith
  have hlogY0 : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_natCast_nonneg Y
    linarith
  have hS1 : ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g ≤ Real.log T ^ e₁ :=
    (he₁ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₁)
  have hS2 : ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r ≤ Real.log T ^ e₂ :=
    (he₂ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₂)
  have hS1nn : 0 ≤ ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g :=
    Finset.sum_nonneg fun g _ => div_nonneg (pow_nonneg (dtau_nonneg 2 g) 16) (Nat.cast_nonneg g)
  have hS2nn : 0 ≤ ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r :=
    Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (dtau_nonneg 2 r) 9) (Nat.cast_nonneg r)
  have h6TU : 0 ≤ 6 * T * U := by positivity
  calc ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
        (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
            Xq (hside w.h s) (rd a g r) r T q
      ≤ ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
          (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun r hr => hterm g hg r hr
    _ = (∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g) *
          ((∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r) * (6 * T * U)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.log T ^ e₁ * (Real.log T ^ e₂ * (6 * T * U)) :=
        mul_le_mul hS1 (mul_le_mul_of_nonneg_right hS2 h6TU)
          (mul_nonneg hS2nn h6TU) (pow_nonneg hL0 e₁)
    _ = 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) * U := by ring
end BHB.Arith.Asm
end
end Src_BHB_Arith_AssemblyAux2
section Src_BHB_Arith_Assembly
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem DevSum_nonneg (h : ℝ → ℝ) (θ T : ℝ) (a : ℕ → ℝ) (s : ℤ) : 0 ≤ DevSum h θ T a s := by
  unfold DevSum
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (norm_nonneg _)
theorem DB_delta : DB 1 1 delta := by
  intro n
  unfold delta
  by_cases hn : n = 1
  · subst hn
    simp [dtau]
  · rw [if_neg hn, abs_zero]
    have h1 : 0 ≤ dtau 1 n := by
      unfold dtau
      exact Finset.sum_nonneg fun d _ => by unfold dtau; split_ifs <;> norm_num
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    positivity
theorem SuppLe_delta {X : ℝ} (hX : 1 ≤ X) : SuppLe X delta := by
  intro n hn
  unfold delta
  rw [if_neg]
  rintro rfl
  norm_num at hn
  linarith
theorem DB_bT (θ : ℝ) {T : ℝ} (hT : 3 ≤ T) : DB 1 1 (bT θ T) := by
  have _ := hT
  exact Asm.DB_bT_aux θ T
theorem DB_bTlog (θ : ℝ) {T : ℝ} (hT : 3 ≤ T) : DB 1 1 (bTlog θ T) := by
  have _ := hT
  exact Asm.DB_bTlog_aux θ T
theorem SuppLe_bT (θ T : ℝ) : SuppLe (T ^ θ) (bT θ T) := by
  intro n hn
  unfold bT
  rw [if_neg]
  intro hmem
  unfold Krange at hmem
  rw [Finset.mem_Icc] at hmem
  have h1 : (n : ℝ) ≤ ymol θ T := by
    have h2 : (n : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hmem.2
    have h3 : 0 ≤ ymol θ T := by
      by_contra hneg
      push_neg at hneg
      have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact le_trans h2 (Nat.floor_le h3)
  unfold ymol at h1
  linarith
theorem SuppLe_bTlog (θ T : ℝ) : SuppLe (T ^ θ) (bTlog θ T) := by
  intro n hn
  unfold bTlog
  rw [SuppLe_bT θ T n hn, zero_mul]
theorem norm_Lin1_sub_Main1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ}
    (hT : 3 ≤ T) :
    ‖Lin1 w.h θ T - Main1 w.h θ T‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA delta [0] 1) s
            + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s) := by
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hdiff : Lin1 w.h θ T - Main1 w.h θ T
      = ∑ k ∈ Krange θ T, ((bcoef θ T k / k : ℝ) : ℂ) *
          (∑' m : ℕ, (acoef k m : ℂ) * wtwo w.h T ((m : ℝ) / k)
            - ∑' m : ℕ, (acoef k m : ℂ) * wmean w.h T ((m : ℝ) / k) (rmean k m)) := by
    unfold Lin1 Main1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => Asm.norm_inner_Lin1_le w hT1 hθ1 hk).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold DevSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem norm_PrimeLin_sub_MainP_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ}
    (hT : 3 ≤ T) :
    ‖PrimeLin w.h θ T - MainP w.h θ T‖
      ≤ 2 * ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
            + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
            + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s) := by
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hdiff : PrimeLin w.h θ T - MainP w.h θ T
      = -2 * ∑ k₂ ∈ Krange θ T, ∑ k₁ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
            (∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
              - ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) *
                  wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁))) := by
    unfold PrimeLin MainP
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k₂ _ => (mul_sub _ _ _).symm
  have h2 : ‖(-2 : ℂ)‖ = 2 := by
    rw [norm_neg]
    exact Complex.norm_ofNat 2
  rw [hdiff, norm_mul, h2]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k₂ hk₂ => Asm.norm_inner_PrimeLin_le w hT1 hθ1 hk₂).trans
    (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold DevSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem DB_seqA {F : ℕ → ℝ} (hF : DB 1 1 F) {is : List ℕ} (his : is.length ≤ 2)
    (his' : ∀ i ∈ is, i ≤ 2) {j : ℕ} (hj : j ≤ 1) : DB 7 1 (seqA F is j) :=
  Asm.DB_seqA_aux hF his his' hj
theorem eventually_rpow_neg_mul_log_pow_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T ≥ T₀, T ^ (-ε) * Real.log T ^ n ≤ 1 := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hε).bound (c := 1) one_pos
  rw [Filter.eventually_atTop] at h
  obtain ⟨T₁, hT₁⟩ := h
  refine ⟨max 3 T₁, le_max_left _ _, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have h1 := hT₁ T (le_trans (le_max_right _ _) hT)
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg hL n), abs_of_nonneg (Real.rpow_nonneg hT0.le ε)] at h1
  rw [Real.rpow_neg hT0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT0 ε), mul_one]
  exact h1
theorem DevSum_le_of_SCU_LCU (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (C₀ T₀ : ℝ) (c₁ : ℕ), 0 < C₀ ∧ ∀ T ≥ T₀, ∀ (a : ℕ → ℝ) (s₀ : ℕ) (B A K₁ K₂ : ℝ),
      DB s₀ B a → 1 ≤ A → 0 ≤ K₁ → 0 ≤ K₂ → SCU θ (hside w.h s) T A a K₁ →
      LCU θ (hside w.h s) T a K₂ →
      DevSum w.h θ T a s ≤ C₀ * T * Real.log T ^ c₁ *
        (K₁ * Real.log T ^ (2 * A)
          + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  refine ⟨6, Real.exp 2, 2 ^ 16 + 2 ^ 9, by norm_num,
    fun T hT a s₀ B A K₁ K₂ ha hA hK₁ hK₂ hSC hLC => ?_⟩
  have h := Asm.DevSum_le_aux w hθ hθ' hs (2 ^ 16) (2 ^ 9) (fun N => sum_dtau_pow_div_le 2 16 N)
    (fun N => sum_dtau_pow_div_le 2 9 N) hT a ha hA hK₁ hK₂ hSC hLC
  rw [← pow_add] at h
  exact h
theorem DevSum_seqA_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ) (s : ℤ),
      DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      (s = 1 ∨ s = -1) → DevSum w.h θ T (seqA F is j) s ≤ C * T / Real.log T := by
  have key : ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ C T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (F : ℕ → ℝ)
      (is : List ℕ) (j : ℕ), DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) →
      j ≤ 1 → DevSum w.h θ T (seqA F is j) s ≤ C * T / Real.log T := by
    intro s hs
    have hH := adm_hside w hs
    obtain ⟨C₀, T₀, c₁, hC₀, h5⟩ := DevSum_le_of_SCU_LCU w hθ hθ' hs
    obtain ⟨CL, TL, c, hCL, hLC⟩ := LCU_seqA hθ hθ' (hside w.h s) hH
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * ((c₁ : ℝ) + c + 2) := ⟨_, rfl⟩
    have hc₁0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hA1 : 1 ≤ A := by
      rw [hAdef]
      linarith
    obtain ⟨B', hB'def⟩ : ∃ B' : ℝ, B' = 2 * A + c₁ + 1 := ⟨_, rfl⟩
    have hB'0 : 0 < B' := by
      rw [hB'def]
      linarith
    obtain ⟨CS, TS, hCS, hSC⟩ := SCU_seqA hθ hθ' (hside w.h s) hH A B' (by linarith) hB'0
    have hε : 0 < eps θ := by
      unfold eps
      linarith
    obtain ⟨TE, hTE3, hE⟩ := eventually_rpow_neg_mul_log_pow_le hε (c₁ + c + 2)
    refine ⟨C₀ * (CS + 2 * CL), max (max T₀ TL) (max TS TE),
      le_trans hTE3 (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun T hT F is j hF hsupp his his' hj => ?_⟩
    have hT₀ : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTL : TL ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hTS : TS ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have hTE : TE ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hT3 : 3 ≤ T := le_trans hTE3 hTE
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT3
    have hL0 : 0 < Real.log T := by linarith
    have hSC' := hSC T hTS F is j hF hsupp his his' hj
    have hLC' := hLC T hTL F is j hF hsupp his his' hj
    have hK₁ : 0 ≤ CS / Real.log T ^ B' := div_nonneg hCS.le (Real.rpow_nonneg hL0.le _)
    have hK₂ : 0 ≤ CL * Real.log T ^ c := mul_nonneg hCL.le (pow_nonneg hL0.le c)
    have h := h5 T hT₀ (seqA F is j) 7 1 A (CS / Real.log T ^ B') (CL * Real.log T ^ c)
      (DB_seqA hF his his' hj) hA1 hK₁ hK₂ hSC' hLC'
    refine h.trans ?_
    have hE' := hE T hTE
    rw [pow_add, pow_add] at hE'
    have hB' : Real.log T ^ B' = Real.log T ^ (2 * A) * Real.log T ^ c₁ * Real.log T := by
      rw [hB'def, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_natCast, Real.rpow_one]
    have hA2 : Real.log T ^ (-(A / 2))
        = (Real.log T ^ c₁ * Real.log T ^ c * Real.log T ^ 2)⁻¹ := by
      have e : A / 2 = ((c₁ + c + 2 : ℕ) : ℝ) := by
        rw [hAdef]
        push_cast
        ring
      rw [Real.rpow_neg hL0.le, e, Real.rpow_natCast, pow_add, pow_add]
    rw [hB', hA2]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log T ^ (2 * A) := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]
      exact Real.rpow_pos_of_pos hL0 _
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.log T ^ c₁ := ⟨_, rfl⟩
    have hp0 : 0 < p := by
      rw [hp]
      exact pow_pos hL0 _
    obtain ⟨pc, hpc⟩ : ∃ pc : ℝ, pc = Real.log T ^ c := ⟨_, rfl⟩
    have hpc0 : 0 < pc := by
      rw [hpc]
      exact pow_pos hL0 _
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = T ^ (-eps θ) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      exact Real.rpow_nonneg hT0.le _
    rw [← hp, ← hpc, ← hδ] at hE'
    rw [← hx, ← hp, ← hpc, ← hδ]
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
    rw [← hL] at hE' hL0 hL1 ⊢
    have e1 : p * (CS / (x * p * L) * x) = CS / L := by
      field_simp
    have e2 : p * (CL * pc * (p * pc * L ^ 2)⁻¹) = CL / L ^ 2 := by
      field_simp
    have e3 : p * (CL * pc * (δ * L)) = CL * (δ * (p * pc * L ^ 2)) / L := by
      field_simp
    have b2 : CL / L ^ 2 ≤ CL / L :=
      div_le_div_of_nonneg_left hCL.le hL0 (by nlinarith)
    have b3 : CL * (δ * (p * pc * L ^ 2)) / L ≤ CL / L :=
      div_le_div_of_nonneg_right (by nlinarith) hL0.le
    have hCT : 0 ≤ C₀ * T := mul_nonneg hC₀.le hT0.le
    calc C₀ * T * p * (CS / (x * p * L) * x + CL * pc * ((p * pc * L ^ 2)⁻¹ + δ * L))
        = C₀ * T * (p * (CS / (x * p * L) * x) + p * (CL * pc * (p * pc * L ^ 2)⁻¹)
            + p * (CL * pc * (δ * L))) := by ring
      _ = C₀ * T * (CS / L + CL / L ^ 2 + CL * (δ * (p * pc * L ^ 2)) / L) := by
          rw [e1, e2, e3]
      _ ≤ C₀ * T * (CS / L + CL / L + CL / L) :=
          mul_le_mul_of_nonneg_left (by linarith) hCT
      _ = C₀ * (CS + 2 * CL) * T / L := by ring
  obtain ⟨Cp, Tp, hTp3, hp⟩ := key 1 (Or.inl rfl)
  obtain ⟨Cm, Tm, hTm3, hm⟩ := key (-1) (Or.inr rfl)
  refine ⟨max Cp Cm, max Tp Tm, fun T hT F is j s hF hsupp his his' hj hs => ?_⟩
  have hTp : Tp ≤ T := le_trans (le_max_left _ _) hT
  have hTm : Tm ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  rcases hs with rfl | rfl
  · refine (hp T hTp F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le) hL0.le
  · refine (hm T hTm F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le) hL0.le
end BHB.Arith
end
end Src_BHB_Arith_Assembly
section Src_BHB_Arith_Main
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem final_small (C δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, 3 ≤ T ∧ C * T * (1 / Real.log T + 1) ≤ δ * T * Real.log T ^ p := by
  refine ⟨max 3 (Real.exp (max 1 (2 * |C| / δ))), fun T hT => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : max 1 (2 * |C| / δ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact le_trans (le_max_right _ _) hT
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hL
  have hLpos : 0 < Real.log T := by linarith
  have hL2 : 2 * |C| / δ ≤ Real.log T := le_trans (le_max_right _ _) hL
  have hL2' : 2 * |C| ≤ δ * Real.log T := by
    rw [div_le_iff₀ hδ] at hL2
    linarith
  have hpow : Real.log T ≤ Real.log T ^ p := le_self_pow₀ hL1 (by omega)
  have h1 : 1 / Real.log T ≤ 1 := by
    rw [div_le_one hLpos]
    exact hL1
  have h0 : 0 ≤ 1 / Real.log T := (one_div_pos.mpr hLpos).le
  have hC : C ≤ |C| := le_abs_self C
  have habs : 0 ≤ |C| := abs_nonneg C
  refine ⟨hT3, ?_⟩
  calc C * T * (1 / Real.log T + 1) ≤ |C| * T * (1 / Real.log T + 1) := by
        have h2 : 0 ≤ T * (1 / Real.log T + 1) := by positivity
        have := mul_le_mul_of_nonneg_right hC h2
        linarith
    _ ≤ |C| * T * 2 := by
        have h2 : 0 ≤ |C| * T := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) h2
    _ = (2 * |C|) * T := by ring
    _ ≤ (δ * Real.log T) * T := mul_le_mul_of_nonneg_right hL2' hT0.le
    _ ≤ (δ * Real.log T ^ p) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hδ.le) hT0.le
    _ = δ * T * Real.log T ^ p := by ring
end BHB.Arith
open BHB.Arith in
theorem BHB.Lin1_sub_Main1 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖Lin1 w.h θ T - Main1 w.h θ T‖ ≤ δ * T * Real.log T ^ 2 := by
  intro δ hδ
  obtain ⟨C, T₁, hC⟩ := DevSum_seqA_le w hθ hθ'
  obtain ⟨T₂, hT₂⟩ := final_small (2 * C) δ hδ 2 (by norm_num)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hfin⟩ := hT₂ T (le_trans (le_max_right _ _) hT)
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hsupp : SuppLe (T ^ θ) delta := SuppLe_delta (Real.one_le_rpow (by linarith) hθ.le)
  have key : ∀ s ∈ ({1, -1} : Finset ℤ),
      DevSum w.h θ T (seqA delta [0] 1) s + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s
        ≤ C * T / Real.log T + Real.log T * (C * T / Real.log T) := by
    intro s hs
    have hs' : s = 1 ∨ s = -1 := by simpa using hs
    have a := hC T hT1 delta [0] 1 s DB_delta hsupp (by simp) (by simp) le_rfl hs'
    have b := hC T hT1 delta [0] 0 s DB_delta hsupp (by simp) (by simp) (by norm_num) hs'
    exact add_le_add a (mul_le_mul_of_nonneg_left b hL0.le)
  calc ‖Lin1 w.h θ T - Main1 w.h θ T‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA delta [0] 1) s
            + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s) :=
        norm_Lin1_sub_Main1_le w hθ hθ' hT3
    _ ≤ ∑ _s ∈ ({1, -1} : Finset ℤ),
          (C * T / Real.log T + Real.log T * (C * T / Real.log T)) := Finset.sum_le_sum key
    _ = 2 * C * T * (1 / Real.log T + 1) := by
        rw [Finset.sum_const, Finset.card_pair (by norm_num), nsmul_eq_mul]
        field_simp
        ring
    _ ≤ δ * T * Real.log T ^ 2 := hfin
open BHB.Arith in
theorem BHB.PrimeLin_sub_MainP (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖PrimeLin w.h θ T - MainP w.h θ T‖ ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C, T₁, hC⟩ := DevSum_seqA_le w hθ hθ'
  obtain ⟨T₂, hT₂⟩ := final_small (2 * (2 * (3 * C))) δ hδ 3 (by norm_num)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hfin⟩ := hT₂ T (le_trans (le_max_right _ _) hT)
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hb := DB_bT θ hT3
  have hbl := DB_bTlog θ hT3
  have hsb := SuppLe_bT θ T
  have hsbl := SuppLe_bTlog θ T
  have key : ∀ s ∈ ({1, -1} : Finset ℤ),
      DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
        + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
        + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s
        ≤ 3 * (C * T / Real.log T) + Real.log T * (C * T / Real.log T) := by
    intro s hs
    have hs' : s = 1 ∨ s = -1 := by simpa using hs
    have a1 := hC T hT1 (bT θ T) [0, 2] 0 s hb hsb (by simp) (by simp) (by norm_num) hs'
    have a2 := hC T hT1 (bT θ T) [0, 1] 1 s hb hsb (by simp) (by simp) le_rfl hs'
    have a3 := hC T hT1 (bTlog θ T) [0, 1] 0 s hbl hsbl (by simp) (by simp) (by norm_num) hs'
    have a4 := hC T hT1 (bT θ T) [0, 1] 0 s hb hsb (by simp) (by simp) (by norm_num) hs'
    have a4' := mul_le_mul_of_nonneg_left a4 hL0.le
    linarith
  calc ‖PrimeLin w.h θ T - MainP w.h θ T‖
      ≤ 2 * ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
            + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
            + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s) :=
        norm_PrimeLin_sub_MainP_le w hθ hθ' hT3
    _ ≤ 2 * ∑ _s ∈ ({1, -1} : Finset ℤ),
          (3 * (C * T / Real.log T) + Real.log T * (C * T / Real.log T)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) (by norm_num)
    _ = 2 * (2 * (C * T * (3 / Real.log T + 1))) := by
        rw [Finset.sum_const, Finset.card_pair (by norm_num), nsmul_eq_mul]
        field_simp
        ring
    _ ≤ 2 * (2 * (3 * C)) * T * (1 / Real.log T + 1) := by
        have h1 : 1 ≤ Real.log T := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT3
        have h3 : (3 : ℝ) / Real.log T + 1 ≤ 3 * (1 / Real.log T + 1) := by
          have : 0 ≤ 1 / Real.log T := (one_div_pos.mpr hL0).le
          have e : (3 : ℝ) / Real.log T = 3 * (1 / Real.log T) := by ring
          rw [e]; linarith
        have hnn := DevSum_nonneg w.h θ T (seqA (bT θ T) [0, 1] 0) 1
        have a4 := hC T hT1 (bT θ T) [0, 1] 0 1 hb hsb (by simp) (by simp) (by norm_num)
          (Or.inl rfl)
        have hCT' : 0 ≤ C * T := by
          have := le_trans hnn a4
          have h5 := mul_nonneg this hL0.le
          rwa [div_mul_cancel₀ _ hL0.ne'] at h5
        have := mul_le_mul_of_nonneg_left h3 hCT'
        nlinarith [this]
    _ ≤ δ * T * Real.log T ^ 3 := hfin
end
end Src_BHB_Arith_Main
section Src_BHB_Partial
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB
structure Remaining : Prop where
  m1 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ δ * T * Real.log T ^ 2
  m2 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T + (MainP w.h θ T).re - c2 θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3
theorem inputs_of_remaining (hRH : RiemannHypothesis) (R : Remaining) : Inputs where
  cs := fun w _ _ hθ hT => cauchy_schwarz_zeros hRH w hθ hT
  s1red := fun w _ hθ hθ' => S1_reduction hRH w hθ hθ'
  s2red := fun w _ hθ hθ' => S2_reduction hRH w hθ hθ'
  a1 := fun w _ hθ hθ' => Lin1_sub_Main1 w hθ hθ'
  aP := fun w _ hθ hθ' => PrimeLin_sub_MainP w hθ hθ'
  m1 := R.m1
  m2 := R.m2
  weight := fun _ hε => exists_weight hε
end BHB
end
end Src_BHB_Partial
section Src_BHB_MainDefs
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB
def cM (θ : ℝ) : ℝ := 1 / 2 + 17 * θ / 40 + 13 / (36 * θ)
def cP (θ : ℝ) : ℝ := -(1 / 6 - 7 * θ / 12 - 49 * θ ^ 2 / 144 + 17 * θ / 40 + 13 / (48 * θ))
theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ + cP θ = c2 θ := by
  unfold cM cP c2
  field_simp
  ring
theorem m2_of_parts {h : ℝ → ℝ} {κ θ : ℝ} (hθ : θ ≠ 0)
    (hM : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3)
    (hP : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf h θ T + (MainP h θ T).re - c2 θ * κ * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨T₁, h₁⟩ := hM (δ / 2) (by positivity)
  obtain ⟨T₂, h₂⟩ := hP (δ / 2) (by positivity)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have a₁ := h₁ T (le_trans (le_max_left _ _) hT)
  have a₂ := h₂ T (le_trans (le_max_right _ _) hT)
  have e : M2inf h θ T + (MainP h θ T).re - c2 θ * κ * T * Real.log T ^ 3 / (2 * π)
      = (M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π))
        + ((MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)) := by
    rw [← cM_add_cP hθ]; ring
  rw [e]
  calc |(M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π))
        + ((MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π))|
      ≤ |M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π)|
        + |(MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)| := abs_add_le _ _
    _ ≤ δ / 2 * T * Real.log T ^ 3 + δ / 2 * T * Real.log T ^ 3 := add_le_add a₁ a₂
    _ = δ * T * Real.log T ^ 3 := by ring
end BHB
end
end Src_BHB_MainDefs
section Src_BHB_MobiusAux1
open Complex MeasureTheory Filter Topology
noncomputable section
namespace BHB
theorem riesz_denom_ne_zero {s : ℂ} (hs : 0 < s.re) : s * (s + 1) ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact mul_ne_zero h0 h1
theorem norm_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s‖ ≤ ‖s + 1‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, add_zero]
  nlinarith
theorem norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, add_zero, sub_zero]
  nlinarith
theorem sq_add_sq_le_norm_riesz_denom {s : ℂ} (hs : 0 ≤ s.re) :
    s.re ^ 2 + s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
  have h1 : s.re ^ 2 + s.im ^ 2 = ‖s‖ * ‖s‖ := by
    rw [← sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_add_one hs) (norm_nonneg _)
theorem one_add_abs_im_le {s : ℂ} {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ s.re) :
    1 + |s.im| ≤ (1 + σ⁻¹) * ‖s‖ := by
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : σ ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have h3 : 1 ≤ σ⁻¹ * ‖s‖ := by
    rw [← inv_mul_cancel₀ hσ.ne']
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
  nlinarith
theorem norm_inv_riesz_denom_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(1 : ℂ) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖
      ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
  have hprod : c ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
    have := sq_add_sq_le_norm_riesz_denom (s := (c : ℂ) + t * I) (by simp [hc.le])
    simpa using this
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
  have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
    calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
      _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr; exact le_max_right _ _
  rw [norm_div, norm_one]
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (c ^ 2 + t ^ 2) := by
        gcongr
    _ ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
        have h1t : 0 < 1 + t ^ 2 := by positivity
        have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
          nlinarith [sq_nonneg t]
        rw [div_le_iff₀ hpos]
        calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
          _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
          _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring
theorem integrable_rieszIntegrand {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcont : Continuous (fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    apply Continuous.div
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hy0)
    · fun_prop
    · intro t
      exact riesz_denom_ne_zero (by simp [hc])
  refine Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (y ^ c * max 1 (1 / c ^ 2)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 := norm_inv_riesz_denom_le hc t
  have h2 : ‖(y : ℂ) ^ ((c : ℂ) + t * I)‖ = y ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  have h3 : (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (y : ℂ) ^ ((c : ℂ) + t * I) * (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    ring
  rw [h3, norm_mul, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)
theorem riesz_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = ((max (1 - y⁻¹) 0 : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun u => (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u
    - (Set.Ioc (0:ℝ) 1).indicator (fun t : ℝ => (t:ℂ) ^ (1:ℂ)) u with hg
  have hM : ∀ s : ℂ, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 := hasMellin_one_Ioc hs
    have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have h3 := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at h3
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have e : 1 / (s * (s + 1)) = 1 / s - 1 / (s + 1) := by
      field_simp
      ring
    rw [e]
    exact h3
  have hgx : ∀ u : ℝ, 0 < u → g u = ((max (1 - u) 0 : ℝ) : ℂ) := by
    intro u hu
    by_cases h1 : u ≤ 1
    · simp [hg, Set.indicator, Set.mem_Ioc, hu, h1]
    · have h1' : 1 - u ≤ 0 := by linarith [not_le.mp h1]
      simp [hg, Set.indicator, Set.mem_Ioc, hu, h1, max_eq_right h1']
  have hpos : 0 < y⁻¹ := inv_pos.mpr hy
  have hcont : ContinuousAt g y⁻¹ := by
    have h : g =ᶠ[nhds y⁻¹] fun u => ((max (1 - u) 0 : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hpos] with u hu using hgx u hu
    exact ContinuousAt.congr (by fun_prop) h.symm
  have hVI : Complex.VerticalIntegrable (mellin g) c := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin g ((c : ℂ) + t * I))
        = fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      funext t
      exact (hM _ (by simp [hc])).2
    rw [hfun]
    have hcont : Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      apply Continuous.div continuous_const (by fun_prop)
      intro t
      exact riesz_denom_ne_zero (by simp [hc])
    exact Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => norm_inv_riesz_denom_le hc t)
  have key := mellinInv_mellin_eq c g hpos (hM c (by simpa using hc)).1 hVI hcont
  rw [hgx _ hpos] at key
  rw [← key, mellinInv]
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · congr 1
    funext t
    rw [(hM _ (by simp [hc])).2, smul_eq_mul]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e : ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) = (y : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _
        (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne), Complex.cpow_neg,
        inv_inv]
    rw [e]
    ring
theorem riesz_sum_eq_integral {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c) (ha : LSeriesSummable a c)
    {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x)
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
          (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
  set P : ℝ → ℂ := fun t =>
    (x : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) with hP
  have hPint : Integrable P := integrable_rieszIntegrand hc hx
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((c : ℂ) + t * I) n * P t with hF
  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, F n t = a n *
      ((((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    intro n hn t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hxn : (0 : ℝ) ≤ x / n := (div_pos hx hn0).le
    have e1 : (x : ℂ) ^ ((c : ℂ) + t * I)
        = (((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I) * ((n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hxn hn0.le]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hncpow : ((n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact absurd h.1 (by exact_mod_cast hn0.ne')
    simp only [hF, hP, LSeries.term_of_ne_zero hn]
    rw [e1]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    rw [hcast] at hncpow ⊢
    field_simp
  have hFint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by
        funext t
        simp [hF]
      rw [this]
      exact integrable_zero _ _ _
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have := (integrable_rieszIntegrand hc (div_pos hx hn0)).const_mul (a n)
      exact this.congr (Eventually.of_forall fun t => (hFeq n hn t).symm)
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term a c n‖ * ‖P t‖ := by
    intro n t
    simp only [hF, norm_mul, LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    have h1 : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖)
        = fun n : ℕ => ‖LSeries.term a c n‖ * ∫ t : ℝ, ‖P t‖ := by
      funext n
      simp only [hnorm]
      rw [integral_const_mul]
    rw [h1]
    exact (ha.norm).mul_right _
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsum
  have hR : (∫ t : ℝ, ∑' n : ℕ, F n t)
      = ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
          (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    congr 1
    funext t
    simp only [hF]
    rw [tsum_mul_right, hP, LSeries]
    ring
  have hL : ∀ n : ℕ, (∫ t : ℝ, F n t)
      = if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by
        funext t
        simp [hF]
      simp [this]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hy : 0 < x / n := div_pos hx hn0
      have hk := riesz_kernel hc hy
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have hint : (∫ t : ℝ, F n t) = a n * ((2 * Real.pi : ℂ) * ((max (1 - (x / n)⁻¹) 0 : ℝ) : ℂ)) := by
        rw [← hk]
        have : (fun t : ℝ => F n t) = fun t : ℝ => a n *
            ((((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I)
              / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := funext (hFeq n hn)
        rw [this, integral_const_mul, ← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel hpi,
          one_mul]
      rw [hint]
      have hinv : (x / n)⁻¹ = n / x := by rw [inv_div]
      rw [hinv]
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [if_pos hmem]
        have hnx : (n : ℝ) ≤ x := by
          have := (Finset.mem_Icc.mp hmem).2
          exact (Nat.le_floor_iff hx.le).mp this
        have : (0 : ℝ) ≤ 1 - n / x := by
          rw [sub_nonneg, div_le_one hx]
          exact hnx
        rw [max_eq_left this]
        push_cast
        ring
      · rw [if_neg hmem]
        have hnx : x < (n : ℝ) := by
          by_contra hcon
          rw [not_lt] at hcon
          exact hmem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, (Nat.le_floor_iff hx.le).mpr hcon⟩)
        have : 1 - (n : ℝ) / x ≤ 0 := by
          rw [sub_nonpos, one_le_div hx]
          exact hnx.le
        rw [max_eq_right this]
        simp
  have hHS' : HasSum (fun n : ℕ => ∫ t : ℝ, F n t)
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x))) := by
    have : (fun n : ℕ => ∫ t : ℝ, F n t) = fun n : ℕ =>
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0 :=
      funext hL
    rw [this]
    have h1 : HasSum (fun n : ℕ =>
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0)
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
    convert h1 using 1
    exact Finset.sum_congr rfl (fun n hn => (if_pos hn).symm)
  have huniq := hHS.unique hHS'
  rw [hR] at huniq
  rw [huniq, ← Finset.mul_sum]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  field_simp
theorem integrable_of_strip_bound {Φ : ℂ → ℂ} {σ₀ c σ : ℝ} (hσ : σ ∈ Set.Icc σ₀ c)
    (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c}) {B r : ℝ} (hr : 1 < r)
    (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-r)) :
    Integrable (fun t : ℝ => Φ ((σ : ℂ) + t * I)) := by
  have hcont' : Continuous (fun t : ℝ => Φ ((σ : ℂ) + t * I)) := by
    apply hcont.comp_continuous (by fun_prop)
    intro t
    simpa using hσ
  have hint : Integrable (fun t : ℝ => B * (1 + ‖t‖) ^ (-r)) :=
    (integrable_one_add_norm (by simpa using hr)).const_mul B
  refine hint.mono' hcont'.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have := hB ((σ : ℂ) + t * I) (by simpa using hσ.1) (by simpa using hσ.2)
  simpa using this
theorem vertical_integral_shift {Φ : ℂ → ℂ} {σ₀ c : ℝ} (hσc : σ₀ ≤ c) {S : Set ℂ}
    (hS : S.Countable) (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c})
    (hdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Φ s)
    {B r : ℝ} (hr : 1 < r)
    (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-r)) :
    ∫ t : ℝ, Φ ((c : ℂ) + t * I) = ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I) := by
  have hint_c := integrable_of_strip_bound (σ := c) ⟨hσc, le_rfl⟩ hcont hr hB
  have hint_0 := integrable_of_strip_bound (σ := σ₀) ⟨le_rfl, hσc⟩ hcont hr hB
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
        - (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I))
        - I • (∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) = 0 := by
    intro T hT
    have hTT : -T ≤ T := by linarith
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Φ
      (⟨σ₀, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) S hS ?_ ?_
    · simpa using this
    · apply hcont.mono
      intro s hs
      rw [Complex.mem_reProdIm] at hs
      have h1 := hs.1
      simp only [Set.uIcc_of_le hσc, Set.mem_Icc] at h1
      exact h1
    · intro s hs
      have h1 := hs.1
      rw [Complex.mem_reProdIm] at h1
      simp only [min_eq_left hσc, max_eq_right hσc, Set.mem_Ioo] at h1
      exact hdiff s h1.1.1 h1.1.2 hs.2
  have hbound : ∀ T : ℝ, ‖∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I)‖
      ≤ B * (1 + |T|) ^ (-r) * |c - σ₀| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hσc] at hu
    have := hB ((u : ℂ) + ((T : ℝ) : ℂ) * I) (by simpa using hu.1.le) (by simpa using hu.2)
    simpa using this
  have hto0 : Tendsto (fun T : ℝ => B * (1 + |T|) ^ (-r) * |c - σ₀|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < r)).comp h1
    have h3 := (h2.const_mul B).mul_const |c - σ₀|
    simpa using h3
  have hH2 : Tendsto (fun T : ℝ => ∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := squeeze_zero_norm hbound hto0
  have hH1 : Tendsto (fun T : ℝ => ∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hto0
    have := hbound (-T)
    simpa using this
  have hV_c : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, Φ ((c : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot tendsto_id
  have hV_0 : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, Φ ((σ₀ : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hint_0 tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hH1.sub hH2).add (hV_c.const_smul I)).sub (hV_0.const_smul I)
  have hzero : Tendsto (fun T : ℝ =>
      (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
        - (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I))
        - I • (∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using (hrect T hT).symm
  have huniq := tendsto_nhds_unique hlim hzero
  have hI : I • ((∫ y : ℝ, Φ ((c : ℂ) + y * I)) - ∫ y : ℝ, Φ ((σ₀ : ℂ) + y * I)) = 0 := by
    rw [smul_sub]
    simpa using huniq
  rw [smul_eq_mul, mul_eq_zero] at hI
  rcases hI with hI | hI
  · exact absurd hI Complex.I_ne_zero
  · exact sub_eq_zero.mp hI
def rieszConst : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ)
theorem rieszConst_nonneg : 0 ≤ rieszConst := by
  unfold rieszConst
  have : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ) :=
    integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  positivity
theorem riesz_sum_bound {a : ℕ → ℂ} {σ₀ c : ℝ} (hσc : σ₀ ≤ c) (hc : 0 < c)
    (ha : LSeriesSummable a c) {Ψ : ℂ → ℂ} {S : Set ℂ} (hS : S.Countable)
    (hcont : ContinuousOn Ψ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c})
    (hdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Ψ s)
    (hΨ : ∀ t : ℝ, Ψ ((c : ℂ) + t * I)
      = LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Ψ s‖ ≤ B * (1 + |s.im|) ^ (-(4 / 3) : ℝ))
    {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x)‖ ≤ rieszConst * B * x ^ σ₀ := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  set Φ : ℂ → ℂ := fun s => (x : ℂ) ^ s * Ψ s with hΦ
  have hΦcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c} := by
    apply ContinuousOn.mul _ hcont
    exact (Continuous.const_cpow continuous_id (Or.inl hxc)).continuousOn
  have hΦdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Φ s := by
    intro s h1 h2 h3
    exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hxc)).mul (hdiff s h1 h2 h3)
  have hΦnorm : ∀ s : ℂ, ‖Φ s‖ = x ^ s.re * ‖Ψ s‖ := by
    intro s
    rw [hΦ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hΦB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c →
      ‖Φ s‖ ≤ (x ^ c * B) * (1 + |s.im|) ^ (-(4 / 3) : ℝ) := by
    intro s h1 h2
    rw [hΦnorm, mul_assoc]
    have hb := hB s h1 h2
    have hb0 : 0 ≤ B * (1 + |s.im|) ^ (-(4 / 3) : ℝ) := (norm_nonneg _).trans hb
    calc x ^ s.re * ‖Ψ s‖ ≤ x ^ s.re * (B * (1 + |s.im|) ^ (-(4 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
      _ ≤ x ^ c * (B * (1 + |s.im|) ^ (-(4 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx h2) hb0
  have hshift := vertical_integral_shift hσc hS hΦcont hΦdiff (by norm_num : (1 : ℝ) < 4 / 3) hΦB
  have hformula := riesz_sum_eq_integral hc ha hx0
  have hint_eq : (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
      (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))))
      = ∫ t : ℝ, Φ ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hΦ]
    simp only
    rw [hΨ t]
  rw [hformula, hint_eq, hshift]
  have hg : Integrable (fun t : ℝ => (x ^ σ₀ * B) * (1 + |t|) ^ (-(4 / 3) : ℝ)) := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 4 / 3) (by norm_num)).const_mul
      (x ^ σ₀ * B)
    simpa using this
  have hle : ‖∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)‖
      ≤ ∫ t : ℝ, (x ^ σ₀ * B) * (1 + |t|) ^ (-(4 / 3) : ℝ) := by
    apply norm_integral_le_of_norm_le hg
    refine Eventually.of_forall fun t => ?_
    rw [hΦnorm, mul_assoc]
    have hb := hB ((σ₀ : ℂ) + t * I) (by simp) (by simpa using hσc)
    have : ((σ₀ : ℂ) + t * I).re = σ₀ := by simp
    rw [this]
    have him : ((σ₀ : ℂ) + t * I).im = t := by simp
    rw [him] at hb
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
  rw [integral_const_mul] at hle
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv]
    congr 1
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)‖
      ≤ (2 * Real.pi)⁻¹ * (x ^ σ₀ * B * ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = rieszConst * B * x ^ σ₀ := by
        unfold rieszConst
        ring
end BHB
end
end Src_BHB_MobiusAux1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
