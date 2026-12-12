/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part44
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
  have hq : QuasiMeasurePreserving (restrictLin S) (volume : Measure (Fin r → ℝ))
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
