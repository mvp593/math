/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshWidthBudget

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Filter
open scoped Classical
open private sh N Bank scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private endpoints eps commonOpsAt chargedPartialOps from AdaptiveWalshChargedRectangleExecution
open private axes_split from AdaptiveWalshChargedPlans
open private p queries_eq axes_eq from AdaptiveWalshSharedPencil
open private arity_ge from AdaptiveWalshGeneratedReachedProjection
open private walshPackFraction from AdaptiveWalshRectangleCoefficientWords
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts
open private M B from AdaptiveWalshChargedRectangleExecution

set_option maxHeartbeats 2000000

noncomputable section

/-- The charged prefix of the generated film, with exactly the emitted words. -/
def generatedChargedWords (k : ℕ) : List (ChargedWord k) :=
  (walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
    (walshHalfLabels k)).map fun r => (r, walshRectangleAtCoefficientWord k (.inl r))

theorem generatedChargedWords_prefix (k : ℕ) :
    (generatedChargedWords k).map chargedWordDescriptor <+: walshRectangleDescriptorFilm k := by
  simp [generatedChargedWords, chargedWordDescriptor, walshRectangleDescriptorFilm,
    walshRectangleSchedule, List.map_map, Function.comp_def]

private theorem padding_card {k : ℕ} (hk : 2 ≤ k)
    (fit : (Nat.log 2 k + 1) * W k ≤ k/2)
    (mask : Finset (Fin k)) (j : Fin (agenda mask).length) : N mask j ≤ 2^(2*k) := by
  have hc : mask.card ≤ k := by simpa using Finset.card_le_univ mask
  have hd : WalshPadding.depth (A k) mask.card ≤ Nat.log 2 k :=
    Nat.log_mono (by decide) (arity_ge k) (by omega)
  have hmul : W k * WalshPadding.depth (A k) mask.card ≤ k/2 := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (by omega : WalshPadding.depth (A k) mask.card ≤ Nat.log 2 k + 1)).trans fit
  have hp : W k ^ WalshPadding.depth (A k) mask.card ≤ 2^(k/2) := by
    calc
      _ ≤ (2 ^ W k) ^ WalshPadding.depth (A k) mask.card :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hmul
  have hpad := WalshPadding.paddedRows_lt (q := 2^(k-mask.card))
    (J := WalshPadding.depth (A k) mask.card) (walshBatchWidth_pos k)
  change count (A k) ((agenda mask).get j) ≤ _
  rw [(geometry mask j).2.1]
  have hh : (2^(k-mask.card) + W k ^ WalshPadding.depth (A k) mask.card) * 2^mask.card ≤
      2^k + 2^(k/2+mask.card) := by
    rw [Nat.add_mul, ← pow_add, show k-mask.card+mask.card = k by omega, pow_add 2 (k/2)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _
  refine (Nat.mul_le_mul_right _ hpad.le).trans (hh.trans ?_)
  have h₁ : (2 : ℕ)^k ≤ 2^(2*k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (2 : ℕ)^(k/2+mask.card) ≤ 2^(2*k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(2*k-1) + 2^(2*k-1) := Nat.add_le_add h₁ h₂
    _ = _ := by rw [← Nat.mul_two, ← pow_succ]; congr 1; omega

private theorem endpoint_count {k : ℕ} (d : ChargedWord k) : (endpoints d.1).length ≤ W k := by
  have h := Finset.card_le_univ (chargedEndpoint d.1).toFinset
  rw [Fintype.card_congr (label k), Fintype.card_fin] at h
  exact (by simpa [endpoints] using h : (endpoints d.1).length ≤
    (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)).trans
    (Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity))

private theorem word_count (k : ℕ) : (generatedChargedWords k).length ≤ W k ^ 2 := by
  rw [generatedChargedWords, List.length_map]
  apply (walshChargedRectangles_length_le ..).trans
  have hb : 2 ≤ (2 : ℕ)^walshAlphabetExponent k := by
    apply (show 2 ≤ (2 : ℕ)^1 by decide).trans
    exact Nat.pow_le_pow_right (by decide) (by rw [walshAlphabetExponent]; exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _))
  have hl : 2^(2*walshHalfLabels k) ≤ W k :=
    (Nat.pow_le_pow_left hb _).trans (Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity))
  have hr : (2 ^ walshAlphabetExponent k) ^ walshHalfLabels k ≤ W k :=
    (Nat.pow_le_pow_right (by positivity) (by omega : walshHalfLabels k ≤ 2*walshHalfLabels k)).trans
      (Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity))
  simpa only [pow_two] using Nat.mul_le_mul hl hr

private theorem shift_count (k : ℕ) : walshShiftCount k ≤ W k :=
  Nat.le_mul_of_pos_right _ (by positivity)

private theorem query_count (k : ℕ) : walshQueryCount k ≤ walshShiftCount k := by
  refine (show walshQueryCount k ≤ walshQueryCount k ^ 6 from ?_).trans ?_
  · simpa only [pow_one] using Nat.pow_le_pow_right (by unfold walshQueryCount; positivity : 0 < walshQueryCount k)
      (by decide : 1 ≤ 6)
  apply (walshQueryCount_pow_six_le k).trans
  unfold walshShiftCount
  exact Nat.pow_le_pow_left (by rw [walshShiftDegree, walshQueryCount_clog]; exact (show (2:ℕ)^1 ≤ 2^(walshQueryExponent k+1) from Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 _))) _

private theorem visit_count (k : ℕ) : (scheduledChargedEntries k).length ≤ W k ^ 2 := by
  have he : (scheduledChargedEntries k).length = (p k+1) * walshShiftCount k := by
    simp [scheduledChargedEntries, List.length_flatMap, List.sum_replicate, Nat.mul_comm]
  rw [he, queries_eq, pow_two]
  exact Nat.mul_le_mul ((query_count k).trans (shift_count k)) (shift_count k)

private theorem coefficient_mag {k : ℕ} (d : ChargedWord k) (hd : d ∈ generatedChargedWords k) :
    |(hermiteFractionValue d.2 : ℝ)| ≤ (2 : ℝ)^walshRectangleWordWidth (walshHalfLabels k) := by
  obtain ⟨r, _, eq⟩ := List.mem_map.mp hd
  subst d
  let q := walshRectangleAtCoefficientWord k (.inl r)
  have hq : hermiteFractionValid q := (walshRectangleAtCoefficientWord_spec k (.inl r)).2
  have hden : (1 : ℝ) ≤ Bits.value q.2 := by exact_mod_cast hq
  have hlen : q.1.2.length = walshRectangleWordWidth (walshHalfLabels k) := by
    change (walshChargedCoefficientWord _ r.1).1.2.length = _
    simp [walshChargedCoefficientWord, walshPackFraction, OAI.Computability.IntegerMultiplication.Bits.phrase_length]
  change |(hermiteFractionValue q : ℝ)| ≤ _
  simp only [hermiteFractionValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Bits.value q.2)]
  have hnum : |(Grid.whole q.1 : ℝ)| ≤ (2 : ℝ)^walshRectangleWordWidth (walshHalfLabels k) := by
    rw [← Int.cast_abs, Grid.abs_whole, Int.cast_natCast, ← hlen]
    exact_mod_cast (Bits.value_lt q.1.2).le
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < Bits.value q.2)).mpr
  exact hnum.trans (le_mul_of_one_le_right (by positivity) hden)


private theorem width_le (k : ℕ) : walshRectangleWordWidth (walshHalfLabels k) ≤ W k := by
  let m := walshHalfLabels k
  have hm : m + 1 ≤ walshQueryCount k := by
    have h₁ := (walshHalfLabels_bounds k).1
    have h₂ := Nat.lt_two_pow_self (n := walshQueryExponent k)
    dsimp [m, walshQueryCount]
    omega
  have hq : 2 ≤ walshQueryCount k := by unfold walshQueryCount; have := Nat.two_pow_pos (walshQueryExponent k); omega
  have hclog : Nat.clog 2 (4*m+1) ≤ 4*m+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 16*(m+1)^2 := by
      have h := Nat.mul_le_mul_right m hclog
      change Nat.clog 2 (4*m+1)*m+1 ≤ _
      nlinarith only [h]
    _ ≤ walshQueryCount k ^ 6 := by
      simpa only [← pow_add] using Nat.mul_le_mul (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_left hm 2)
    _ ≤ walshShiftCount k := by
      apply (walshQueryCount_pow_six_le k).trans
      unfold walshShiftCount
      exact Nat.pow_le_pow_left (by rw [walshShiftDegree, walshQueryCount_clog]; exact (show (2:ℕ)^1 ≤ 2^(walshQueryExponent k+1) from Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 _))) _
    _ ≤ W k := shift_count k

private theorem weight_append {a : ℕ} (l r : List (SourceOp a)) :
    chargedSpineWeight (l ++ r) = chargedSpineWeight l + chargedSpineWeight r := by
  induction l with
  | nil => simp [chargedSpineWeight]
  | cons op l ih => cases op <;> simp [chargedSpineWeight, ih] <;> omega

private theorem weight_xors {a : ℕ} (l : List (Fin a × Fin a)) :
    chargedSpineWeight (l.map SourceOp.xor) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem weight_children {a : ℕ} (l : List (Fin a)) :
    chargedSpineWeight (l.map SourceOp.child) = 7*l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [chargedSpineWeight, ih]; omega

private theorem weight_cast {a b : ℕ} (h : a = b) (l : List (SourceOp a)) :
    chargedSpineWeight (l.map (fun op => cast (congrArg SourceOp h) op)) = chargedSpineWeight l := by
  subst b
  simp

private theorem weight_partial {a n r : ℕ} (e : a = n+r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) :
    chargedSpineWeight (chargedPartialOps e out inp) = 7*n := by
  subst a
  simp [chargedPartialOps, weight_append, weight_xors, -List.map_map, weight_children]

set_option backward.isDefEq.respectTransparency false in
private theorem weight_bound (k : ℕ) : chargedSpineWeight (commonOpsAt k) ≤ 32 * W k := by
  rw [commonOpsAt, weight_cast (axes_eq k)]
  rw [chargedCommonOps]
  erw [weight_append, weight_append, weight_partial]
  simp only [chargedSpineWeight]
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hm : 1 ≤ m := le_max_left ..
  have hbase : 2 ≤ (2:ℕ)^b := by
    have : 1 ≤ b := by dsimp [b]; rw [walshAlphabetExponent]; exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _)
    exact (show 2 ^ 1 ≤ 2 ^ b from Nat.pow_le_pow_right (by decide) this)
  have hprod : 2*m*2^b ≤ W k := calc
    _ ≤ (2^b)^(2*m-1)*2^b := by
      apply Nat.mul_le_mul_right
      have h : 2*m ≤ 2^(2*m-1) := by
        have := Nat.lt_two_pow_self (n := 2*m-1)
        omega
      exact h.trans (Nat.pow_le_pow_left hbase _)
    _ = (2^b)^(2*m) := by rw [← pow_succ]; congr 1; omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  have hw : 4 ≤ W k := by
    have h : 2*m ≥ 2 := by omega
    exact (show 4 ≤ 2*m*2^b from Nat.mul_le_mul h hbase).trans hprod
  change 0 + 1 + (7 * ((1 + 2*m*2^b) + (1 + 2*m*2^b)) + (0 + 1)) ≤ _
  omega


private theorem nat_fences {k : ℕ} (hk : 10 ≤ k)
    (fit : (Nat.log 2 k + 1) * W k ^ 2 ≤ k/2) :
    W k ≤ k/2 ∧ W k ^ 2 ≤ 2^k ∧ 32 * W k ≤ 2^k := by
  have hb : W k ^ 2 ≤ k/2 := by
    exact (show W k ^ 2 ≤ (Nat.log 2 k + 1) * W k ^ 2 by
      simpa using Nat.mul_le_mul_right (W k ^ 2) (Nat.succ_pos (Nat.log 2 k))).trans fit
  have hw : W k ≤ k/2 := by
    have := walshBatchWidth_pos k
    exact (show W k ≤ W k ^ 2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ this).trans hb
  have hp : W k ≤ 2^(k-5) := by
    exact hw.trans ((show k/2 ≤ k-5 by omega).trans Nat.lt_two_pow_self.le)
  refine ⟨hw, hb.trans ((Nat.div_le_self ..).trans Nat.lt_two_pow_self.le), ?_⟩
  calc
    _ ≤ 2^5 * 2^(k-5) := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- One cutoff for the emitted charged prefix, over every generated agenda bank.
The fence is per record, and the returned error is the *increment* over the
initial accumulator discrepancy. No free descriptor or Horner step is used. -/
theorem generatedChargedFold_precision :
    ∃ cutoff : ℕ, ∀ (k : ℕ), cutoff ≤ k →
      ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
        (hs : (sh mask j).level = 1) {I : Type}
        (src total next : Bank (I := I) mask j) (i : I)
        (traj : ScheduledDescriptorTrajectory mask j hs src
          ((generatedChargedWords k).map chargedWordDescriptor) total next)
        (acc : Fin (N mask j) → ℂ) (D : ℝ),
        (∀ z, ‖value k (src i z)‖ ≤ (2 : ℝ)^(14*k)) →
        (∀ z, ‖value k (total i z)‖ ≤ (2 : ℝ)^(22*k)) →
        (∀ z, ‖value k (total i z) - acc z‖ ≤ D) →
        (∀ z, ‖value k (next i z)‖ ≤ 2 * (2 : ℝ)^(23*k)) ∧
        (∀ z, ‖value k (next i z) -
          (generatedChargedWords k).foldl (chargedWordExact mask j hs (src i)) acc z‖ ≤
            D + 1/(2 : ℝ)^(62*k)) := by
  obtain ⟨cutoff, hcut⟩ := eventually_atTop.mp (walshBatchWidth_pow_fits 2)
  refine ⟨max cutoff 10, ?_⟩
  intro k hk mask j hs I src total next i traj acc D hsrc hinit herr
  have hk10 : 10 ≤ k := (le_max_right _ _).trans hk
  have hfit := hcut k ((le_max_left _ _).trans hk)
  obtain ⟨hw, hw2, hw32⟩ := nat_fences (by omega) hfit
  have hp := padding_card (show 2 ≤ k by omega)
    ((Nat.mul_le_mul_left _ (by exact (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (walshBatchWidth_pos k)))).trans hfit) mask j
  let t : ℝ := 2^k
  have ht : 2 ≤ t := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k by omega)
    simpa [t] using h
  have ht0 : 0 ≤ t := by linarith
  have hpw (a : ℕ) : t^a = (2:ℝ)^(a*k) := by dsimp [t]; rw [← pow_mul, Nat.mul_comm]
  let E : ℝ := eps k
  have he0 : 0 ≤ E := by dsimp [E]; positivity
  have he1 : E ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hsqrt : Real.sqrt (N mask j) ≤ t := by
    apply (Real.sqrt_le_iff).2
    refine ⟨ht0, ?_⟩
    rw [hpw]
    exact_mod_cast hp
  have vf : ((scheduledChargedEntries k).length : ℝ) ≤ t := by
    dsimp [t]
    exact_mod_cast (visit_count k).trans hw2
  have df : ((generatedChargedWords k).length : ℝ) ≤ t := by
    dsimp [t]
    exact_mod_cast (word_count k).trans hw2
  have cf : (chargedSpineWeight (commonOpsAt k) : ℝ) ≤ t := by
    dsimp [t]
    exact_mod_cast (weight_bound k).trans hw32
  have fault : chargedCommonFault mask j ≤ t^2 * E := by
    unfold chargedCommonFault
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul cf hsqrt (Real.sqrt_nonneg _) ht0) he0
  have lf (d : ChargedWord k) : ((endpoints d.1).length : ℝ) ≤ t := by
    dsimp [t]
    have hl : W k ≤ W k ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (walshBatchWidth_pos k)
    exact_mod_cast (endpoint_count d).trans (hl.trans hw2)
  have qf (d : ChargedWord k) (hd : d ∈ generatedChargedWords k) :
      |(hermiteFractionValue d.2 : ℝ)| / 2 ≤ t := by
    apply (div_le_self (abs_nonneg _) (by norm_num)).trans
    exact (coefficient_mag d hd).trans (pow_le_pow_right₀ (by norm_num) ((width_le k).trans (hw.trans (Nat.div_le_self ..))))
  have gather (d : ChargedWord k) : chargedWordGather (t^14) d ≤ t^16 := by
    unfold chargedWordGather
    change _ * _ + _ * E ≤ _
    calc
      _ ≤ t*t^14 + t*1 := add_le_add (mul_le_mul_of_nonneg_right (lf d) (by positivity))
        (mul_le_mul (lf d) he1 he0 ht0)
      _ ≤ t^16 := by nlinarith [show 2*t^15 ≤ t^16 by rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^15 by positivity)],
        show t ≤ t^15 by simpa using pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 1 ≤ 15 by decide)]
  have common (d : ChargedWord k) : Real.sqrt (N mask j) * chargedWordGather (t^14) d + chargedCommonFault mask j ≤ t^18 := by
    calc
      _ ≤ t*t^16 + t^2*1 := add_le_add (mul_le_mul hsqrt (gather d) (by unfold chargedWordGather; positivity) ht0)
        (fault.trans (mul_le_mul_of_nonneg_left he1 (by positivity)))
      _ ≤ t^18 := by
        have h := pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 2 ≤ 17 by decide)
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^17 by positivity)]
  have size (d : ChargedWord k) (hd : d ∈ generatedChargedWords k) : chargedWordSize mask j (t^14) d ≤ t^22 := by
    dsimp only [chargedWordSize]
    calc
      _ ≤ t*((t*t)*t^18+t*1) := by
        gcongr <;> first | exact vf | exact lf d | exact qf d hd | exact common d | exact he1 |
          (unfold chargedWordGather chargedCommonFault; positivity)
      _ ≤ t^22 := by
        have h := pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 2 ≤ 21 by decide)
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^21 by positivity)]
  have error (d : ChargedWord k) (hd : d ∈ generatedChargedWords k) : chargedWordError mask j d ≤ t^7*E := by
    have small : Real.sqrt (N mask j) * ((endpoints d.1).length * E) + chargedCommonFault mask j ≤ t^3*E := by
      calc
        _ ≤ t*(t*E)+t^2*E := by gcongr; exact lf d
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^2*E by positivity)]
    dsimp only [chargedWordError]
    calc
      _ ≤ t*((t*t)*(t^3*E)+t*E) := by
        gcongr <;> first | exact vf | exact lf d | exact qf d hd | exact small |
          (unfold chargedCommonFault; positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 2 ≤ 6 by decide)) he0
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^6*E by positivity)]
  have sumBound (f : ChargedWord k → ℝ) (B : ℝ) (hB : 0 ≤ B)
      (h : ∀ d ∈ generatedChargedWords k, f d ≤ B) :
      ((generatedChargedWords k).map f).sum ≤ t*B := by
    refine (List.sum_le_length_nsmul _ B ?_).trans ?_
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
      exact h d hd
    · rw [List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right df hB
  have aggSize : t^22 + ((generatedChargedWords k).map (chargedWordSize mask j (t^14))).sum ≤ 2*t^23 := by
    have h := sumBound _ _ (by positivity) size
    nlinarith [pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 22 ≤ 23 by decide)]
  have aggFit : 2*t^23 ≤ t^24 := by
    rw [show (24:ℕ) = 23+1 by decide, pow_succ]
    exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have aggError : ((generatedChargedWords k).map (chargedWordError mask j)).sum ≤ 1/(2:ℝ)^(62*k) := by
    refine (sumBound _ _ (by positivity) error).trans ?_
    rw [← mul_assoc, ← pow_succ', hpw]
    change (2:ℝ)^(8*k) * (1/2^(70*k)) ≤ _
    rw [show 70*k = 8*k+62*k by omega, pow_add]
    have hp : (2:ℝ)^(8*k) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have prefixFit (d : ChargedWord k) :
      8 * (Real.sqrt (N mask j) * chargedWordGather (t^14) d + chargedCommonFault mask j) + 6*eps k ≤ (2:ℝ)^(24*k) := by
    have h : t^18 ≤ (2:ℝ)^(20*k) := by rw [hpw]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (1:ℝ) ≤ 2^(20*k) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 16 * (2:ℝ)^(20*k) := by linarith [h, common d, he1]
      _ = (2:ℝ)^(20*k+4) := by rw [pow_add]; norm_num [mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sz, er⟩ := scheduledChargedDescriptorTrajectory_bounds mask j hs _ src total next
    traj i acc (t^14) (t^22) D (by positivity)
    (by simpa only [hpw] using hsrc) (by simpa only [hpw] using hinit) herr
    (fun d _ => (gather d).trans (by rw [hpw]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
    (fun d _ => prefixFit d) (by simpa only [hpw 24] using aggSize.trans aggFit)
  exact ⟨fun z => (sz z).trans (by simpa only [hpw 23] using aggSize),
    fun z => (er z).trans (add_le_add_right aggError D)⟩

#print axioms generatedChargedWords_prefix
#print axioms generatedChargedFold_precision

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
