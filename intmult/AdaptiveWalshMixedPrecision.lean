/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedPrecision

namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Filter
open scoped Classical
open private sh N Bank Descriptor from AdaptiveWalshScheduledDescriptorFilm
open private freeEndFault freeEps freeMass freeVector from AdaptiveWalshFreeRectangleExecution
open private p queries_eq from AdaptiveWalshSharedPencil

noncomputable section
set_option maxHeartbeats 2000000
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

abbrev FreeWord (k : ℕ) := FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k) × HermiteFraction

def freeWordDescriptor (d : FreeWord k) : Descriptor k := (.inr d.1, d.2)

def generatedFreeWords (k : ℕ) : List (FreeWord k) :=
  (walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map
    fun f => (f, walshRectangleAtCoefficientWord k (.inr f))

theorem generatedDescriptor_split (k : ℕ) :
    walshRectangleDescriptorFilm k = (generatedChargedWords k).map chargedWordDescriptor ++
      (generatedFreeWords k).map freeWordDescriptor := by
  simp [walshRectangleDescriptorFilm, walshRectangleSchedule, generatedChargedWords,
    generatedFreeWords, chargedWordDescriptor, freeWordDescriptor, List.map_map, Function.comp_def]

theorem ScheduledDescriptorTrajectory.append_inv {hs : (sh mask j).level = 1}
    {src a c : Bank (I := I) mask j} {ds es : List (Descriptor k)}
    (h : ScheduledDescriptorTrajectory mask j hs src (ds ++ es) a c) :
    ∃ b, ScheduledDescriptorTrajectory mask j hs src ds a b ∧
      ScheduledDescriptorTrajectory mask j hs src es b c := by
  induction ds generalizing a with
  | nil => exact ⟨a, .nil a, h⟩
  | cons d ds ih =>
    cases h with
    | cons hd ht =>
      obtain ⟨b, h₁, h₂⟩ := ih ht
      exact ⟨b, .cons hd h₁, h₂⟩

private abbrev middleCount (d : FreeWord k) : ℝ :=
  ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).length : ℝ)
private abbrev sourceFault (d : FreeWord k) := freeEndFault mask j false d.1 (scheduledFreeRoles k)
private abbrev targetFault (d : FreeWord k) := freeEndFault mask j true d.1 (scheduledFreeRoles k)

def freeMiddleSize (U : ℝ) (d : FreeWord k) : ℝ :=
  middleCount d * (freeMass d.2 * (U + sourceFault mask j d) + freeEps k)

def freeWordSize (U : ℝ) (d : FreeWord k) : ℝ :=
  Real.sqrt (N mask j) * freeMiddleSize mask j U d + targetFault mask j d + freeEps k

def freeWordError (d : FreeWord k) : ℝ :=
  targetFault mask j d + Real.sqrt (N mask j) * freeMiddleSize mask j 0 d + freeEps k

open private RoleKey freeEndOps from AdaptiveWalshFreeRectangleExecution
open private prefixAxes from AdaptiveWalshFreeSourceFactor
open private weight_cast weight_append weight_xors weight_children query_count shift_count width_le
  padding_card nat_fences from AdaptiveWalshChargedPrecision
open private axes_eq from AdaptiveWalshSharedPencil
open private axes_split from AdaptiveWalshChargedPlans
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts
open private walshPackFraction from AdaptiveWalshRectangleCoefficientWords

private theorem role_count (k : ℕ) : Fintype.card (RoleKey k) = W k := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (label k)]
  exact Nat.mul_comm _ _

private theorem middle_count (d : FreeWord k) : (Finset.univ.toList : List (ScheduledMiddleEntry d.1)).length ≤ W k ^ 4 := by
  have h₁ : Fintype.card {v : WalshFilmLabel k // v ∈ bitSources d.1.val} ≤ W k := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [Fintype.card_congr (label k), Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  have h₂ : Fintype.card {w : WalshFilmLabel k // w ∈ bitTargets d.1.val} ≤ W k := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [Fintype.card_congr (label k), Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, queries_eq]
  simpa [pow_succ, mul_assoc] using Nat.mul_le_mul ((query_count k).trans (shift_count k))
    (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ (shift_count k)))

private theorem free_mass (d : FreeWord k) (hd : d ∈ generatedFreeWords k) :
    freeMass d.2 ≤ (2 : ℝ)^W k := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hd
  let q := walshRectangleAtCoefficientWord k (.inr f)
  have hden : (1 : ℝ) ≤ Bits.value q.2 := by
    exact_mod_cast (walshRectangleAtCoefficientWord_spec k (.inr f)).2
  have hlen : q.1.2.length = walshRectangleWordWidth (walshHalfLabels k) := by
    change (walshFreeCoefficientWord _ _).1.2.length = _
    simp [walshFreeCoefficientWord, walshPackFraction, OAI.Computability.IntegerMultiplication.Bits.phrase_length]
  change |(hermiteFractionValue q : ℝ)| / 2 ≤ _
  apply (div_le_self (abs_nonneg _) (by norm_num)).trans
  simp only [hermiteFractionValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Bits.value q.2), ← Int.cast_abs, Grid.abs_whole, Int.cast_natCast]
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < Bits.value q.2)).mpr
  have hn : (Bits.value q.1.2 : ℝ) ≤ 2 ^ q.1.2.length := by exact_mod_cast (Bits.value_lt q.1.2).le
  exact hn.trans ((pow_le_pow_right₀ (by norm_num) (hlen ▸ width_le k)).trans
    (le_mul_of_one_le_right (by positivity) hden))

private theorem end_weight (target : Bool) (d : FreeWord k) (r : RoleKey k) :
    freeSpineWeight (freeEndOps target d.1 r.1) ≤ 7 * A k + 1 := by
  rw [freeEndOps]
  have castWeight {a b : ℕ} (h : a = b) (l : List (SourceOp a)) :
      freeSpineWeight (l.map (fun op => cast (congrArg SourceOp h) op)) = freeSpineWeight l := by
    subst b; simp
  have appendWeight {a : ℕ} (l r : List (SourceOp a)) :
      freeSpineWeight (l ++ r) = freeSpineWeight l + freeSpineWeight r := by
    induction l with
    | nil => simp [freeSpineWeight]
    | cons op l ih => cases op <;> simp [freeSpineWeight, ih] <;> omega
  have xorWeight {a : ℕ} (l : List (Fin a × Fin a)) : freeSpineWeight (l.map SourceOp.xor) = 0 := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have childWeight {a : ℕ} (l : List (Fin a)) : freeSpineWeight (l.map SourceOp.child) = 7*l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [freeSpineWeight, ih]; omega
  have prefixWeight (a n : ℕ) (h : n ≤ a) : freeSpineWeight ((prefixAxes a n h).map SourceOp.child) ≤ 7*a := by
    rw [childWeight]
    simpa [prefixAxes] using Nat.mul_le_mul_left 7 h
  rw [castWeight (axes_eq k)]
  change _ ≤ 7 * WalshGeneratedAxes k + 1
  rw [← axes_eq]
  cases target
  · by_cases h : r.1 ∈ bitSources d.1.val
    · simp only [Bool.false_eq_true, ite_false, generatedSource, dite_eq_left h, concreteSource,
        appendWeight, xorWeight, freeSpineWeight, add_zero, zero_add]
      exact Nat.add_le_add_right (prefixWeight _ _ _) 1
    · simp [generatedSource, h, freeSpineWeight]
  · by_cases h : r.1 ∈ bitTargets d.1.val
    · simp only [ite_true, generatedTarget, dite_eq_left h, concreteTarget,
        appendWeight, xorWeight, freeSpineWeight, add_zero, zero_add]
      simpa only [Nat.add_comm 1] using Nat.add_le_add_right (prefixWeight _ _ _) 1
    · simp [generatedTarget, h, freeSpineWeight]

private theorem axes_bound (k : ℕ) : A k ≤ 4 * W k + 2 := by
  change WalshGeneratedAxes k ≤ _
  rw [← axes_eq]
  apply (show WalshFilmAxes k (p k) = _ from axes_split ..).le.trans
  have hq : p k ≤ W k := by
    have h := (query_count k).trans (shift_count k)
    rw [← queries_eq] at h
    omega
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hm : 1 ≤ m := le_max_left ..
  have hb : 2 ≤ (2 : ℕ)^b := by
    have : 1 ≤ b := by dsimp [b]; rw [walshAlphabetExponent]; exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _)
    exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) this
  have hp : 2*m*2^b ≤ W k := calc
    _ ≤ (2^b)^(2*m-1)*2^b := by
      apply Nat.mul_le_mul_right
      apply Nat.le_trans _ (Nat.pow_le_pow_left hb _)
      have := Nat.lt_two_pow_self (n := 2*m-1)
      omega
    _ = (2^b)^(2*m) := by rw [← pow_succ]; congr 1; omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  change (1 + 2*m*2^b + (1 + 2*m*2^b)) + (p k+p k) ≤ _
  omega

private theorem faultBound (target : Bool) (d : FreeWord k) :
    freeEndFault mask j target d.1 (scheduledFreeRoles k) ≤
      (W k : ℝ) * (28 * W k + 15) * (Real.sqrt (N mask j) * freeEps k) := by
  unfold freeEndFault
  have hs : ((scheduledFreeRoles k).map (fun r => freeSpineWeight (freeEndOps target d.1 r.1))).sum ≤
      W k * (28*W k+15) := by
    have h := List.sum_le_length_nsmul ((scheduledFreeRoles k).map (fun r => freeSpineWeight (freeEndOps target d.1 r.1)))
      (28*W k+15) (by
        intro n hn
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hn
        have := end_weight target d r
        have := axes_bound k
        omega)
    simpa only [List.length_map, scheduledFreeRoles, Finset.length_toList, Finset.card_univ, role_count, nsmul_eq_mul, Nat.cast_id] using h
  have hc : (((scheduledFreeRoles k).map (fun r => freeSpineWeight (freeEndOps target d.1 r.1))).sum : ℝ) ≤
      (W k : ℝ) * (28 * W k + 15) := by exact_mod_cast hs
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem free_word_count (k : ℕ) : (generatedFreeWords k).length ≤ W k ^ 2 := by
  rw [generatedFreeWords, List.length_map, pow_two]
  apply (walshFreeRectangles_length_le ..).trans
  have h : (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ W k :=
    Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  exact Nat.mul_le_mul h ((Nat.pow_le_pow_left (by simpa [Nat.add_comm] using Nat.lt_two_pow_self (n := walshAlphabetExponent k)) (2 * walshHalfLabels k)).trans h)

/-- The emitted free suffix admits a common production cutoff with slack
for both endpoint passes and the scatter. The operand budget is per record;
`U` is its whole-bank Euclidean bound, not a bound on an ideal operand. -/
theorem generatedFreeWords_fences : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length),
    let t : ℝ := 2^k
    let U := t^15
    (∀ d ∈ generatedFreeWords k, hermiteFractionValid d.2 ∧
      8 * (U + sourceFault mask j d) + 6 * freeEps k ≤ t^24 ∧
      freeMiddleSize mask j U d ≤ t^24 ∧
      8 * (Real.sqrt (N mask j) * freeMiddleSize mask j U d + targetFault mask j d) + 6 * freeEps k ≤ t^24) ∧
    ((generatedFreeWords k).map (freeWordSize mask j U)).sum ≤ t^22 ∧
    ((generatedFreeWords k).map (freeWordError mask j)).sum ≤ t^8 * freeEps k ∧
    Real.sqrt (N mask j) ≤ t := by
  obtain ⟨cutoff, hcut⟩ := eventually_atTop.mp (walshBatchWidth_pow_fits 4)
  refine ⟨max cutoff 10, ?_⟩
  intro k hk mask j t U
  have hk10 : 10 ≤ k := (le_max_right _ _).trans hk
  have hfit := hcut k ((le_max_left _ _).trans hk)
  have hw1 : 1 ≤ W k := walshBatchWidth_pos k
  have hw24 : W k ^ 2 ≤ W k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw2 : (Nat.log 2 k + 1) * W k ^ 2 ≤ k/2 :=
    (Nat.mul_le_mul_left _ hw24).trans hfit
  obtain ⟨hw, hw2t, _⟩ := nat_fences hk10 hw2
  have hp := padding_card (show 2 ≤ k by omega)
    ((Nat.mul_le_mul_left _ (show W k ≤ W k ^ 2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hw1)).trans hw2) mask j
  have ht : 4 ≤ t := by
    exact (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have pow_mono {a b : ℕ} (h : a ≤ b) : t^a ≤ t^b := pow_le_pow_right₀ (by linarith) h
  have hs : Real.sqrt (N mask j) ≤ t := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    dsimp [t]; rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast hp
  let E := freeEps k
  have he0 : 0 ≤ E := by dsimp [E]; positivity
  have he1 : E ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hw4 : (W k)^4 ≤ k/2 := by
    exact (show (W k)^4 ≤ (Nat.log 2 k + 1) * W k^4 by simpa using Nat.mul_le_mul_right (W k ^ 4) (Nat.succ_pos (Nat.log 2 k))).trans hfit
  have hcnt (d : FreeWord k) : middleCount d ≤ t := by
    have h := (middle_count d).trans (hw4.trans ((Nat.div_le_self ..).trans Nat.lt_two_pow_self.le))
    dsimp [t]; exact_mod_cast h
  have hwords : ((generatedFreeWords k).length : ℝ) ≤ t := by
    dsimp [t]; exact_mod_cast (free_word_count k).trans hw2t
  have hm (d : FreeWord k) (hd : d ∈ generatedFreeWords k) : freeMass d.2 ≤ t :=
    (free_mass d hd).trans (pow_le_pow_right₀ (by norm_num) (hw.trans (Nat.div_le_self ..)))
  have hF (b : Bool) (d : FreeWord k) : freeEndFault mask j b d.1 (scheduledFreeRoles k) ≤ t^3*E := by
    have hwr : (W k : ℝ) ≤ t := by
      dsimp [t]; exact_mod_cast hw.trans ((Nat.div_le_self ..).trans Nat.lt_two_pow_self.le)
    have hcoef : (28 * W k + 15 : ℝ) ≤ t := by
      have hc : 28 * W k + 15 ≤ 2^k := by
        have hh : k ≤ 2^(k-5) := by
          have haux : ∀ n : ℕ, n+10 ≤ 2^(n+5) := by
            intro n; induction n with
            | zero => decide
            | succ n ih => rw [show n+1+5 = (n+5)+1 by omega, pow_succ]; omega
          simpa [show k-10+10 = k by omega, show k-10+5 = k-5 by omega] using haux (k-10)
        calc
          _ ≤ 32*k := by have := Nat.div_le_self k 2; omega
          _ ≤ 2^5 * 2^(k-5) := Nat.mul_le_mul_left _ hh
          _ = _ := by rw [← pow_add]; congr 1; omega
      dsimp [t]; exact_mod_cast hc
    refine (faultBound mask j b d).trans ?_
    calc
      _ ≤ t*t*(t*E) := by gcongr
      _ = _ := by ring
  have hF1 (b : Bool) (d : FreeWord k) : freeEndFault mask j b d.1 (scheduledFreeRoles k) ≤ t^3 :=
    (hF b d).trans (by simpa using mul_le_mul_of_nonneg_left he1 (show 0 ≤ t^3 by positivity))
  have hmSize (d : FreeWord k) (hd : d ∈ generatedFreeWords k) : freeMiddleSize mask j U d ≤ t^19 := by
    unfold freeMiddleSize
    calc
      _ ≤ t * (t*(t^15+t^3)+1) := by dsimp only [U]; gcongr <;> first | exact hcnt d | exact hm d hd | exact hF1 false d | exact he1 | dsimp [sourceFault, targetFault, freeEndFault]; positivity
      _ ≤ t^19 := by
        have h₁ := pow_mono (a := 3) (b := 15) (by decide)
        have h₂ := pow_mono (a := 0) (b := 17) (by decide)
        have h₃ : 4*t^17 ≤ t^19 := by
          rw [show (19:ℕ) = 17+2 by decide, pow_add]
          rw [mul_comm (4 : ℝ)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ t*t by positivity),
          mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^17 by positivity)]
  have hsize (d : FreeWord k) (hd : d ∈ generatedFreeWords k) : freeWordSize mask j U d ≤ t^21 := by
    unfold freeWordSize
    calc
      _ ≤ t*t^19 + t^3 + 1 := by gcongr <;> first | exact hmSize d hd | exact hF1 true d | exact he1 | dsimp [freeMiddleSize, sourceFault, targetFault, freeEndFault]; positivity
      _ ≤ _ := by
        have h₁ := pow_mono (a := 3) (b := 20) (by decide)
        have h₂ := pow_mono (a := 0) (b := 20) (by decide)
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^20 by positivity)]
  have herr (d : FreeWord k) (hd : d ∈ generatedFreeWords k) : freeWordError mask j d ≤ t^7*E := by
    unfold freeWordError freeMiddleSize
    simp only [zero_add]
    calc
      _ ≤ t^3*E + t*(t*(t*(t^3*E)+E)) + E := by gcongr <;> first | exact hcnt d | exact hm d hd | exact hF false d | exact hF true d | dsimp [sourceFault, targetFault, freeEndFault]; positivity
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (pow_mono (a := 3) (b := 6) (by decide)) he0
        have h₂ := mul_le_mul_of_nonneg_right (pow_mono (a := 2) (b := 6) (by decide)) he0
        have h₃ := mul_le_mul_of_nonneg_right (pow_mono (a := 0) (b := 6) (by decide)) he0
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t^6*E by positivity)]
  have sumBound (f : FreeWord k → ℝ) (B : ℝ) (hB : 0 ≤ B)
      (h : ∀ d ∈ generatedFreeWords k, f d ≤ B) : ((generatedFreeWords k).map f).sum ≤ t*B := by
    refine (List.sum_le_length_nsmul _ B ?_).trans ?_
    · intro x hx; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx; exact h d hd
    · rw [List.length_map, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hwords hB
  refine ⟨?_, (sumBound _ _ (by positivity) hsize).trans_eq (by ring),
    (sumBound _ _ (by positivity) herr).trans_eq (by ring), hs⟩
  intro d hd
  have hv : hermiteFractionValid d.2 := by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hd
    exact (walshRectangleAtCoefficientWord_spec k (.inr f)).2
  have bound (B F : ℝ) (hb : B ≤ t^20) (hf : F ≤ t^3) : 8*(B+F)+6*E ≤ t^24 := by
    have h₁ := pow_mono (a := 3) (b := 20) (by decide)
    have h₂ := pow_mono (a := 0) (b := 20) (by decide)
    have h₃ : 22*t^20 ≤ t^24 := by
      rw [show (24:ℕ) = 20+4 by decide, pow_add]
      rw [mul_comm (22 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by norm_num : (22:ℝ) ≤ 4^4).trans (pow_le_pow_left₀ (by norm_num) ht _)
    linarith
  exact ⟨hv, bound U _ (pow_mono (by decide)) (hF1 false d),
    (hmSize d hd).trans (pow_mono (by decide)),
    bound _ _ ((mul_le_mul hs (hmSize d hd) (by dsimp [freeMiddleSize, sourceFault, targetFault, freeEndFault]; positivity)
      (by positivity)).trans_eq (by ring)) (hF1 true d)⟩

open private endFold_row freeVector_bound from AdaptiveWalshFreeRectangleExecution
open Matrix Space

private theorem free_slot_surj (hs : (sh mask j).level = 1) (n : Fin (N mask j)) :
    ∃ (a : Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff)
      (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k (sh mask j))),
      scheduledFreeSlot mask j hs a (w,b,z) = n := by
  let hl : 0 < (sh mask j).level := by omega
  let hd := (geometry mask j).2.2
  let c := bankChart k (sh mask j) hl n
  let d := (c.1.cast (groups_mul hl hd).symm |> finProdFinEquiv.symm :
    Fin (groups (W k) (sh mask j)) × Fin (W k))
  let r := finProdFinEquiv.symm (d.2.cast (Nat.mul_comm _ _))
  let w := (label k).symm r.1
  have hr : role w r.2 = d.2 := by
    simp only [role, w, Equiv.apply_symm_apply, r]
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨a, ha, he⟩ := bankChart_slot hl hd d.1 c.2.2 w r.2 c.2.1
  refine ⟨(d.1,c.2.2),w,r.2,c.2.1,(bankChart k _ hl).injective ?_⟩
  change bankChart k _ hl (projectionSlot hl hd d.1 c.2.2 w r.2 c.2.1) = c
  rw [he]
  have hd' : finProdFinEquiv d = c.1.cast (groups_mul hl hd).symm := Equiv.apply_symm_apply _ _
  have hval : d.1.val * W k + d.2.val = c.1.val := by
    have hh := congrArg Fin.val hd'
    change d.2.val + W k * d.1.val = c.1.val at hh
    exact (congrArg (fun m : ℕ => m + d.2.val) (Nat.mul_comm _ _)).trans ((Nat.add_comm _ _).trans hh)
  have hindex : a = c.1 := Fin.ext (by rw [ha, hr, hval])
  rw [hindex]

private theorem target_action_bank_independent (hs : (sh mask j).level = 1) (d : FreeWord k)
    (x y : Bank (I := I) mask j) (i : I) (v : Vector (N mask j)) (n : Fin (N mask j)) :
    (emitScheduledFreeTargets mask j hs d.1 x).action i v n =
      (emitScheduledFreeTargets mask j hs d.1 y).action i v n := by
  obtain ⟨⟨g,t⟩,w,b,z,rfl⟩ := free_slot_surj mask j hs n
  exact (congrFun (endFold_row mask j hs true d.1 _ (Finset.nodup_toList _) x i v g t (w,b)) z).trans
    (congrFun (endFold_row mask j hs true d.1 _ (Finset.nodup_toList _) y i v g t (w,b)) z).symm

/-- Add the exact free contribution of the reached source, with no rounded middle. -/
def freeWordExact (hs : (sh mask j).level = 1) (src : Bank (I := I) mask j) (i : I)
    (a : Fin (N mask j) → ℂ) (d : FreeWord k) : Fin (N mask j) → ℂ :=
  let s := (emitScheduledFreeSources mask j hs d.1 src).action i (freeVector (src i))
  let m : Vector (N mask j) := WithLp.toLp 2 fun n =>
    ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
      scheduledMiddleComplex mask j hs d.1 d.2 e s n).sum
  fun n => a n + (emitScheduledFreeTargets mask j hs d.1 src).action i m n

private theorem freeSize_nonneg (U : ℝ) (hU : 0 ≤ U) (d : FreeWord k) :
    0 ≤ freeWordSize mask j U d := by
  dsimp [freeWordSize, freeMiddleSize, freeEndFault, sourceFault, targetFault]; positivity

/-- Compose the certified free-step increments along the actual rounded suffix. -/
theorem scheduledFreeTrajectory_bounds (hs : (sh mask j).level = 1)
    (ds : List (FreeWord k)) (src total next : Bank (I := I) mask j)
    (traj : ScheduledDescriptorTrajectory mask j hs src (ds.map freeWordDescriptor) total next)
    (i : I) (acc : Fin (N mask j) → ℂ) (U Y D : ℝ) (hU : 0 ≤ U)
    (source : ‖freeVector (src i)‖ ≤ U)
    (initial : ∀ z, ‖value k (total i z)‖ ≤ Y)
    (previous : ∀ z, ‖value k (total i z) - acc z‖ ≤ D)
    (fences : ∀ d ∈ ds, hermiteFractionValid d.2 ∧
      8 * (U + sourceFault mask j d) + 6 * freeEps k ≤ (2 : ℝ)^(24*k) ∧
      freeMiddleSize mask j U d ≤ (2 : ℝ)^(24*k) ∧
      8 * (Real.sqrt (N mask j) * freeMiddleSize mask j U d + targetFault mask j d) + 6 * freeEps k ≤ (2 : ℝ)^(24*k))
    (scatter : Y + (ds.map (freeWordSize mask j U)).sum ≤ (2 : ℝ)^(24*k)) :
    (∀ z, ‖value k (next i z)‖ ≤ Y + (ds.map (freeWordSize mask j U)).sum) ∧
    (∀ z, ‖value k (next i z) - ds.foldl (freeWordExact mask j hs src i) acc z‖ ≤
      D + (ds.map (freeWordError mask j)).sum) := by
  induction ds generalizing total next acc Y D with
  | nil => cases traj; simpa using And.intro initial previous
  | cons d ds ih =>
    cases traj with
    | cons step tail =>
      rename_i reached
      obtain ⟨mid,T,S,err,eq,_,_,_,_,precision⟩ := step
      obtain ⟨valid, F, M, G⟩ := fences d (List.mem_cons_self ..)
      have hsum : 0 ≤ (ds.map (freeWordSize mask j U)).sum := List.sum_nonneg fun x hx => by
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
        exact freeSize_nonneg mask j U hU e
      have hscatter : Y + Real.sqrt (N mask j) * freeMiddleSize mask j U d + targetFault mask j d ≤ (2 : ℝ)^(24*k) := by
        simp only [List.map_cons, List.sum_cons, freeWordSize] at scatter
        linarith [show 0 ≤ freeEps k by positivity]
      obtain ⟨sz,er⟩ := precision i U Y valid source initial F M G hscatter
      have hsz (z : Fin (N mask j)) : ‖value k (reached i z)‖ ≤ Y + freeWordSize mask j U d := by
        rw [eq]; exact (sz z).trans_eq (by simp only [freeWordSize, freeMiddleSize, freeWordDescriptor]; ring)
      have her (z : Fin (N mask j)) : ‖value k (reached i z) - freeWordExact mask j hs src i acc d z‖ ≤ D + freeWordError mask j d := by
        dsimp only [freeWordExact]
        rw [← target_action_bank_independent mask j hs d mid src]
        have sub_assoc (x a b c : ℂ) : x - (a+c) = (x-(b+c)) + (b-a) := by ring
        rw [sub_assoc (value k (reached i z)) (acc z) (value k (total i z))]
        refine (norm_add_le ..).trans ?_
        rw [add_comm D]
        apply add_le_add _ (previous z)
        rw [eq]
        simpa only [freeWordError, freeMiddleSize, freeWordDescriptor, zero_add] using er z
      have fitTail : Y + freeWordSize mask j U d + (ds.map (freeWordSize mask j U)).sum ≤ (2 : ℝ)^(24*k) := by
        simpa only [List.map_cons, List.sum_cons, add_assoc] using scatter
      obtain ⟨sz',er'⟩ := ih _ _ tail _ _ _ hsz her
        (fun e he => fences e (List.mem_cons_of_mem _ he)) fitTail
      simpa only [List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using And.intro sz' er'

/-- Exact scheduled charged and free increments, with the original reached
operand held fixed. The seed is supplied separately. -/
def mixedReachedExact (hs : (sh mask j).level = 1) (src : Bank (I := I) mask j) (i : I)
    (acc : Fin (N mask j) → ℂ) : Fin (N mask j) → ℂ :=
  (generatedFreeWords k).foldl (freeWordExact mask j hs src i)
    ((generatedChargedWords k).foldl (chargedWordExact mask j hs (src i)) acc)

/-- Production precision of the actual mixed descriptor trajectory. The
returned magnitude is strictly below the hardware headroom at the cutoff. -/
theorem generatedMixedFilm_precision : ∃ cutoff : ℕ, 2 ≤ cutoff ∧ ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length) (hs : (sh mask j).level = 1)
      {I : Type} (src total next : Bank (I := I) mask j)
      (_ : ScheduledDescriptorTrajectory mask j hs src (walshRectangleDescriptorFilm k) total next)
      (i : I) (acc : Fin (N mask j) → ℂ) (D : ℝ),
      (∀ z, ‖value k (src i z)‖ ≤ (2 : ℝ)^(14*k)) →
      (∀ z, ‖value k (total i z)‖ ≤ (2 : ℝ)^(22*k)) →
      (∀ z, ‖value k (total i z) - acc z‖ ≤ D) →
      (∀ z, ‖value k (next i z)‖ ≤ 3 * (2 : ℝ)^(23*k)) ∧
      (∀ z, ‖value k (next i z) - mixedReachedExact mask j hs src i acc z‖ ≤
        D + 2 / (2 : ℝ)^(62*k)) := by
  obtain ⟨c₁, h₁⟩ := generatedChargedFold_precision
  obtain ⟨c₂, h₂⟩ := generatedFreeWords_fences
  refine ⟨max (max c₁ c₂) 2, le_max_right .., ?_⟩
  intro k hk mask j hs I src total next traj i acc D source initial prev
  have hc₁ : c₁ ≤ k := (le_max_left c₁ c₂).trans ((le_max_left ..).trans hk)
  have hc₂ : c₂ ≤ k := (le_max_right c₁ c₂).trans ((le_max_left ..).trans hk)
  have hk2 : 2 ≤ k := (le_max_right ..).trans hk
  rw [generatedDescriptor_split] at traj
  obtain ⟨mid, charged, free⟩ := ScheduledDescriptorTrajectory.append_inv mask j traj
  obtain ⟨cm, ce⟩ := h₁ k hc₁ mask j hs src total mid i charged acc D source initial prev
  obtain ⟨fences, fm, fe, sqrtN⟩ := h₂ k hc₂ mask j
  let t : ℝ := 2^k
  have ht : 4 ≤ t := (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hk2)
  have hp (a : ℕ) : t^a = (2:ℝ)^(a*k) := by dsimp [t]; rw [← pow_mul, Nat.mul_comm]
  have hsource : ‖freeVector (src i)‖ ≤ t^15 := by
    calc
      _ ≤ Real.sqrt (N mask j) * (2 : ℝ)^(14*k) := freeVector_bound _ _ (by positivity) source
      _ ≤ t * t^14 := by rw [hp]; gcongr
      _ = _ := by ring
  have hmag : 2 * t^23 + ((generatedFreeWords k).map (freeWordSize mask j (t^15))).sum ≤ 3*t^23 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 22 ≤ 23 by decide)]
  have hfit : 3*t^23 ≤ t^24 := by
    rw [show (24:ℕ) = 23+1 by decide, pow_succ, mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨sz,er⟩ := scheduledFreeTrajectory_bounds mask j hs _ src mid next free i
    ((generatedChargedWords k).foldl (chargedWordExact mask j hs (src i)) acc)
    (t^15) (2*t^23) (D + 1/(2:ℝ)^(62*k)) (by positivity) hsource
    (by simpa only [hp] using cm) ce (by rw [← hp 24]; exact fences)
    (by simpa only [hp 24] using hmag.trans hfit)
  have herr : t^8 * freeEps k = 1/(2:ℝ)^(62*k) := by
    rw [hp, show freeEps k = 1 / (2:ℝ)^(70*k) from rfl, show 70*k = 8*k+62*k by omega, pow_add]
    field_simp
  refine ⟨fun z => (sz z).trans (by simpa only [hp 23] using hmag), fun z => (er z).trans ?_⟩
  have fe' := fe.trans_eq herr
  calc
    _ ≤ (D + 1 / (2:ℝ)^(62*k)) + 1 / (2:ℝ)^(62*k) := add_le_add_right fe' (D + 1 / (2:ℝ)^(62*k))
    _ = D + 2 / (2:ℝ)^(62*k) := by ring

#print axioms generatedMixedFilm_precision

open private halfCount from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity

/-- One actual rounded Horner step, including both MACs. Comparison is to
exact arithmetic with the two reached input banks held fixed. The injection
budget concerns the product of the coefficient and the saved record. -/
theorem scheduledHornerIteration_reached_precision : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length) (hs : (sh mask j).level = 1)
      {I : Type} (src saved total : Bank (I := I) mask j) (i : I) (c : ℚ),
    let seed : Bank (I := I) mask j := fun i z => walshGrainMulAdd (exactFraction (halfCount k)) (src i z) 0
    let out := fun z => walshGrainMulAdd (exactFraction c) (saved i z) (total i z)
    ScheduledDescriptorTrajectory mask j hs src (walshRectangleDescriptorFilm k) seed total →
    (∀ z, ‖value k (src i z)‖ ≤ (2:ℝ)^(14*k)) →
    (∀ z, ‖(c:ℂ) * value k (saved i z)‖ ≤ (2:ℝ)^(23*k)) →
    (∀ z, ‖value k (out z)‖ ≤ 5*(2:ℝ)^(23*k)) ∧
    (∀ z, ‖value k (out z) - (mixedReachedExact mask j hs src i
      (fun z => (halfCount k:ℂ) * value k (src i z)) z + (c:ℂ) * value k (saved i z))‖ ≤
      4/(2:ℝ)^(62*k)) := by
  obtain ⟨cut, _, hcut⟩ := generatedMixedFilm_precision
  obtain ⟨cut', hf⟩ := eventually_atTop.mp (walshBatchWidth_pow_fits 2)
  refine ⟨max (max cut cut') 3, ?_⟩
  intro k hk mask j hs I src saved total i c seed out traj srcFit savedFit
  have hk3 : 3 ≤ k := (le_max_right ..).trans hk
  have fit := hf k ((le_max_right cut cut').trans ((le_max_left ..).trans hk))
  have hwk : W k ≤ k := by
    have h : W k ≤ W k^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (walshBatchWidth_pos k)
    exact h.trans ((show W k ^ 2 ≤ (Nat.log 2 k + 1) * W k ^ 2 by
      simpa using Nat.mul_le_mul_right (W k ^ 2) (Nat.succ_pos (Nat.log 2 k))).trans (fit.trans (Nat.div_le_self ..)))
  let t : ℝ := 2^k
  let E := freeEps k
  have e1 : E ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have ht : 8 ≤ t := (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hk3)
  have hmono {a b : ℕ} (h : a ≤ b) : t^a ≤ t^b := pow_le_pow_right₀ (by linarith) h
  have hp (a : ℕ) : t^a = (2:ℝ)^(a*k) := by dsimp [t]; rw [← pow_mul, Nat.mul_comm]
  have hcoef : ‖(halfCount k : ℂ)‖ ≤ t := by
    have h : (walshQueryCount k : ℝ) ≤ t := by
      dsimp [t]; exact_mod_cast ((query_count k).trans (shift_count k)).trans (hwk.trans Nat.lt_two_pow_self.le)
    rw [halfCount, Rat.cast_div, norm_div, Rat.cast_natCast, Rat.cast_ofNat, Complex.norm_natCast, Complex.norm_ofNat]
    linarith
  have seedPre (z : Fin (N mask j)) : ‖(halfCount k:ℂ) * value k (src i z)‖ ≤ t^15 := by
    rw [norm_mul, pow_succ']
    exact mul_le_mul hcoef (by rw [hp]; exact srcFit z) (norm_nonneg _) (by positivity)
  have hz : value k (0 : Record k) = 0 := by
    unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
    simp
  have seedErr (z : Fin (N mask j)) : ‖value k (seed i z) - (halfCount k:ℂ) * value k (src i z)‖ ≤ E := by
    have h := scheduledPredictor_macDefect (halfCount k) (src i z) 0
    simpa only [hz, add_zero, seed, E] using h (walshFixedPoint_headroom _ (by
      simpa only [hz,add_zero, hp 24] using (seedPre z).trans (hmono (by decide : 15 ≤ 24))))
  have seedFit (z : Fin (N mask j)) : ‖value k (seed i z)‖ ≤ (2:ℝ)^(22*k) := by
    rw [← hp]
    refine (norm_le_norm_sub_add _ ((halfCount k:ℂ)*value k (src i z))).trans ?_
    have h₁ := hmono (a := 0) (b := 15) (by decide)
    have h₂ : 2*t^15 ≤ t^16 := by rw [show t^16 = t^15*t from pow_succ t 15, mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ t by linarith) ((hmono (a := 0) (b := 15) (by decide)).trans' (by norm_num : (0:ℝ) ≤ t^0))
    exact (add_le_add (seedErr z) (seedPre z)).trans (by norm_num at h₁; linarith [hmono (a := 16) (b := 22) (by decide)])
  obtain ⟨sz, er⟩ := hcut k ((le_max_left cut cut').trans ((le_max_left ..).trans hk))
    mask j hs src seed total traj i _ E srcFit seedFit seedErr
  have outPre (z : Fin (N mask j)) : ‖(c:ℂ) * value k (saved i z) + value k (total i z)‖ ≤ 4*t^23 := by
    rw [hp]; exact (norm_add_le ..).trans ((add_le_add (savedFit z) (sz z)).trans_eq (by ring))
  have outErr (z : Fin (N mask j)) : ‖value k (out z) - ((c:ℂ) * value k (saved i z) + value k (total i z))‖ ≤ E := by
    apply scheduledPredictor_macDefect
    apply walshFixedPoint_headroom
    rw [← hp]
    exact (outPre z).trans (by rw [show t^24 = t^23*t from pow_succ t 23, mul_comm (4:ℝ)]; exact mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ t by linarith) ((hmono (a := 0) (b := 23) (by decide)).trans' (by norm_num : (0:ℝ) ≤ t^0)))
  constructor
  · intro z
    rw [← hp]
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add (outErr z) (outPre z)).trans ?_)
    have h := hmono (a := 0) (b := 23) (by decide)
    norm_num at h
    linarith
  · intro z
    have eq (x c a b : ℂ) : x - (b+c) = (x-(c+a)) + (a-b) := by ring
    rw [eq]
    refine (norm_add_le ..).trans ((add_le_add (outErr z) (er z)).trans ?_)
    have hE : E ≤ 1/(2:ℝ)^(62*k) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ 1/(2:ℝ)^(62*k) + (1/(2:ℝ)^(62*k) + 2/(2:ℝ)^(62*k)) := add_le_add hE (add_le_add_left hE _)
      _ = _ := by ring

#print axioms scheduledHornerIteration_reached_precision

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
