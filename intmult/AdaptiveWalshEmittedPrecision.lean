/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTrajectory
import AdaptiveWalshRectangleSchedule
import AdaptiveWalshPackedRow

set_option maxHeartbeats 1000000

/-! # Emitted-schedule fixed-point precision certificate for grouped Walsh runs

This file lifts `walshArrayNestedInterval_rankZero` to recursive multi-rank
`NestedInterval` certificates for grouped Walsh array schedules, proves that the
width-dependent Walsh parameters (`walshBatchWidth k`, `walshRectangleSchedule k`,
`walshRectangleWordWidth (walshHalfLabels k)`, depth `Nat.log 2 k`) eventually
satisfy all numeric hypotheses of `nestedWalsh_grid_precision` and
`nestedWalshArray_accuracy`, and derives the exact `1 / 2^(50*k)` L2 error bound
matching `WalshGroupedRun.error`. -/

namespace AdaptiveTape

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram

open private norm_reindex from OAI.Computability.NearSquareRoot.PhysicalWalshGatherAccuracy

/-! ## Section 1: Multi-rank `NestedInterval` lifting and recursive grouped schedules -/

section NestedLifting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IntervalBlocks.single {P : ℕ → ℕ → Prop} {s l : ℕ} (h : P s l) :
    IntervalBlocks P s l 1 := by
  simpa using IntervalBlocks.cons h (IntervalBlocks.nil (s + l))

theorem IntervalBlocks.append {P : ℕ → ℕ → Prop} {s m n q₁ q₂ : ℕ}
    (h₁ : IntervalBlocks P s m q₁) (h₂ : IntervalBlocks P (s + m) n q₂) :
    IntervalBlocks P s (m + n) (q₁ + q₂) := by
  induction h₁ with
  | nil s => simpa using h₂
  | @cons s m₁ m₂ q hd tl ih =>
    have h₂' : IntervalBlocks P (s + m₁ + m₂) n q₂ := by
      simpa [Nat.add_assoc] using h₂
    have hrec := ih h₂'
    have hcons := IntervalBlocks.cons hd hrec
    have hm : m₁ + (m₂ + n) = m₁ + m₂ + n := (Nat.add_assoc ..).symm
    have hq : q + q₂ + 1 = q + 1 + q₂ := by omega
    rwa [hm, hq] at hcons

theorem IntervalBlocks.mono {P Q : ℕ → ℕ → Prop} {s n q : ℕ}
    (hPQ : ∀ i l, P i l → Q i l) (h : IntervalBlocks P s n q) :
    IntervalBlocks Q s n q := by
  induction h with
  | nil s => exact .nil s
  | cons hd tl ih => exact .cons (hPQ _ _ hd) ih

/-- Build a contiguous `IntervalBlocks` proof from a list of block lengths. -/
theorem IntervalBlocks.of_list {P : ℕ → ℕ → Prop} (s : ℕ) (ls : List ℕ)
    (h : ∀ i : Fin ls.length, P (s + (ls.take i.val).sum) (ls.get i)) :
    IntervalBlocks P s ls.sum ls.length := by
  induction ls generalizing s with
  | nil => exact .nil s
  | cons m tl ih =>
    have h0 : P s m := by
      simpa using h ⟨0, by simp⟩
    have htl : IntervalBlocks P (s + m) tl.sum tl.length := by
      apply ih (s + m)
      intro i
      have hi := h ⟨i.val + 1, by simp [i.isLt]⟩
      simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hi
    simpa [List.sum_cons, List.length_cons] using IntervalBlocks.cons h0 htl

/-- Increasing the available rank preserves a `NestedInterval` certificate. -/
theorem NestedInterval.mono_rank (op : ℕ → E →L[ℝ] E) {A : ℝ} {B d s n : ℕ}
    (h : NestedInterval op A B d s n) :
    NestedInterval op A B (d + 1) s n := by
  induction d generalizing s n with
  | zero =>
    obtain ⟨q, hq, blocks⟩ := h
    exact ⟨q, hq, blocks.mono (fun _ _ hp => Or.inl hp)⟩
  | succ d ih =>
    obtain ⟨q, hq, blocks⟩ := h
    refine ⟨q, hq, blocks.mono ?_⟩
    intro i l hl
    rcases hl with hstep | ⟨child, hcontr⟩
    · exact Or.inl hstep
    · exact Or.inr ⟨ih child, hcontr⟩

theorem NestedInterval.mono_rank_le (op : ℕ → E →L[ℝ] E) {A : ℝ} {B d d' s n : ℕ}
    (hd : d ≤ d') (h : NestedInterval op A B d s n) :
    NestedInterval op A B d' s n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simpa using h
  | succ k ih => exact NestedInterval.mono_rank op ih

/-- Widening the step norm bound `A` or branching bound `B` preserves `NestedInterval`. -/
theorem NestedInterval.mono_params (op : ℕ → E →L[ℝ] E) {A A' : ℝ} {B B' d s n : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') (h : NestedInterval op A B d s n) :
    NestedInterval op A' B' d s n := by
  induction d generalizing s n with
  | zero =>
    obtain ⟨q, hq, blocks⟩ := h
    exact ⟨q, hq.trans hB, blocks.mono (fun _ _ ⟨hl, hn⟩ => ⟨hl, hn.trans hA⟩)⟩
  | succ d ih =>
    obtain ⟨q, hq, blocks⟩ := h
    refine ⟨q, hq.trans hB, blocks.mono ?_⟩
    intro i l hl
    rcases hl with ⟨hl, hn⟩ | ⟨child, hcontr⟩
    · exact Or.inl ⟨hl, hn.trans hA⟩
    · exact Or.inr ⟨ih child, hcontr⟩

end NestedLifting

section WalshArraySchedules

variable {ι : Type*} [Fintype ι]

/-- Any contraction (for example, a unitary normalized Walsh block acting on a slice
and as the identity on all other coordinates) has operator norm at most `1`. -/
theorem continuousLinearMap_opNorm_le_one_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) (h : ∀ v : E, ‖T v‖ ≤ ‖v‖) :
    ‖T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound T zero_le_one
  intro v
  simpa using h v

/-- A role multiply-add stage whose coefficients come from `walshRectangleAtCoefficientWord k`
has operator norm bounded by `2 ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)`. -/
theorem walshRoleMultiplyAdd_rectangle_opNorm {Role Addr : Type*}
    [Fintype Role] [Fintype Addr] [DecidableEq Role]
    (k : ℕ) (r : Addr → WalshRectangleAt k) (source dest : Role) :
    ‖walshArrayOperator
        (walshRoleMultiplyAdd (fun j => walshRectangleAtCoefficientWord k (r j)) source dest)‖ ≤
      (2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) := by
  apply walshRoleMultiplyAdd_opNorm_of_width
  · intro j
    exact (walshRectangleAtCoefficientWord_spec k (r j)).2
  · intro j
    have hw := walshRectangleAtCoefficientWord_width k (r j)
    omega

/-- Compile any recursive `WalshArraySchedule` into the `NestedInterval` certificate
consumed by `nestedWalsh_grid_precision` and `nestedWalshArray_accuracy`. -/
theorem WalshArraySchedule.nestedInterval {plan : ℕ → ι → WalshArrayEntry ι}
    {A : ℝ} {B d start len : ℕ}
    (h : WalshArraySchedule plan A B d start len) :
    NestedInterval (fun t => walshArrayOperator (plan t)) A B d start len := by
  induction d generalizing start len with
  | zero =>
    obtain ⟨fits, stageNorm⟩ := h
    exact walshArrayNestedInterval_rankZero plan A B start len fits stageNorm
  | succ d ih =>
    obtain ⟨ls, rfl, fits, items⟩ := h
    refine ⟨ls.length, fits, IntervalBlocks.of_list start ls ?_⟩
    intro i
    rcases items i with hstep | ⟨hchild, hcontr⟩
    · exact Or.inl hstep
    · exact Or.inr ⟨ih hchild, hcontr⟩

/-- Lift a 3-phase grouped Walsh node (pre-processing elementary stages, contracting
child Walsh blocks, and post-processing elementary stages) to a `NestedInterval`
certificate at rank `d + 1`. -/
theorem walshArrayNestedInterval_groupedNode (plan : ℕ → ι → WalshArrayEntry ι)
    (A : ℝ) (B d start preCount postCount : ℕ) (childLens : List ℕ)
    (fits : preCount + childLens.length + postCount ≤ B)
    (preNorm : ∀ t < preCount, ‖walshArrayOperator (plan (start + t))‖ ≤ A)
    (children : ∀ i : Fin childLens.length,
      let pos := start + preCount + (childLens.take i.val).sum
      let len := childLens.get i
      NestedInterval (fun t => walshArrayOperator (plan t)) A B d pos len ∧
        ‖exactInterval (fun t => walshArrayOperator (plan t)) pos len‖ ≤ 1)
    (postNorm : ∀ t < postCount,
      ‖walshArrayOperator (plan (start + preCount + childLens.sum + t))‖ ≤ A) :
    NestedInterval (fun t => walshArrayOperator (plan t)) A B (d + 1)
      start (preCount + childLens.sum + postCount) := by
  let op := fun t => walshArrayOperator (plan t)
  let P : ℕ → ℕ → Prop := fun i l =>
    (l = 1 ∧ ‖op i‖ ≤ A) ∨ (NestedInterval op A B d i l ∧ ‖exactInterval op i l‖ ≤ 1)
  have hpre0 : NestedInterval op A preCount 0 start preCount :=
    walshArrayNestedInterval_rankZero plan A preCount start preCount le_rfl preNorm
  obtain ⟨qPre, hqPre, bPre0⟩ := hpre0
  have bPre : IntervalBlocks P start preCount qPre :=
    bPre0.mono (fun _ _ hp => Or.inl hp)
  have bChild : IntervalBlocks P (start + preCount) childLens.sum childLens.length :=
    IntervalBlocks.of_list (start + preCount) childLens (fun i => Or.inr (children i))
  have hpost0 : NestedInterval op A postCount 0 (start + preCount + childLens.sum) postCount :=
    walshArrayNestedInterval_rankZero plan A postCount (start + preCount + childLens.sum)
      postCount le_rfl postNorm
  obtain ⟨qPost, hqPost, bPost0⟩ := hpost0
  have bPost : IntervalBlocks P (start + preCount + childLens.sum) postCount qPost :=
    bPost0.mono (fun _ _ hp => Or.inl hp)
  have bAll : IntervalBlocks P start (preCount + childLens.sum + postCount)
      (qPre + childLens.length + qPost) :=
    (bPre.append bChild).append (by simpa [Nat.add_assoc] using bPost)
  exact ⟨qPre + childLens.length + qPost, by omega, bAll⟩

end WalshArraySchedules

/-! ## Section 2: Width-dependent Walsh parameter bounds -/

section ParameterRegime

/-- The coefficient word width of every emitted Walsh rectangle (which also
bounds the operator-norm exponent `2 * w + 1`) is bounded by `walshBatchWidth k`. -/
theorem walshRectangleWordWidth_succ_le_batch (k : ℕ) :
    2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ walshBatchWidth k := by
  let m := walshHalfLabels k
  let q := walshQueryCount k
  have hclog : Nat.clog 2 (4 * m + 1) ≤ 4 * m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 4 * m + 1)).le
  have hWidth : 2 * walshRectangleWordWidth m + 1 ≤ 16 * (m + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right m hclog
    unfold walshRectangleWordWidth
    nlinarith only [h]
  have hm : m + 1 ≤ q := by
    have h₁ := (walshHalfLabels_bounds k).1
    have h₂ := Nat.lt_two_pow_self (n := walshQueryExponent k)
    dsimp only [m, q, walshQueryCount]
    omega
  have hq : 2 ≤ q := by
    have h := Nat.two_pow_pos (walshQueryExponent k)
    dsimp only [q, walshQueryCount]
    omega
  have hCoeff : 16 * (m + 1) ^ 2 ≤ q ^ 6 := by
    have hq4 : 16 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    simpa only [← pow_add] using Nat.mul_le_mul hq4 (Nat.pow_le_pow_left hm 2)
  have hshift : (2 : ℕ) ^ walshShiftMoment k ≤ walshShiftCount k := by
    have hdegree : 1 ≤ walshShiftDegree k :=
      Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
    unfold walshShiftCount
    apply Nat.pow_le_pow_left
    change 2 ^ 1 ≤ 2 ^ walshShiftDegree k
    exact Nat.pow_le_pow_right (by decide) hdegree
  have hbatch : walshShiftCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact hWidth.trans (hCoeff.trans ((walshQueryCount_pow_six_le k).trans (hshift.trans hbatch)))

/-- `countBound` for `nestedWalsh_grid_precision`: whenever the branching factor `B`
is at most a fixed power of `walshBatchWidth k` and the rank `d` is at most
`Nat.log 2 k`, we eventually have `B^(d+1) ≤ 2^k`. -/
theorem walshEmitted_countBound (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ B d : ℕ,
      B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
      ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  filter_upwards [walshBatchWidth_pow_fits m] with k hk B d hB hd
  have hnat : B ^ (d + 1) ≤ 2 ^ k := by
    have h1 : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
    have h2 : B ^ (d + 1) ≤ 2 ^ (B * (d + 1)) := by
      calc
        B ^ (d + 1) ≤ (2 ^ B) ^ (d + 1) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (B * (d + 1)) := by rw [← pow_mul]
    have hexp : B * (d + 1) ≤ k := by
      have hmul : (d + 1) * B ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ m :=
        Nat.mul_le_mul (Nat.succ_le_succ hd) hB
      rw [Nat.mul_comm] at hmul
      exact hmul.trans (hk.trans (Nat.div_le_self k 2))
    exact h2.trans (Nat.pow_le_pow_right (by decide) hexp)
  exact_mod_cast hnat

/-- `gainBound` for `nestedWalsh_grid_precision`: whenever each elementary stage has
operator norm at most `2^w` with `w ≤ walshBatchWidth k ^ p`, the branching factor
satisfies `B ≤ walshBatchWidth k ^ m`, and the rank satisfies `d ≤ Nat.log 2 k`, we
eventually have `((A^B)^(d+1))^2 ≤ 2^k`. -/
theorem walshEmitted_gainBound (p m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ w B d : ℕ,
      w ≤ walshBatchWidth k ^ p → B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
      ((((2 : ℝ) ^ w) ^ B) ^ (d + 1)) ^ 2 ≤ (2 : ℝ) ^ k := by
  filter_upwards [walshBatchWidth_pow_fits (p + m)] with k hk w B d hw hB hd
  have hexp : w * B * (d + 1) * 2 ≤ k := by
    have hpm : w * B ≤ walshBatchWidth k ^ (p + m) := by
      rw [pow_add]
      exact Nat.mul_le_mul hw hB
    have hmul : (d + 1) * (w * B) ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ (p + m) :=
      Nat.mul_le_mul (Nat.succ_le_succ hd) hpm
    have hle : (d + 1) * (w * B) ≤ k / 2 := hmul.trans hk
    have h2 : w * B * (d + 1) * 2 = 2 * ((d + 1) * (w * B)) := by ring
    omega
  calc
    ((((2 : ℝ) ^ w) ^ B) ^ (d + 1)) ^ 2 = (2 : ℝ) ^ (w * B * (d + 1) * 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hexp

/-- Specialized `gainBound` using the exact rectangle coefficient word width
`2 * walshRectangleWordWidth (walshHalfLabels k) + 1` of `walshRectangleSchedule k`. -/
theorem walshEmitted_rectangleGainBound (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ B d : ℕ,
      B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
      ((((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)) ^ B) ^ (d + 1)) ^ 2 ≤
        (2 : ℝ) ^ k := by
  filter_upwards [walshEmitted_gainBound 1 m] with k hk B d hB hd
  exact hk (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) B d
    (by simpa [pow_one] using walshRectangleWordWidth_succ_le_batch k) hB hd

/-- Numeric volume bound for a padded `Role × Addr` array with at most
`walshBatchWidth k ^ r` roles and at most `2^(k+1)` addresses. -/
theorem walshEmitted_cardVolumeBound (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ R A : ℕ,
      R ≤ walshBatchWidth k ^ r → A ≤ 2 ^ (k + 1) →
      ((R * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), walshBatchWidth_pow_fits r] with k hk2 hk R A hR hA
  have hBatch : walshBatchWidth k ^ r ≤ k / 2 := by
    have h1 : 1 ≤ Nat.log 2 k + 1 := Nat.succ_pos _
    have hmul : 1 * walshBatchWidth k ^ r ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ r :=
      Nat.mul_le_mul_right _ h1
    exact (by simpa using hmul : walshBatchWidth k ^ r ≤ _).trans hk
  have hRolePow : R ≤ 2 ^ (k - 1) := by
    have hkl : k / 2 ≤ k - 1 := by omega
    exact hR.trans (hBatch.trans (hkl.trans Nat.lt_two_pow_self.le))
  have hcard : R * A ≤ 2 ^ (2 * k) := by
    calc
      R * A ≤ 2 ^ (k - 1) * 2 ^ (k + 1) := Nat.mul_le_mul hRolePow hA
      _ = 2 ^ ((k - 1) + (k + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
  exact_mod_cast hcard

/-- `volume` bound for `nestedWalsh_grid_precision` on a padded `Role × Addr` array
with at most `walshBatchWidth k ^ r` roles and at most `2^(k+1)` addresses. -/
theorem walshEmitted_roleVolumeBound (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Role Addr : Type*} [Fintype Role] [Fintype Addr],
      Fintype.card Role ≤ walshBatchWidth k ^ r →
      Fintype.card Addr ≤ 2 ^ (k + 1) →
      (Fintype.card (Role × Addr) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
  filter_upwards [walshEmitted_cardVolumeBound r] with k hk Role Addr _ _ hRole hAddr
  rw [Fintype.card_prod]
  exact hk _ _ hRole hAddr

/-- Volume bound for a plain `Fin (2^k)` array. -/
theorem walshEmitted_plainVolumeBound (k : ℕ) :
    (Fintype.card (Fin (2 ^ k)) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
  rw [Fintype.card_fin]
  have h : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

/-- Combined eventual parameter regime giving a single threshold `K` above which
`countBound`, `gainBound`, and `volume` all hold simultaneously. -/
theorem walshEmitted_parameterRegime (p m r : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      (∀ B d : ℕ, B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
        ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k) ∧
      (∀ w B d : ℕ, w ≤ walshBatchWidth k ^ p → B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
        ((((2 : ℝ) ^ w) ^ B) ^ (d + 1)) ^ 2 ≤ (2 : ℝ) ^ k) ∧
      (∀ R A : ℕ, R ≤ walshBatchWidth k ^ r → A ≤ 2 ^ (k + 1) →
        ((R * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k)) := by
  have hev : ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧
      (∀ B d : ℕ, B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
        ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k) ∧
      (∀ w B d : ℕ, w ≤ walshBatchWidth k ^ p → B ≤ walshBatchWidth k ^ m → d ≤ Nat.log 2 k →
        ((((2 : ℝ) ^ w) ^ B) ^ (d + 1)) ^ 2 ≤ (2 : ℝ) ^ k) ∧
      (∀ R A : ℕ, R ≤ walshBatchWidth k ^ r → A ≤ 2 ^ (k + 1) →
        ((R * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), walshEmitted_countBound m,
      walshEmitted_gainBound p m, walshEmitted_cardVolumeBound r] with k hk hc hg hv
    exact ⟨hk, hc, hg, hv⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  exact ⟨max K 1, le_max_right _ _, fun k hk =>
    let ⟨_, hc, hg, hv⟩ := hK k ((le_max_left _ _).trans hk)
    ⟨hc, hg, hv⟩⟩

end ParameterRegime

/-! ## Section 3: Grid-precision and fixed-point array precision theorems -/

section EmittedPrecision

/-- Instantiation of `nestedWalsh_grid_precision` (at grid precision `100*k`) for
any recursive `WalshArraySchedule` in the width-dependent Walsh parameter regime. -/
theorem emittedWalsh_grid_precision (p m r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Role Addr : Type*} [Fintype Role] [Fintype Addr]
      (plan : ℕ → Role × Addr → WalshArrayEntry (Role × Addr))
      (traj : ℕ → EuclideanSpace ℂ (Role × Addr)) (N w B d : ℕ),
      1 ≤ B →
      w ≤ walshBatchWidth k ^ p →
      B ≤ walshBatchWidth k ^ m →
      d ≤ Nat.log 2 k →
      Fintype.card Role ≤ walshBatchWidth k ^ r →
      Fintype.card Addr ≤ 2 ^ (k + 1) →
      WalshArraySchedule plan ((2 : ℝ) ^ w) B d 0 N →
      ‖traj 0‖ ≤ (2 : ℝ) ^ (13 * k) →
      (∀ i < N, ‖traj i‖ ≤ (2 : ℝ) ^ (16 * k) → ∀ a : Role × Addr,
        ‖(traj (i + 1) - walshArrayOperator (plan i) (traj i)) a‖ ≤
          (1 + ‖traj i‖) / (2 : ℝ) ^ (100 * k)) →
      ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ) ^ (16 * k) ∧
        ‖traj j - exactInterval (fun t => walshArrayOperator (plan t)) 0 j (traj 0)‖ <
          1 / (2 : ℝ) ^ (50 * k) := by
  obtain ⟨K, hK1, hregime⟩ := walshEmitted_parameterRegime p m r
  filter_upwards [eventually_ge_atTop K] with k hk Role Addr _ _ plan traj N w B d
    hB1 hw hB hd hRole hAddr hsched hinput hfault
  obtain ⟨hcount, hgain, hvol⟩ := hregime k hk
  have hvol' : (Fintype.card (Role × Addr) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    rw [Fintype.card_prod]
    exact hvol _ _ hRole hAddr
  exact nestedWalsh_grid_precision
    (fun t => walshArrayOperator (plan t)) traj N k (hK1.trans hk)
    (one_le_pow₀ (by norm_num)) hB1 hsched.nestedInterval
    (hcount B d hB hd) (hgain w B d hw hB hd) hvol' hinput hfault

/-- Instantiation of `nestedWalshArray_accuracy` (for actual `FixedPoint.Record k`
trajectories `walshArrayRecords` rounded via `walshGrainMulAdd` at `FixedPoint.fractionBits k`)
for any recursive `WalshArraySchedule` in the width-dependent Walsh parameter regime. -/
theorem emittedWalshArray_precision (p m r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Role Addr : Type*} [Fintype Role] [Fintype Addr]
      (plan : ℕ → Role × Addr → WalshArrayEntry (Role × Addr))
      (initial : Role × Addr → FixedPoint.Record k) (N w B d : ℕ),
      1 ≤ B →
      w ≤ walshBatchWidth k ^ p →
      B ≤ walshBatchWidth k ^ m →
      d ≤ Nat.log 2 k →
      Fintype.card Role ≤ walshBatchWidth k ^ r →
      Fintype.card Addr ≤ 2 ^ (k + 1) →
      WalshArraySchedule plan ((2 : ℝ) ^ w) B d 0 N →
      ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k) →
      (∀ i < N, ∀ a : Role × Addr, (plan i a).Valid) →
      ∀ j ≤ N,
        ‖recordArray (walshArrayRecords plan initial j)‖ ≤ (2 : ℝ) ^ (16 * k) ∧
        ‖recordArray (walshArrayRecords plan initial j) -
          exactInterval (fun t => walshArrayOperator (plan t)) 0 j (recordArray initial)‖ <
            1 / (2 : ℝ) ^ (50 * k) := by
  obtain ⟨K, hK1, hregime⟩ := walshEmitted_parameterRegime p m r
  filter_upwards [eventually_ge_atTop K] with k hk Role Addr _ _ plan initial N w B d
    hB1 hw hB hd hRole hAddr hsched hinput hvalid
  obtain ⟨hcount, hgain, hvol⟩ := hregime k hk
  have hvol' : (Fintype.card (Role × Addr) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    rw [Fintype.card_prod]
    exact hvol _ _ hRole hAddr
  exact nestedWalshArray_accuracy plan N k initial (hK1.trans hk)
    (one_le_pow₀ (by norm_num)) hB1 hsched.nestedInterval
    (hcount B d hB hd) (hgain w B d hw hB hd) hvol' hinput hvalid

end EmittedPrecision

/-! ## Section 4: Exact `WalshGroupedRun.error` L2 bound -/

section GroupedRunError

/-- Gathering the selected Walsh bits preserves the L2 norm of the input record array. -/
theorem norm_recordArray_gatherInput {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → FixedPoint.Record k) :
    ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖ =
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ := by
  exact norm_reindex (BoxFin.bitAddress (gatherPerm bits)).symm (recordArray payload)

/-- Restricting a Euclidean vector along an injective embedding does not increase
its L2 norm. -/
theorem norm_comp_embedding_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (v : EuclideanSpace ℂ β) :
    ‖WithLp.toLp 2 (fun a : α => v (e a))‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ a : α, ‖v (e a)‖ ^ 2 = ∑ b ∈ Finset.univ.map e, ‖v b‖ ^ 2 := by
    rw [Finset.sum_map]
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-- Exact L2 error certificate matching `WalshGroupedRun.error` (`≤ 1 / 2^(50*k)`)
for any concrete grouped Walsh array schedule whose final exact operator produces
`BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 _)` on the output slice. -/
theorem emittedWalshGrouped_error_of_schedule {ι : Type*} [Fintype ι]
    {k N B d : ℕ} {A : ℝ}
    (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → FixedPoint.Record k)
    (plan : ℕ → ι → WalshArrayEntry ι)
    (initial : ι → FixedPoint.Record k)
    (outEmbed : Fin (2 ^ k) ↪ ι)
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsched : WalshArraySchedule plan A B d 0 N)
    (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (gainBound : ((A ^ B) ^ (d + 1)) ^ 2 ≤ (2 : ℝ) ^ k)
    (volume : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    (initNorm : ‖recordArray initial‖ ≤
      ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖)
    (valid : ∀ i < N, ∀ r : ι, (plan i r).Valid)
    (exactOutput : ∀ j : Fin (2 ^ k),
      exactInterval (fun t => walshArrayOperator (plan t)) 0 N (recordArray initial) (outEmbed j) =
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j))) j)
    (hnorm : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k)) :
    let result : Fin (2 ^ k) → FixedPoint.Record k :=
      fun j => walshArrayRecords plan initial N (outEmbed j)
    ‖recordArray (ι := Fin (2 ^ k)) result - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
        simpa using bits.card_le_univ)) *ᵥ
        (fun j => value k (gatherInput (gatherPerm bits) payload j)))‖ ≤
      1 / (2 : ℝ) ^ (50 * k) := by
  intro result
  have hInit : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k) := by
    calc
      ‖recordArray initial‖ ≤ ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖ :=
        initNorm
      _ = ‖recordArray (ι := Fin (2 ^ k)) payload‖ := norm_recordArray_gatherInput bits payload
      _ ≤ (2 : ℝ) ^ (13 * k) := hnorm
  have hacc := (nestedWalshArray_accuracy plan N k initial hk hA hB hsched.nestedInterval
    countBound gainBound volume hInit valid N le_rfl).2
  let diff : EuclideanSpace ℂ ι :=
    recordArray (walshArrayRecords plan initial N) -
      exactInterval (fun t => walshArrayOperator (plan t)) 0 N (recordArray initial)
  have hproj :
      recordArray (ι := Fin (2 ^ k)) result - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j))) =
      WithLp.toLp 2 (fun j : Fin (2 ^ k) => diff (outEmbed j)) := by
    ext j
    change value k (walshArrayRecords plan initial N (outEmbed j)) -
      (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
        simpa using bits.card_le_univ)) *ᵥ
        (fun j => value k (gatherInput (gatherPerm bits) payload j))) j =
      value k (walshArrayRecords plan initial N (outEmbed j)) -
        exactInterval (fun t => walshArrayOperator (plan t)) 0 N (recordArray initial) (outEmbed j)
    rw [exactOutput j]
  rw [hproj]
  exact (norm_comp_embedding_le outEmbed diff).trans hacc.le

/-- End-to-end eventual `WalshGroupedRun.error` certificate in the width-dependent
Walsh parameter regime (`walshBatchWidth k`, `walshRectangleWordWidth (walshHalfLabels k)`,
`Nat.log 2 k`, and padded `Role × Addr` arrays). -/
theorem emittedWalshGrouped_error_eventual (m r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Role Addr : Type*} [Fintype Role] [Fintype Addr]
      (bits : Finset (Fin k))
      (payload : Fin (2 ^ k) → FixedPoint.Record k)
      (plan : ℕ → Role × Addr → WalshArrayEntry (Role × Addr))
      (initial : Role × Addr → FixedPoint.Record k)
      (outEmbed : Fin (2 ^ k) ↪ Role × Addr)
      (N B d : ℕ),
      1 ≤ B →
      B ≤ walshBatchWidth k ^ m →
      d ≤ Nat.log 2 k →
      Fintype.card Role ≤ walshBatchWidth k ^ r →
      Fintype.card Addr ≤ 2 ^ (k + 1) →
      WalshArraySchedule plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)) B d 0 N →
      ‖recordArray initial‖ ≤
        ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖ →
      (∀ i < N, ∀ a : Role × Addr, (plan i a).Valid) →
      (∀ j : Fin (2 ^ k),
        exactInterval (fun t => walshArrayOperator (plan t)) 0 N (recordArray initial) (outEmbed j) =
          (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
            simpa using bits.card_le_univ)) *ᵥ
            (fun j => value k (gatherInput (gatherPerm bits) payload j))) j) →
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let result : Fin (2 ^ k) → FixedPoint.Record k :=
        fun j => walshArrayRecords plan initial N (outEmbed j)
      ‖recordArray (ι := Fin (2 ^ k)) result - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  obtain ⟨K, hK1, hregime⟩ := walshEmitted_parameterRegime 1 m r
  filter_upwards [eventually_ge_atTop K] with k hk Role Addr _ _ bits payload plan initial
    outEmbed N B d hB1 hB hd hRole hAddr hsched hInit hvalid hexact hnorm
  obtain ⟨hcount, hgain, hvol⟩ := hregime k hk
  have hvol' : (Fintype.card (Role × Addr) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    rw [Fintype.card_prod]
    exact hvol _ _ hRole hAddr
  exact emittedWalshGrouped_error_of_schedule bits payload plan initial outEmbed
    (hK1.trans hk) (one_le_pow₀ (by norm_num)) hB1 hsched
    (hcount B d hB hd)
    (hgain (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) B d
      (by simpa [pow_one] using walshRectangleWordWidth_succ_le_batch k) hB hd)
    hvol' hInit hvalid hexact hnorm

end GroupedRunError

#print axioms WalshArraySchedule.nestedInterval
#print axioms walshArrayNestedInterval_groupedNode
#print axioms walshRoleMultiplyAdd_rectangle_opNorm
#print axioms walshEmitted_countBound
#print axioms walshEmitted_gainBound
#print axioms walshEmitted_rectangleGainBound
#print axioms walshEmitted_roleVolumeBound
#print axioms walshEmitted_parameterRegime
#print axioms emittedWalsh_grid_precision
#print axioms emittedWalshArray_precision
#print axioms emittedWalshGrouped_error_of_schedule
#print axioms emittedWalshGrouped_error_eventual

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
