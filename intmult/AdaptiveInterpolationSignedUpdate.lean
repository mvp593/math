/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationOutput
import LongShortMul

/-! A physical signed-magnitude multiply/add update for one interpolation
sample and one short signed weight. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- `true` denotes a negative signed magnitude. -/
def signedMagnitudeValue (p : Bool × Word) : ℤ :=
  if p.1 then -(value p.2 : ℤ) else value p.2

private def sameSignedBit (p : Bool × Bool) : Bool :=
  if p.1 then p.2 else !p.2

/-- Add a signed term to a signed-magnitude accumulator, reducing both
branches back to the caller's supplied fixed radix width. -/
def signedMagnitudeMerge (width : Tally)
    (p : (Bool × Word) × (Bool × Word)) : Bool × Word :=
  let acc := p.1
  let term := p.2
  bif sameSignedBit (acc.1, term.1) then
    (acc.1, resize (width, add (acc.2, term.2)))
  else bif more (acc.2, term.2) then
      (acc.1, resize (width, (sub (acc.2, term.2)).1))
    else bif more (term.2, acc.2) then
        (term.1, resize (width, (sub (term.2, acc.2)).1))
      else (false, resize (width, []))

@[fun_prop] theorem easy_signedMagnitudeMerge_dynamic :
    Easy (fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
      signedMagnitudeMerge p.1 p.2) := by
  let sameTest := fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
    sameSignedBit (p.2.1.1, p.2.2.1)
  let addBranch := fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
    (p.2.1.1, resize (p.1, add (p.2.1.2, p.2.2.2)))
  let greaterBranch := fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
    (p.2.1.1, resize (p.1, (sub (p.2.1.2, p.2.2.2)).1))
  let lessBranch := fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
    (p.2.2.1, resize (p.1, (sub (p.2.2.2, p.2.1.2)).1))
  let zeroBranch := fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
    (false, resize (p.1, []))
  have sameEasy : Easy sameTest := by
    have pairEasy : Easy (fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
        (p.2.1.1, p.2.2.1)) := by fun_prop
    exact pairEasy.compose (Easy.finite _)
  have addEasy : Easy addBranch := by fun_prop
  have greaterEasy : Easy greaterBranch := by fun_prop
  have lessEasy : Easy lessBranch := by fun_prop
  have zeroEasy : Easy zeroBranch := by fun_prop
  have moreLeft : Easy (fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
      more (p.2.1.2, p.2.2.2)) := by fun_prop
  have moreRight : Easy (fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
      more (p.2.2.2, p.2.1.2)) := by fun_prop
  have secondChoice := (Easy.pair moreRight Easy.identity).compose
    (Easy.ifst zeroEasy lessEasy)
  have differentChoice := (Easy.pair moreLeft Easy.identity).compose
    (Easy.ifst secondChoice greaterEasy)
  have fullChoice := (Easy.pair sameEasy Easy.identity).compose
    (Easy.ifst differentChoice addEasy)
  simpa [signedMagnitudeMerge, sameTest, addBranch, greaterBranch,
    lessBranch, zeroBranch] using fullChoice

abbrev SignedMagnitudeUpdateInput :=
  Word × (Tally × ((Bool × Word) × (Bool × Word)))

private def signedUpdatePrepare (p : SignedMagnitudeUpdateInput) :
    LongShortInput × (Tally × ((Bool × Word) × Bool)) :=
  ((p.2.1, p.1, p.2.2.2.2), (p.2.1, (p.2.2.1, p.2.2.2.1)))

private def signedUpdatePostInput
    (p : LongShortInput × (Tally × ((Bool × Word) × Bool))) :=
  (longShortWordMul p.1, p.2)

private def signedUpdateMergeInput
    (p : Word × (Tally × ((Bool × Word) × Bool))) :=
  (p.2.1, (p.2.2.1, (p.2.2.2, p.1)))

private def signedUpdateResult
    (p : LongShortInput × (Tally × ((Bool × Word) × Bool))) :=
  (p.2.1, signedMagnitudeMerge p.2.1
    (p.2.2.1, (p.2.2.2, longShortWordMul p.1)))

private theorem signedUpdateTask_exists {I : Type*} {t s : I → ℕ}
    {f g : I → OAI.Computability.IntegerMultiplication.Code.Tree}
    (task : BoundedTask t s f g) : ∃ time space, BoundedTask time space f g :=
  ⟨t, s, task⟩

/-- Time charge for preparing the signed update input, running the
long-by-short multiplication, and merging its result into the signed
accumulator. -/
def signedMagnitudeUpdateTime (p : SignedMagnitudeUpdateInput) : ℕ :=
  size p +
    (8 * (size (signedUpdatePrepare p).1 + 1) *
      (List.length (signedUpdatePrepare p).1.2.2 + 1) +
      size (signedUpdatePostInput (signedUpdatePrepare p)))

/-- Peak workspace charge for the update preparation, long-by-short call,
and signed merge. -/
def signedMagnitudeUpdateSpace (p : SignedMagnitudeUpdateInput) : ℕ :=
  max ((send p).count + size p)
    (max (8 * (size (signedUpdatePrepare p).1 + 1) +
        (send (signedUpdatePrepare p).2).count)
      ((send (signedUpdatePostInput (signedUpdatePrepare p))).count +
        size (signedUpdatePostInput (signedUpdatePrepare p))))

/-- The product emitted by a signed update is the exact unsigned magnitude
product whenever it fits in the supplied fixed width. -/
theorem signedMagnitudeUpdate_product_correct (p : SignedMagnitudeUpdateInput)
    (hfit : p.1.length + p.2.2.2.2.length ≤ p.2.1.length) :
    (longShortWordMul (p.2.1, p.1, p.2.2.2.2)).length = p.2.1.length ∧
      value (longShortWordMul (p.2.1, p.1, p.2.2.2.2)) =
        value p.1 * value p.2.2.2.2 := by
  exact longShortWordMul_correct (p.2.1, p.1, p.2.2.2.2) hfit

private theorem signedMagnitudeResize_value_of_lt (width : Tally) (word : Word)
    (hword : value word < 2 ^ width.length) :
    value (resize (width, word)) = value word := by
  have heq : resize (width, word) = sized width.length word := by
    simp [resize, sized, cutLists, fill]
  rw [heq, sized_low, Nat.mod_eq_of_lt hword]

/-- The fixed-width merge represents the exact sum of its signed inputs when
the same-sign magnitude sum fits the supplied radix. Opposite-sign branches
only subtract and therefore inherit the individual magnitude bounds. -/
theorem signedMagnitudeMerge_value_of_bounds (width : Tally)
    (acc term : Bool × Word)
    (hacc : value acc.2 < 2 ^ width.length)
    (hterm : value term.2 < 2 ^ width.length)
    (hsum : value acc.2 + value term.2 < 2 ^ width.length) :
    signedMagnitudeValue (signedMagnitudeMerge width (acc, term)) =
      signedMagnitudeValue acc + signedMagnitudeValue term := by
  cases haccSign : acc.1 <;> cases htermSign : term.1
  · have hadd := add_val acc.2 term.2
    have hresize := signedMagnitudeResize_value_of_lt width (add (acc.2, term.2)) (by
      rw [add_val]
      exact hsum)
    simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
      signedMagnitudeValue, hresize, hadd]
  · by_cases hmore : more (acc.2, term.2) = true
    · have hlt : value term.2 < value acc.2 := (more_lt _ _).1 hmore
      have hsub := sub_val_le acc.2 term.2 hlt.le
      have hresize := signedMagnitudeResize_value_of_lt width (sub (acc.2, term.2)).1 (by
        rw [hsub]
        exact lt_of_le_of_lt (Nat.sub_le _ _) hacc)
      simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
        hmore, signedMagnitudeValue, hresize, hsub]
      omega
    · by_cases hmore' : more (term.2, acc.2) = true
      · have hlt : value acc.2 < value term.2 := (more_lt _ _).1 hmore'
        have hsub := sub_val_le term.2 acc.2 hlt.le
        have hresize := signedMagnitudeResize_value_of_lt width (sub (term.2, acc.2)).1 (by
          rw [hsub]
          exact lt_of_le_of_lt (Nat.sub_le _ _) hterm)
        simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore', signedMagnitudeValue, hresize, hsub]
        omega
      · have hle1 : value term.2 ≤ value acc.2 :=
          Nat.le_of_not_gt (fun h => hmore' ((more_lt term.2 acc.2).2 h))
        have hle2 : value acc.2 ≤ value term.2 :=
          Nat.le_of_not_gt (fun h => hmore ((more_lt acc.2 term.2).2 h))
        have heq : value acc.2 = value term.2 := Nat.le_antisymm hle2 hle1
        have hzero := signedMagnitudeResize_value_of_lt width ([] : Word) (by
          simp)
        simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore', signedMagnitudeValue, hzero, heq]
  · by_cases hmore : more (acc.2, term.2) = true
    · have hlt : value term.2 < value acc.2 := (more_lt _ _).1 hmore
      have hsub := sub_val_le acc.2 term.2 hlt.le
      have hresize := signedMagnitudeResize_value_of_lt width (sub (acc.2, term.2)).1 (by
        rw [hsub]
        exact lt_of_le_of_lt (Nat.sub_le _ _) hacc)
      simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
        hmore, signedMagnitudeValue, hresize, hsub]
      omega
    · by_cases hmore' : more (term.2, acc.2) = true
      · have hlt : value acc.2 < value term.2 := (more_lt _ _).1 hmore'
        have hsub := sub_val_le term.2 acc.2 hlt.le
        have hresize := signedMagnitudeResize_value_of_lt width (sub (term.2, acc.2)).1 (by
          rw [hsub]
          exact lt_of_le_of_lt (Nat.sub_le _ _) hterm)
        simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore', signedMagnitudeValue, hresize, hsub]
        omega
      · have hle1 : value term.2 ≤ value acc.2 :=
          Nat.le_of_not_gt (fun h => hmore' ((more_lt term.2 acc.2).2 h))
        have hle2 : value acc.2 ≤ value term.2 :=
          Nat.le_of_not_gt (fun h => hmore ((more_lt acc.2 term.2).2 h))
        have heq : value acc.2 = value term.2 := Nat.le_antisymm hle2 hle1
        have hzero := signedMagnitudeResize_value_of_lt width ([] : Word) (by
          simp)
        simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore', signedMagnitudeValue, hzero, heq]
  · have hadd := add_val acc.2 term.2
    have hresize := signedMagnitudeResize_value_of_lt width (add (acc.2, term.2)) (by
      rw [add_val]
      exact hsum)
    simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
      signedMagnitudeValue, hresize, hadd]
    ring

/-- Canonicality for the signed register: under the same no-overflow bounds
used by `signedMagnitudeMerge_value_of_bounds`, a negative result has a
strictly positive magnitude. -/
def signedMagnitudeCanonical (p : Bool × Word) : Prop :=
  p.1 = true → 0 < value p.2

theorem signedMagnitudeMerge_preserves_canonical (width : Tally)
    (acc term : Bool × Word)
    (hacc : value acc.2 < 2 ^ width.length)
    (hterm : value term.2 < 2 ^ width.length)
    (hsum : value acc.2 + value term.2 < 2 ^ width.length)
    (hcanonical : signedMagnitudeCanonical acc) :
    signedMagnitudeCanonical (signedMagnitudeMerge width (acc, term)) := by
  intro hnegative
  cases haccSign : acc.1 <;> cases htermSign : term.1
  · simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign] at hnegative
  · by_cases hmore : more (acc.2, term.2) = true
    · simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign, hmore]
        at hnegative
    · by_cases hmore' : more (term.2, acc.2) = true
      · have hlt : value acc.2 < value term.2 := (more_lt _ _).1 hmore'
        have hsub := sub_val_le term.2 acc.2 hlt.le
        have hresize := signedMagnitudeResize_value_of_lt width
          (sub (term.2, acc.2)).1 (by
            rw [hsub]
            exact lt_of_le_of_lt (Nat.sub_le _ _) hterm)
        simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore', hresize, hsub] at hnegative ⊢
        omega
      · simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore'] at hnegative
  · by_cases hmore : more (acc.2, term.2) = true
    · have hlt : value term.2 < value acc.2 := (more_lt _ _).1 hmore
      have hsub := sub_val_le acc.2 term.2 hlt.le
      have hresize := signedMagnitudeResize_value_of_lt width
        (sub (acc.2, term.2)).1 (by
          rw [hsub]
          exact lt_of_le_of_lt (Nat.sub_le _ _) hacc)
      have haccpos := hcanonical haccSign
      simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
        hmore, hresize, hsub] at hnegative ⊢
      omega
    · by_cases hmore' : more (term.2, acc.2) = true
      · simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore'] at hnegative
      · simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
          hmore, hmore'] at hnegative
  · have haccpos := hcanonical haccSign
    have hadd := add_val acc.2 term.2
    have hresize := signedMagnitudeResize_value_of_lt width
      (add (acc.2, term.2)) (by rw [add_val]; exact hsum)
    simp [signedMagnitudeMerge, sameSignedBit, haccSign, htermSign,
      hresize, hadd] at hnegative ⊢
    omega

/-- Under exact product fit and an accumulator bound, the machine update has
the intended signed integer value. The `hsum` premise rules out a same-sign
overflow when the merged magnitude is resized to the supplied width. -/
theorem signedMagnitudeUpdate_value_correct (p : SignedMagnitudeUpdateInput)
    (hproductFit : p.1.length + p.2.2.2.2.length ≤ p.2.1.length)
    (hacc : value p.2.2.1.2 < 2 ^ p.2.1.length)
    (hproduct : value p.1 * value p.2.2.2.2 < 2 ^ p.2.1.length)
    (hsum : value p.2.2.1.2 + value p.1 * value p.2.2.2.2 <
      2 ^ p.2.1.length) :
    signedMagnitudeValue (signedMagnitudeMerge p.2.1
      (p.2.2.1, (p.2.2.2.1,
        longShortWordMul (p.2.1, p.1, p.2.2.2.2)))) =
      signedMagnitudeValue p.2.2.1 +
        (if p.2.2.2.1 then
          -((value p.1 * value p.2.2.2.2 : ℕ) : ℤ)
        else (value p.1 * value p.2.2.2.2 : ℕ) : ℤ) := by
  have hmul := signedMagnitudeUpdate_product_correct p hproductFit
  have hproduct' : value (longShortWordMul
      (p.2.1, p.1, p.2.2.2.2)) < 2 ^ p.2.1.length := by
    rw [hmul.2]
    exact hproduct
  have hsum' : value p.2.2.1.2 + value (longShortWordMul
      (p.2.1, p.1, p.2.2.2.2)) < 2 ^ p.2.1.length := by
    rw [hmul.2]
    exact hsum
  have hmerge := signedMagnitudeMerge_value_of_bounds p.2.1 p.2.2.1
    (p.2.2.2.1, longShortWordMul (p.2.1, p.1, p.2.2.2.2))
    hacc hproduct' hsum'
  calc
    _ = signedMagnitudeValue p.2.2.1 + signedMagnitudeValue
        (p.2.2.2.1, longShortWordMul (p.2.1, p.1, p.2.2.2.2)) := hmerge
    _ = signedMagnitudeValue p.2.2.1 +
        (if p.2.2.2.1 then
          -((value p.1 * value p.2.2.2.2 : ℕ) : ℤ)
        else (value p.1 * value p.2.2.2.2 : ℕ) : ℤ) := by
          simp [signedMagnitudeValue, hmul.2, Nat.cast_mul]

/-- A long-by-short sample product followed by one signed-magnitude
accumulator update is a bounded task with the fold consumer's fork ABI. -/
theorem signedMagnitudeUpdate_boundedWithBudget :
    BoundedTask signedMagnitudeUpdateTime signedMagnitudeUpdateSpace
      (fun p : SignedMagnitudeUpdateInput => send p)
      (fun p => send (p.2.1, signedMagnitudeMerge p.2.1
        (p.2.2.1, (p.2.2.2.1,
          longShortWordMul (p.2.1, p.1, p.2.2.2.2))))) := by
  have prepareEasy : Easy signedUpdatePrepare := by
    unfold signedUpdatePrepare
    fun_prop
  have prepareTask := BoundedTask.of_time prepareEasy
  have rawCalled := (longShortWordMul_bounded.on
      (fun p : LongShortInput × (Tally × ((Bool × Word) × Bool)) => p.1)).left
    (fun p => send p.2)
  have mergeEasy : Easy (fun p : Word × (Tally × ((Bool × Word) × Bool)) =>
      (p.2.1, signedMagnitudeMerge p.2.1
        (p.2.2.1, (p.2.2.2, p.1)))) := by
    have args : Easy (fun p : Word × (Tally × ((Bool × Word) × Bool)) =>
        (p.2.1, (p.2.2.1, (p.2.2.2, p.1)))) := by fun_prop
    have mergeAndWidth : Easy
        (fun p : Tally × ((Bool × Word) × (Bool × Word)) =>
          (p.1, signedMagnitudeMerge p.1 p.2)) :=
      (Easy.fst).pair easy_signedMagnitudeMerge_dynamic
    exact args.compose mergeAndWidth
  have mergeTask0 := BoundedTask.of_time mergeEasy
  let postInput := signedUpdatePostInput
  have mergeOn := mergeTask0.on postInput
  have mergeTask : BoundedTask
      (fun p : LongShortInput × (Tally × ((Bool × Word) × Bool)) =>
        size (postInput p))
      (fun p => (send (postInput p)).count + size (postInput p))
      (fun p => (send (longShortWordMul p.1)).fork (send p.2))
      (fun p => send (signedUpdateResult p)) := by
    exact mergeOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [postInput, signedUpdatePostInput, send_prod])
      (fun p => by simp [postInput, signedUpdateResult, signedUpdatePostInput])
  have afterMultiply := rawCalled.compose mergeTask
  have afterMultiplyOn := afterMultiply.on signedUpdatePrepare
  have afterMultiplyPrepared : BoundedTask
      (fun p : SignedMagnitudeUpdateInput =>
        8 * (size (signedUpdatePrepare p).1 + 1) *
          (List.length (signedUpdatePrepare p).1.2.2 + 1) +
          size (postInput (signedUpdatePrepare p)))
      (fun p => max (8 * (size (signedUpdatePrepare p).1 + 1) +
          (send (signedUpdatePrepare p).2).count)
        ((send (postInput (signedUpdatePrepare p))).count +
          size (postInput (signedUpdatePrepare p))))
      (fun p => send (signedUpdatePrepare p))
      (fun p => send (signedUpdateResult (signedUpdatePrepare p))) :=
    afterMultiplyOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  have combined := prepareTask.compose afterMultiplyPrepared
  have combined' : BoundedTask signedMagnitudeUpdateTime signedMagnitudeUpdateSpace
      (fun p : SignedMagnitudeUpdateInput => send p)
      (fun p => send (signedUpdateResult (signedUpdatePrepare p))) := by
    exact combined.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  exact combined'.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      apply congrArg send
      change (p.2.1, signedMagnitudeMerge p.2.1
        (p.2.2.1, (p.2.2.2.1,
          longShortWordMul (p.2.1, p.1, p.2.2.2.2)))) = _
      rfl)

theorem signedMagnitudeUpdate_bounded :
    ∃ time space, BoundedTask time space
      (fun p : SignedMagnitudeUpdateInput => send p)
      (fun p => send (p.2.1, signedMagnitudeMerge p.2.1
        (p.2.2.1, (p.2.2.2.1,
          longShortWordMul (p.2.1, p.1, p.2.2.2.2))))) :=
  signedUpdateTask_exists signedMagnitudeUpdate_boundedWithBudget

abbrev SignedMagnitudeWeightedUpdateInput (A D : Type*) :=
  Word × (A × (D × (Tally × (Bool × Word))))

def signedMagnitudeWeightedUpdateArgs {A D : Type*}
    (term : A → Bool × Word) (p : SignedMagnitudeWeightedUpdateInput A D) :
    SignedMagnitudeUpdateInput :=
  (p.1, (p.2.2.2.1, (p.2.2.2.2, term p.2.1)))

def signedMagnitudeWeightedUpdateResult {A D : Type*}
    (term : A → Bool × Word) (p : SignedMagnitudeWeightedUpdateInput A D) :
    D × (Tally × (Bool × Word)) :=
  let args := signedMagnitudeWeightedUpdateArgs term p
  (p.2.2.1, signedUpdateResult (signedUpdatePrepare args))

def signedMagnitudeWeightedUpdateTime {A D : Type*} [Codec A] [Codec D]
    (term : A → Bool × Word) (p : SignedMagnitudeWeightedUpdateInput A D) : ℕ :=
  size p + (signedMagnitudeUpdateTime (signedMagnitudeWeightedUpdateArgs term p) +
    size (signedMagnitudeWeightedUpdateResult term p))

def signedMagnitudeWeightedUpdateSpace {A D : Type*} [Codec A] [Codec D]
    (term : A → Bool × Word) (p : SignedMagnitudeWeightedUpdateInput A D) : ℕ :=
  max (2 * size p) (max
    (signedMagnitudeUpdateSpace (signedMagnitudeWeightedUpdateArgs term p) + size p.2.2.1)
    (2 * size (signedMagnitudeWeightedUpdateResult term p)))

/-- Adapt the signed-magnitude primitive to a serial sample consumer when each
candidate carries its already-generated signed Lagrange weight. The shared
digit bank is retained across the update and the output state holds only the
width and current signed numerator. -/
theorem signedMagnitudeWeightedUpdate_boundedWithBudget
    {A D : Type*} [Codec A] [Codec D]
    (term : A → Bool × Word) (termEasy : Easy term) :
    BoundedTask (signedMagnitudeWeightedUpdateTime term) (signedMagnitudeWeightedUpdateSpace term)
      (fun p : Word × (A × (D × (Tally × (Bool × Word)))) => send p)
      (fun p => send (p.2.2.1,
        (p.2.2.2.1, signedMagnitudeMerge p.2.2.2.1
          (p.2.2.2.2, ((term p.2.1).1,
            longShortWordMul (p.2.2.2.1, p.1, (term p.2.1).2)))))) := by
  let raw := signedMagnitudeUpdate_boundedWithBudget
  let prepare (p : Word × (A × (D × (Tally × (Bool × Word))))) :=
    ((p.1, (p.2.2.2.1, (p.2.2.2.2, term p.2.1))), p.2.2.1)
  let result (p : Word × (A × (D × (Tally × (Bool × Word))))) :=
    (p.2.2.1,
      (p.2.2.2.1, signedMagnitudeMerge p.2.2.2.1
        (p.2.2.2.2, ((term p.2.1).1,
          longShortWordMul (p.2.2.2.1, p.1, (term p.2.1).2)))))
  have prepareEasy : Easy prepare := by
    dsimp [prepare]
    have hterm : Easy (fun p : Word × (A × (D × (Tally × (Bool × Word)))) =>
        term p.2.1) := by
      have select : Easy (fun p : Word × (A × (D × (Tally × (Bool × Word)))) =>
          p.2.1) := by fun_prop
      exact select.compose termEasy
    fun_prop
  have prepareTask := BoundedTask.of_time prepareEasy
  have updateWithData := (raw.on (fun p : SignedMagnitudeUpdateInput × D => p.1)).left
    (fun p => send p.2)
  have finishEasy : Easy (fun p : (Tally × (Bool × Word)) × D => (p.2, p.1)) := by
    fun_prop
  have finish0 := BoundedTask.of_time finishEasy
  let finishInput (p : SignedMagnitudeUpdateInput × D) :=
    (signedUpdateResult (signedUpdatePrepare p.1), p.2)
  have finishOn := finish0.on finishInput
  have finish : BoundedTask
      (fun p : SignedMagnitudeUpdateInput × D => size (finishInput p))
      (fun p => (send (finishInput p)).count + size (finishInput p))
      (fun p => (send (finishInput p).1).fork (send p.2))
      (fun p => send (p.2, (finishInput p).1)) :=
    finishOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [finishInput, send_prod]) (fun _ => rfl)
  have updateComplete := updateWithData.compose finish
  have updateOn := updateComplete.on prepare
  have updatePrepared : BoundedTask
      (fun p => signedMagnitudeUpdateTime (prepare p).1 + size (finishInput (prepare p)))
      (fun p => max (signedMagnitudeUpdateSpace (prepare p).1 + (send (prepare p).2).count)
        ((send (finishInput (prepare p))).count + size (finishInput (prepare p))))
      (fun p => send (prepare p))
      (fun p => send (result p)) := by
    exact updateOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [prepare, send_prod])
      (fun _ => rfl)
  refine (prepareTask.compose updatePrepared).mono (fun p => ?_) (fun p => ?_)
  · simp only [signedMagnitudeWeightedUpdateTime, signedMagnitudeWeightedUpdateArgs,
      signedMagnitudeWeightedUpdateResult, prepare, finishInput, size_prod]
    omega
  · simp only [signedMagnitudeWeightedUpdateSpace, two_mul]
    apply max_le_max le_rfl (max_le_max le_rfl ?_)
    change size (finishInput (prepare p)) + size (finishInput (prepare p)) ≤
      size (signedMagnitudeWeightedUpdateResult term p) +
        size (signedMagnitudeWeightedUpdateResult term p)
    simp only [signedMagnitudeWeightedUpdateArgs, signedMagnitudeWeightedUpdateResult,
      prepare, finishInput, size_prod]
    omega

theorem signedMagnitudeWeightedUpdate_bounded
    {A D : Type*} [Codec A] [Codec D]
    (term : A → Bool × Word) (termEasy : Easy term) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : SignedMagnitudeWeightedUpdateInput A D => send p)
      (fun p => send (p.2.2.1,
        (p.2.2.2.1, signedMagnitudeMerge p.2.2.2.1
          (p.2.2.2.2, ((term p.2.1).1,
            longShortWordMul (p.2.2.2.1, p.1, (term p.2.1).2)))))) :=
  signedUpdateTask_exists (signedMagnitudeWeightedUpdate_boundedWithBudget term termEasy)

#print axioms signedMagnitudeUpdate_bounded
#print axioms signedMagnitudeUpdate_product_correct
#print axioms signedMagnitudeMerge_value_of_bounds
#print axioms signedMagnitudeUpdate_value_correct
#print axioms signedMagnitudeWeightedUpdate_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
