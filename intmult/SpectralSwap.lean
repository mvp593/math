/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum and difference coordinates for the two-point orbits of a swap. -/

namespace AdaptiveTape

section
variable {Index K : Type*} [LinearOrder Index] [Field K]

/-- Put the sum at the smaller address and the smaller-minus-larger
difference at the larger address. Fixed addresses retain their value. -/
def swapSpectrum (swap : Index → Index) (f : Index → K) (i : Index) : K :=
  if i < swap i then f i + f (swap i)
  else if swap i < i then f (swap i) - f i
  else f i

def swapSpectrumInverse (swap : Index → Index) (g : Index → K) (i : Index) : K :=
  if i < swap i then (g i + g (swap i)) / 2
  else if swap i < i then (g (swap i) - g i) / 2
  else g i

/-- A forward pass uses the original stream and one stream routed by the swap. -/
theorem swapSpectrum_routed (swap : Index → Index) (f : Index → K) (i : Index) :
    swapSpectrum swap f i =
      if swap i = i then f i
      else f (swap i) + (if swap i < i then -f i else f i) := by
  rcases lt_trichotomy i (swap i) with low | fixed | high
  · simp [swapSpectrum, low, low.ne.symm, low.not_gt, add_comm]
  · simp [swapSpectrum, ← fixed]
  · simp [swapSpectrum, high, high.ne, high.not_gt, sub_eq_add_neg]

/-- The inverse pass uses the same routing and divides the two-point coordinates by two. -/
theorem swapSpectrumInverse_routed (swap : Index → Index) (g : Index → K) (i : Index) :
    swapSpectrumInverse swap g i =
      if swap i = i then g i
      else (g (swap i) + (if swap i < i then -g i else g i)) / 2 := by
  rcases lt_trichotomy i (swap i) with low | fixed | high
  · simp [swapSpectrumInverse, low, low.ne.symm, low.not_gt, add_comm]
  · simp [swapSpectrumInverse, ← fixed]
  · simp [swapSpectrumInverse, high, high.ne, high.not_gt, sub_eq_add_neg]

/-- The sign used by the repair table at a spectral address. -/
def swapSpectrumSign (swap : Index → Index) (i : Index) : K :=
  if swap i < i then -1 else 1

theorem swapSpectrum_inverse_apply (swap : Index → Index)
    (involutive : Function.Involutive swap) (two : (2 : K) ≠ 0) (f : Index → K) :
    swapSpectrumInverse swap (swapSpectrum swap f) = f := by
  funext i
  rcases lt_trichotomy i (swap i) with low | fixed | high
  · simp only [swapSpectrumInverse, swapSpectrum, low, low.not_gt, involutive i, ↓reduceIte]
    apply (div_eq_iff two).2
    ring
  · simp [swapSpectrumInverse, swapSpectrum, ← fixed]
  · simp only [swapSpectrumInverse, swapSpectrum, high, high.not_gt, involutive i, ↓reduceIte]
    apply (div_eq_iff two).2
    ring

theorem swapSpectrum_apply_inverse (swap : Index → Index)
    (involutive : Function.Involutive swap) (two : (2 : K) ≠ 0) (g : Index → K) :
    swapSpectrum swap (swapSpectrumInverse swap g) = g := by
  funext i
  rcases lt_trichotomy i (swap i) with low | fixed | high
  · simp only [swapSpectrumInverse, swapSpectrum, low, low.not_gt, involutive i, ↓reduceIte]
    rw [← add_div]
    apply (div_eq_iff two).2
    ring
  · simp [swapSpectrumInverse, swapSpectrum, ← fixed]
  · simp only [swapSpectrumInverse, swapSpectrum, high, high.not_gt, involutive i, ↓reduceIte]
    rw [← sub_div]
    apply (div_eq_iff two).2
    ring

/-- Swapping before converting acts by the comparison sign after
converting, including the positive sign at fixed addresses. -/
theorem swapSpectrum_diagonal (swap : Index → Index)
    (involutive : Function.Involutive swap) (f : Index → K) (i : Index) :
    swapSpectrum swap (fun j => f (swap j)) i =
      swapSpectrumSign swap i * swapSpectrum swap f i := by
  rcases lt_trichotomy i (swap i) with low | fixed | high
  · simp [swapSpectrum, swapSpectrumSign, involutive i, low, low.not_gt, add_comm]
  · simp [swapSpectrum, swapSpectrumSign, ← fixed]
  · simp only [swapSpectrum, swapSpectrumSign, high, high.not_gt, involutive i, ↓reduceIte]
    ring

/-- A spectator swap preserves the two comparisons of the active pair,
so its action commutes with the active spectral conversion. -/
theorem swapSpectrum_comp_spectator (swap spectator : Index → Index)
    (commute : Function.Commute swap spectator)
    (low : ∀ i, spectator i < swap (spectator i) ↔ i < swap i)
    (high : ∀ i, swap (spectator i) < spectator i ↔ swap i < i)
    (f : Index → K) :
    swapSpectrum swap (f ∘ spectator) = swapSpectrum swap f ∘ spectator := by
  funext i
  have lowAfter : spectator i < spectator (swap i) ↔ i < swap i := by
    rw [← commute i]
    exact low i
  have highAfter : spectator (swap i) < spectator i ↔ swap i < i := by
    rw [← commute i]
    exact high i
  simp [swapSpectrum, lowAfter, highAfter, commute i]

/-- A diagonal multiplier that is constant along each active orbit
can be applied before or after the spectral conversion. -/
theorem swapSpectrum_mul_invariant (swap : Index → Index) (coeff f : Index → K)
    (constant : ∀ i, coeff (swap i) = coeff i) (i : Index) :
    swapSpectrum swap (fun j => coeff j * f j) i = coeff i * swapSpectrum swap f i := by
  simp [swapSpectrum, constant i, mul_add, mul_sub, mul_ite]

theorem swapSpectrumSign_comp_spectator (swap spectator : Index → Index)
    (high : ∀ i, swap (spectator i) < spectator i ↔ swap i < i) (i : Index) :
    (swapSpectrumSign swap (spectator i) : K) = swapSpectrumSign swap i := by
  simp [swapSpectrumSign, high i]

/-- A swap in a disjoint pair of fields preserves the active comparison. -/
structure SwapSpectator (active spectator : Index → Index) : Prop where
  commute : Function.Commute active spectator
  low : ∀ i, spectator i < active (spectator i) ↔ i < active i
  high : ∀ i, active (spectator i) < spectator i ↔ active i < i

/-- In a flattened layout, a disjoint slot swap preserves the order of
each active pair if its address displacement depends only on its own slots. -/
theorem SwapSpectator.of_address_displacement (active spectator : Index → Index)
    (rank : Index → ℤ) (rank_lt : ∀ x y, rank x < rank y ↔ x < y)
    (commute : Function.Commute active spectator)
    (displacement : ∀ i, rank (spectator (active i)) - rank (active i) =
      rank (spectator i) - rank i) :
    SwapSpectator active spectator := by
  refine ⟨commute, ?_, ?_⟩
  · intro i
    rw [← rank_lt, ← rank_lt, commute i]
    have h := displacement i
    constructor <;> intro hlt <;> linarith
  · intro i
    rw [← rank_lt, ← rank_lt, commute i]
    have h := displacement i
    constructor <;> intro hlt <;> linarith

/-- The earlier slot has larger place value, so the sign comparison
can be made from the slot values alone. -/
theorem swappedAddress_lt_iff (other left right earlier later : ℤ)
    (place_order : later < earlier) :
    other + right * earlier + left * later < other + left * earlier + right * later ↔
      right < left := by
  have hplace : 0 < earlier - later := sub_pos.mpr place_order
  have factor : (left - right) * (earlier - later) =
      (other + left * earlier + right * later) -
        (other + right * earlier + left * later) := by ring
  rw [← sub_pos, ← factor, mul_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact sub_pos.mp h
    · exact (not_lt_of_gt hplace h).elim
  · intro h
    exact Or.inl ⟨sub_pos.mpr h, hplace⟩

def simultaneousSwapSpectrum : List (Index → Index) → (Index → K) → (Index → K)
  | [], f => f
  | swap :: rest, f => swapSpectrum swap (simultaneousSwapSpectrum rest f)

def simultaneousSwapSpectrumInverse : List (Index → Index) → (Index → K) → (Index → K)
  | [], f => f
  | swap :: rest, f => simultaneousSwapSpectrumInverse rest (swapSpectrumInverse swap f)

def applySwapList : List (Index → Index) → (Index → K) → (Index → K)
  | [], f => f
  | swap :: rest, f => applySwapList rest f ∘ swap

def swapSignProduct : List (Index → Index) → Index → K
  | [], _ => 1
  | swap :: rest, i => swapSpectrumSign swap i * swapSignProduct rest i

/-- The sign supplied to the predictor is determined by the count of
swapped addresses strictly below the current address. -/
theorem swapSignProduct_eq_pow_count (swaps : List (Index → Index)) (i : Index) :
    (swapSignProduct swaps i : K) =
      (-1 : K) ^ (swaps.countP (fun swap => decide (swap i < i))) := by
  induction swaps with
  | nil => simp [swapSignProduct]
  | cons swap rest ih =>
    by_cases high : swap i < i
    · simp [swapSignProduct, swapSpectrumSign, high, ih, pow_succ, mul_comm]
    · simp [swapSignProduct, swapSpectrumSign, high, ih]

theorem simultaneousSwapSpectrum_leftInverse (swaps : List (Index → Index))
    (involutive : ∀ s ∈ swaps, Function.Involutive s) (two : (2 : K) ≠ 0) (f : Index → K) :
    simultaneousSwapSpectrumInverse swaps (simultaneousSwapSpectrum swaps f) = f := by
  induction swaps with
  | nil => rfl
  | cons swap rest ih =>
    simp only [simultaneousSwapSpectrum, simultaneousSwapSpectrumInverse]
    rw [swapSpectrum_inverse_apply swap (involutive swap (by simp)) two]
    exact ih (fun s mem => involutive s (List.mem_cons_of_mem _ mem))

theorem simultaneousSwapSpectrum_rightInverse (swaps : List (Index → Index))
    (involutive : ∀ s ∈ swaps, Function.Involutive s) (two : (2 : K) ≠ 0) (f : Index → K) :
    simultaneousSwapSpectrum swaps (simultaneousSwapSpectrumInverse swaps f) = f := by
  induction swaps generalizing f with
  | nil => rfl
  | cons swap rest ih =>
    simp only [simultaneousSwapSpectrum, simultaneousSwapSpectrumInverse]
    rw [ih (fun s mem => involutive s (List.mem_cons_of_mem _ mem)),
      swapSpectrum_apply_inverse swap (involutive swap (by simp)) two]

private theorem simultaneousSwapSpectrum_spectator
    (swaps : List (Index → Index)) (spectator : Index → Index)
    (preserves : ∀ s ∈ swaps, SwapSpectator s spectator) (f : Index → K) :
    simultaneousSwapSpectrum swaps (f ∘ spectator) =
      simultaneousSwapSpectrum swaps f ∘ spectator := by
  induction swaps with
  | nil => rfl
  | cons swap rest ih =>
    have h := preserves swap (by simp)
    simp only [simultaneousSwapSpectrum]
    rw [ih (fun s mem => preserves s (List.mem_cons_of_mem _ mem)),
      swapSpectrum_comp_spectator swap spectator h.commute h.low h.high]

private theorem swapSignProduct_spectator (swaps : List (Index → Index))
    (spectator : Index → Index) (preserves : ∀ s ∈ swaps, SwapSpectator s spectator) (i : Index) :
    (swapSignProduct swaps (spectator i) : K) = swapSignProduct swaps i := by
  induction swaps with
  | nil => rfl
  | cons swap rest ih =>
    simp only [swapSignProduct]
    rw [swapSpectrumSign_comp_spectator swap spectator (preserves swap (by simp)).high,
      ih (fun s mem => preserves s (List.mem_cons_of_mem _ mem))]

/-- In the common spectral coordinates the product of swaps acts
pointwise by the product of signs consumed by the repair table. -/
theorem simultaneousSwapSpectrum_diagonal (swaps : List (Index → Index))
    (involutive : ∀ s ∈ swaps, Function.Involutive s)
    (spectators : swaps.Pairwise (fun first later => SwapSpectator later first))
    (f : Index → K) (i : Index) :
    simultaneousSwapSpectrum swaps (applySwapList swaps f) i =
      swapSignProduct swaps i * simultaneousSwapSpectrum swaps f i := by
  induction swaps generalizing i with
  | nil => simp [simultaneousSwapSpectrum, applySwapList, swapSignProduct]
  | cons swap rest ih =>
    have h := List.pairwise_cons.mp spectators
    have inner := ih (fun s mem => involutive s (List.mem_cons_of_mem _ mem)) h.2
    simp only [simultaneousSwapSpectrum, applySwapList, swapSignProduct]
    rw [simultaneousSwapSpectrum_spectator rest swap h.1,
      show simultaneousSwapSpectrum rest (applySwapList rest f) =
          (fun j => swapSignProduct rest j * simultaneousSwapSpectrum rest f j) from funext inner]
    change swapSpectrum swap
      (fun j => swapSignProduct rest (swap j) * simultaneousSwapSpectrum rest f (swap j)) i = _
    simp only [swapSignProduct_spectator rest swap h.1]
    rw [swapSpectrum_mul_invariant swap _ _ (swapSignProduct_spectator rest swap h.1),
      swapSpectrum_diagonal swap (involutive swap (by simp))]
    ring

/-- Correct the predicted spectral multiplier before converting back to address order. -/
theorem simultaneousSwapSpectrum_repair (swaps : List (Index → Index))
    (involutive : ∀ s ∈ swaps, Function.Involutive s)
    (spectators : swaps.Pairwise (fun first later => SwapSpectator later first))
    (two : (2 : K) ≠ 0) (f : Index → K) (prediction correction : Index → K)
    (corrects : ∀ i, correction i =
      (swapSignProduct swaps i - prediction i) * simultaneousSwapSpectrum swaps f i) :
    simultaneousSwapSpectrumInverse swaps
      (fun i => prediction i * simultaneousSwapSpectrum swaps f i + correction i) =
      applySwapList swaps f := by
  have repaired :
      (fun i => prediction i * simultaneousSwapSpectrum swaps f i + correction i) =
        simultaneousSwapSpectrum swaps (applySwapList swaps f) := by
    funext i
    rw [corrects i, simultaneousSwapSpectrum_diagonal swaps involutive spectators]
    ring
  rw [repaired, simultaneousSwapSpectrum_leftInverse swaps involutive two]

/-- The repair procedure only has to supply residuals on the bad addresses. -/
theorem simultaneousSwapSpectrum_sparseRepair (swaps : List (Index → Index))
    (involutive : ∀ s ∈ swaps, Function.Involutive s)
    (spectators : swaps.Pairwise (fun first later => SwapSpectator later first))
    (two : (2 : K) ≠ 0) (f : Index → K) (prediction correction : Index → K)
    (bad : Index → Prop) [DecidablePred bad]
    (goodPrediction : ∀ i, ¬ bad i → prediction i = swapSignProduct swaps i)
    (badCorrection : ∀ i, bad i → correction i =
      (swapSignProduct swaps i - prediction i) * simultaneousSwapSpectrum swaps f i) :
    simultaneousSwapSpectrumInverse swaps
      (fun i => prediction i * simultaneousSwapSpectrum swaps f i +
        if bad i then correction i else 0) = applySwapList swaps f := by
  apply simultaneousSwapSpectrum_repair swaps involutive spectators two
  intro i
  by_cases hi : bad i
  · simp [hi, badCorrection i hi]
  · simp [hi, goodPrediction i hi]

end

#print axioms swapSpectrum_inverse_apply
#print axioms swapSpectrum_apply_inverse
#print axioms swapSpectrum_diagonal
#print axioms swapSpectrum_comp_spectator
#print axioms swapSpectrum_mul_invariant
#print axioms simultaneousSwapSpectrum_leftInverse
#print axioms simultaneousSwapSpectrum_rightInverse
#print axioms simultaneousSwapSpectrum_diagonal
#print axioms simultaneousSwapSpectrum_repair
#print axioms simultaneousSwapSpectrum_sparseRepair
#print axioms swapSpectrum_routed
#print axioms swapSpectrumInverse_routed
#print axioms swapSignProduct_eq_pow_count
#print axioms SwapSpectator.of_address_displacement
#print axioms swappedAddress_lt_iff

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
