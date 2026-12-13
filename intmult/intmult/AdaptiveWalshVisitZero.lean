/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRationalBank

/-! # Uniform zero, copy and rational scale on a positive-depth parent bank

* `parentZero_bounded`: every marked record of `p.words x` is replaced
  bit-by-bit by `false`.  Per record this map is `Easy`, and it sends
  `Dusk.mark r` to `Dusk.mark 0` (both components of the zero grain have
  value `0`, whose trip spelling is all `false`), hence the whole list
  map sends `p.words x` to `p.words (fun _ => 0)`.  Time and space are
  charged only `p.volume`, via `Parent.words_le`.

* `parentCopy_bounded`: the same words, duplicated, by `Easy.clone`.

* `parentScale_bounded`: scale by `q` as the rational MAC `0 + q • x`.
  An `Easy` preparation appends the cleared words (the zero bank) to
  `(q, p.words x)`, and `parentRationalMac_bounded` then computes
  `walshGrainMulAdd q (x j) 0` pointwise, i.e. `p.words (scaleBank i)`.
  The dominant charge is exactly the short-coefficient charge of
  `parentRationalMac_bounded`; the preparation is absorbed into the
  doubled constant. -/

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open WalshGeneratedPhysical LevelRecursion

noncomputable section

/-- Replacing every bit of a marked record by `false`. -/
def clearPair : Dusk.Pair → Dusk.Pair :=
  fun r => (r.1.map (fun _ => false), r.2.map (fun _ => false))

private theorem clearPair_easy : Easy clearPair := by
  have hw : Easy (fun w : List Bool => w.map (fun _ => false)) :=
    (Easy.const false).mapping
  exact (Easy.fst.compose hw).pair (Easy.snd.compose hw)

private theorem clearList_easy : Easy (List.map clearPair) :=
  clearPair_easy.mapping

/-- The binary spelling of `0` is all `false`. -/
private theorem phrase_zero (m : ℕ) : Bits.phrase m 0 = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Bits.phrase, ih, List.replicate_succ]

private theorem trip_zero {w : ℕ} :
    Dusk.trip (0 : Dusk.day w) = List.replicate (w + 1) false := by
  simp [Dusk.trip, phrase_zero]

private theorem mark_zero {w : ℕ} :
    Dusk.mark (0 : Dusk.Grain w) =
      (List.replicate (w + 1) false, List.replicate (w + 1) false) := by
  simp [Dusk.mark, trip_zero]

private theorem clearPair_mark {w : ℕ} (r : Dusk.Grain w) :
    clearPair (Dusk.mark r) = Dusk.mark (0 : Dusk.Grain w) := by
  rw [mark_zero]
  unfold clearPair Dusk.mark
  simp

/-- Clearing every record of `p.words x` gives the words of the zero bank. -/
theorem clearWords_eq (p : Parent) (x : p.Bank) :
    (p.words x).map clearPair = p.words (fun _ => 0) := by
  have h : ∀ j, clearPair (Dusk.mark (x j)) = Dusk.mark (0 : Dusk.Grain (componentBits p.k)) :=
    fun j => clearPair_mark (x j)
  unfold Parent.words
  rw [List.map_ofFn]
  congr 1
  funext j
  exact h j

/-- Input family for the zero and copy commands: a parent and its bank. -/
abbrev WordInput := Σ p : Parent, p.Bank

/-- Uniform zero command on `p.words x`: replace every bit by `false`.
Time `p.volume`, space `2 * p.volume` (the factor two is the input count
plus the linear `Easy` budget, both charged to `p.volume`). -/
theorem parentZero_bounded :
    BoundedTask
      (fun i : WordInput => i.1.volume)
      (fun i : WordInput => 2 * i.1.volume)
      (fun i : WordInput => send (i.1.words i.2))
      (fun i : WordInput => send (i.1.words (fun _ => 0))) := by
  have h := (BoundedTask.of_time clearList_easy).on
    (fun i : WordInput => i.1.words i.2)
  refine (h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (clearWords_eq i.1 i.2))).mono ?_ ?_
  · intro i
    exact i.1.words_le i.2
  · intro i
    have hs := i.1.words_le i.2
    change (send (i.1.words i.2)).count + size (i.1.words i.2) ≤ 2 * i.1.volume
    change size (i.1.words i.2) + size (i.1.words i.2) ≤ 2 * i.1.volume
    omega

/-- Uniform copy command on `p.words x`: duplicate the words.
Time `p.volume`, space `2 * p.volume`. -/
theorem parentCopy_bounded :
    BoundedTask
      (fun i : WordInput => i.1.volume)
      (fun i : WordInput => 2 * i.1.volume)
      (fun i : WordInput => send (i.1.words i.2))
      (fun i : WordInput => send (i.1.words i.2, i.1.words i.2)) := by
  have h := (BoundedTask.of_time (Easy.clone (X := List Dusk.Pair))).on
    (fun i : WordInput => i.1.words i.2)
  refine h.mono ?_ ?_
  · intro i
    exact i.1.words_le i.2
  · intro i
    have hs := i.1.words_le i.2
    change (send (i.1.words i.2)).count + size (i.1.words i.2) ≤ 2 * i.1.volume
    change size (i.1.words i.2) + size (i.1.words i.2) ≤ 2 * i.1.volume
    omega

/-- Input family for scaling: a parent, a coefficient and one bank. -/
abbrev ScaleInput := Σ p : Parent, HermiteFraction × p.Bank

/-- The scaled bank `j ↦ walshGrainMulAdd q (x j) 0`, i.e. `0 + q • x`. -/
def scaleBank (i : ScaleInput) : i.1.Bank :=
  fun j => walshGrainMulAdd i.2.1 (i.2.2 j) 0

/-- Encoded size of a Hermite fraction against its short coefficient width. -/
private theorem fraction_size_le (q : HermiteFraction) :
    size q ≤ 2 * coeffWidth q + 3 := by
  have h : size q = 2 * q.1.2.length + 2 * q.2.length + 5 := by
    rw [size_prod, Grid.sign_area, Bits.size_word]
    simp only [Grid.dept]
    omega
  unfold coeffWidth at *
  omega

private theorem scaled_prep_le (i : ScaleInput) :
    size (i.2.1, i.1.words i.2.2) ≤ i.1.volume + 2 * coeffWidth i.2.1 + 4 := by
  rw [size_prod]
  dsimp only
  have hq := fraction_size_le i.2.1
  have hw := i.1.words_le i.2.2
  omega

/-- Uniform scale-by-`q` command, executed as the rational MAC
`0 + q • x` through `parentRationalMac_bounded` with the accumulator bank
given by the cleared (zero) words.  The time is twice the MAC charge
`1000000 * p.volume * (b+1) * (b+1)` (the `Easy` preparation is absorbed)
and the space is the MAC space `1000000 * p.volume * (b+1)`, for
`b = coeffWidth q`. -/
theorem parentScale_bounded :
    BoundedTask
      (fun i : ScaleInput =>
        2000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1))
      (fun i : ScaleInput => 1000000 * i.1.volume * (coeffWidth i.2.1 + 1))
      (fun i : ScaleInput => send (i.2.1, i.1.words i.2.2))
      (fun i : ScaleInput => send (i.1.words (scaleBank i))) := by
  -- Easy preparation: `(q, words) ↦ (q, words, cleared words)`.
  have prepEasy : Easy (fun iw : HermiteFraction × List Dusk.Pair =>
      (iw.1, iw.2, iw.2.map clearPair)) :=
    Easy.fst.pair (Easy.snd.pair (Easy.snd.compose clearList_easy))
  have prep := (BoundedTask.of_time prepEasy).on
    (fun i : ScaleInput => (i.2.1, i.1.words i.2.2))
  -- The same preparation, conformed to feed the MAC with the zero bank.
  have prep' : BoundedTask
      (fun i : ScaleInput => size (i.2.1, i.1.words i.2.2))
      (fun i : ScaleInput => (send (i.2.1, i.1.words i.2.2)).count +
        size (i.2.1, i.1.words i.2.2))
      (fun i : ScaleInput => send (i.2.1, i.1.words i.2.2))
      (fun i : ScaleInput => send (i.2.1, i.1.words i.2.2, i.1.words (fun _ => 0))) :=
    prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i : ScaleInput => by simp [clearWords_eq i.1 i.2.2])
  have mac := parentRationalMac_bounded.on
    (fun i : ScaleInput =>
      (⟨i.1, i.2.1, i.2.2, fun _ => 0⟩ : MacInput))
  have mac' : BoundedTask
      (fun i : ScaleInput => 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) *
        (coeffWidth i.2.1 + 1))
      (fun i : ScaleInput => 1000000 * i.1.volume * (coeffWidth i.2.1 + 1))
      (fun i : ScaleInput => send (i.2.1, i.1.words i.2.2, i.1.words (fun _ => 0)))
      (fun i : ScaleInput => send (i.1.words (scaleBank i))) :=
    mac.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i : ScaleInput => congrArg send rfl)
  have run := prep'.compose mac'
  refine run.mono ?_ ?_
  · intro i
    have hvol : 1 ≤ i.1.volume := by simp [Parent.volume]
    have hprep := scaled_prep_le i
    have key : i.1.volume + 2 * coeffWidth i.2.1 + 4 ≤
        1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) := by
      have h1 : i.1.volume + 2 * coeffWidth i.2.1 + 4 ≤
          i.1.volume * (2 * coeffWidth i.2.1 + 5) := by
        have e1 : i.1.volume * (2 * coeffWidth i.2.1 + 5) =
            i.1.volume + i.1.volume * (2 * coeffWidth i.2.1 + 4) := by ring
        have e2 : 2 * coeffWidth i.2.1 + 4 ≤
            i.1.volume * (2 * coeffWidth i.2.1 + 4) :=
          Nat.le_mul_of_pos_left _ hvol
        omega
      have h2 : i.1.volume * (2 * coeffWidth i.2.1 + 5) ≤
          i.1.volume * (6 * (coeffWidth i.2.1 + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : i.1.volume * (6 * (coeffWidth i.2.1 + 1)) ≤
          1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) := by
        calc i.1.volume * (6 * (coeffWidth i.2.1 + 1))
            = (i.1.volume * (coeffWidth i.2.1 + 1)) * 6 := by ring
          _ ≤ (i.1.volume * (coeffWidth i.2.1 + 1)) *
              (1000000 * (coeffWidth i.2.1 + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) *
              (coeffWidth i.2.1 + 1) := by ring
      exact h1.trans (h2.trans h3)
    have heq : 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) +
          1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) =
        2000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) := by ring
    omega
  · intro i
    have hvol : 1 ≤ i.1.volume := by simp [Parent.volume]
    have hprep := scaled_prep_le i
    have key : 2 * (i.1.volume + 2 * coeffWidth i.2.1 + 4) ≤
        1000000 * i.1.volume * (coeffWidth i.2.1 + 1) := by
      have h1 : i.1.volume + 2 * coeffWidth i.2.1 + 4 ≤
          i.1.volume * (2 * coeffWidth i.2.1 + 5) := by
        have e1 : i.1.volume * (2 * coeffWidth i.2.1 + 5) =
            i.1.volume + i.1.volume * (2 * coeffWidth i.2.1 + 4) := by ring
        have e2 : 2 * coeffWidth i.2.1 + 4 ≤
            i.1.volume * (2 * coeffWidth i.2.1 + 4) :=
          Nat.le_mul_of_pos_left _ hvol
        omega
      have h2 : i.1.volume * (2 * coeffWidth i.2.1 + 5) ≤
          i.1.volume * (6 * (coeffWidth i.2.1 + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 * (i.1.volume * (6 * (coeffWidth i.2.1 + 1))) ≤
          1000000 * i.1.volume * (coeffWidth i.2.1 + 1) := by
        calc 2 * (i.1.volume * (6 * (coeffWidth i.2.1 + 1)))
            = (i.1.volume * (coeffWidth i.2.1 + 1)) * 12 := by ring
          _ ≤ (i.1.volume * (coeffWidth i.2.1 + 1)) * 1000000 :=
            Nat.mul_le_mul_left _ (by norm_num)
          _ = 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) := by ring
      omega
    rw [max_le_iff]
    constructor
    · change (send (i.2.1, i.1.words i.2.2)).count +
          size (i.2.1, i.1.words i.2.2) ≤ _
      change size (i.2.1, i.1.words i.2.2) + size (i.2.1, i.1.words i.2.2) ≤ _
      omega
    · exact le_rfl

#print axioms parentZero_bounded
#print axioms parentCopy_bounded
#print axioms parentScale_bounded

end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
