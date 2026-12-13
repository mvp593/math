/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun
import AdaptiveWalshMomentScan

/-! # Uniform bounded rational MAC on a positive-depth parent bank

Reused existing tasks (no new arithmetic):

* `AdaptiveTape.walshMomentScan_records` identifies the actual pointwise
  rounded MAC `walshMomentScan (q,(mark∘x,mark∘a))` with
  `List.ofFn (fun j => Dusk.mark (walshGrainMulAdd q (x j) (a j)))`, i.e.
  with `Parent.words` of the pointwise bank
  `fun j => walshGrainMulAdd q (x j) (a j)`.  This is the same rounded
  record operation as the private `bankMac` step of
  `AdaptiveWalshScheduledDescriptorFilm` (stated there for a constant
  exact rational at one fixed geometry); here the coefficient is the
  arbitrary encoded `HermiteFraction` supplied in the input.
* `AdaptiveTape.walshMomentScan_volume`, whose proof goes through
  `walshFixedPointScan_bounded` / `walshPackedMulAdd_bounded` /
  `walshRationalMulAdd_bounded` (`AdaptiveWalshRationalRecord`), gives
  time `(16384*b+8) * V'` and space `16392 * V'` for
  `b = q.1.2.length + q.2.length + 1` (the short coefficient encoding
  width: numerator word plus denominator word) and
  `V' = (m+1) * (768*k + 2*b + 52)`, `m = count (A k) s`.

`Parent` already carries `hl : 0 < s.level`, i.e. positive depth, and
`p.volume = count (A p.k) p.s * (384*p.k+24) + 1`.

## Explicit uniform budget

Indexing over the sigma type of *all* parents, coefficients and banks
(so the command and its constant are uniform in `k`, the shape, the
coefficient and the banks), with `b` as above:

* time  `≤ 1000000 * p.volume * (b+1) * (b+1)`
* space `≤ 1000000 * p.volume * (b+1)`

i.e. linear in the parent volume times a polynomial (degree two /
one) in the short coefficient encoding size, with uniform constants.
The key estimate is `V' ≤ 56 * p.volume * (b+1)`, using
`1 ≤ m` (from `Shape.pref_pos`/`suff_pos`), `m+1 ≤ p.volume` and
`m+1 ≤ 2*m`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open WalshGeneratedPhysical LevelRecursion

noncomputable section

/-- Short coefficient encoding width: numerator length + denominator
length + 1. -/
def coeffWidth (q : HermiteFraction) : ℕ := q.1.2.length + q.2.length + 1

/-- Input family: a positive-depth parent, one encoded rational
coefficient, and the two banks it acts on. -/
abbrev MacInput := Σ p : Parent, HermiteFraction × p.Bank × p.Bank

/-- The pointwise rounded rational MAC bank. -/
def macBank (i : MacInput) : i.1.Bank :=
  fun j => walshGrainMulAdd i.2.1 (i.2.2.1 j) (i.2.2.2 j)

/-- Positive bank length at any parent shape. -/
private theorem count_pos (p : Parent) : 0 < count (A p.k) p.s := by
  unfold count PhysicalWalshNode.inner
  exact Nat.mul_pos p.s.pref_pos
    (Nat.mul_pos (by positivity) p.s.suff_pos)

/-- Volume dominates `count+1` and `count*(384k+24)`. -/
private theorem volume_ge (p : Parent) :
    count (A p.k) p.s + 1 ≤ p.volume ∧
    count (A p.k) p.s * (384 * p.k) ≤ p.volume := by
  unfold Parent.volume
  have h1 : count (A p.k) p.s ≤ count (A p.k) p.s * (384 * p.k + 24) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : count (A p.k) p.s * (384 * p.k) ≤
      count (A p.k) p.s * (384 * p.k + 24) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The scan volume `V'` is at most `56 * volume * (b+1)`. -/
private theorem scanVolume_le (i : MacInput) :
    (count (A i.1.k) i.1.s + 1) *
      (768 * i.1.k + 2 * coeffWidth i.2.1 + 52) ≤
    56 * i.1.volume * (coeffWidth i.2.1 + 1) := by
  obtain ⟨hv1, hv2⟩ := volume_ge i.1
  have hmpos : 1 ≤ count (A i.1.k) i.1.s := count_pos i.1
  have hfirst :
      (count (A i.1.k) i.1.s + 1) * (768 * i.1.k) ≤
      4 * i.1.volume * (coeffWidth i.2.1 + 1) := by
    calc
      (count (A i.1.k) i.1.s + 1) * (768 * i.1.k)
          ≤ (2 * count (A i.1.k) i.1.s) * (768 * i.1.k) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (count (A i.1.k) i.1.s * (384 * i.1.k)) := by ring
      _ ≤ 4 * i.1.volume := Nat.mul_le_mul_left 4 hv2
      _ ≤ 4 * i.1.volume * (coeffWidth i.2.1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
  have hsecond :
      (count (A i.1.k) i.1.s + 1) * (2 * coeffWidth i.2.1 + 52) ≤
      52 * i.1.volume * (coeffWidth i.2.1 + 1) := by
    calc
      (count (A i.1.k) i.1.s + 1) * (2 * coeffWidth i.2.1 + 52)
          ≤ i.1.volume * (2 * coeffWidth i.2.1 + 52) :=
        Nat.mul_le_mul_right _ hv1
      _ ≤ i.1.volume * (52 * (coeffWidth i.2.1 + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 52 * i.1.volume * (coeffWidth i.2.1 + 1) := by ring
  have hsplit :
      (count (A i.1.k) i.1.s + 1) *
        (768 * i.1.k + 2 * coeffWidth i.2.1 + 52) =
      (count (A i.1.k) i.1.s + 1) * (768 * i.1.k) +
        (count (A i.1.k) i.1.s + 1) * (2 * coeffWidth i.2.1 + 52) := by ring
  rw [hsplit]
  have h := Nat.add_le_add hfirst hsecond
  have heq : 4 * i.1.volume * (coeffWidth i.2.1 + 1) +
        52 * i.1.volume * (coeffWidth i.2.1 + 1) =
      56 * i.1.volume * (coeffWidth i.2.1 + 1) := by ring
  omega

/-- Uniform bounded command for the full parent-bank rational MAC:
`(q, Parent.words x, Parent.words a) ↦ Parent.words (macBank)`. -/
theorem parentRationalMac_bounded :
    BoundedTask
      (fun i : MacInput => 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1))
      (fun i : MacInput => 1000000 * i.1.volume * (coeffWidth i.2.1 + 1))
      (fun i : MacInput => send (i.2.1, i.1.words i.2.2.1, i.1.words i.2.2.2))
      (fun i : MacInput => send (i.1.words (macBank i))) := by
  have scan := walshMomentScan_volume
    (fun i : MacInput => i.1.k)
    (fun i : MacInput => count (A i.1.k) i.1.s)
    (fun i : MacInput => i.2.1)
    (fun i : MacInput => i.2.2.1)
    (fun i : MacInput => i.2.2.2)
  have hin : ∀ i : MacInput,
      (i.2.1, (List.ofFn (fun j => Dusk.mark (i.2.2.1 j)),
        List.ofFn (fun j => Dusk.mark (i.2.2.2 j)))) =
      (i.2.1, i.1.words i.2.2.1, i.1.words i.2.2.2) := fun _ => rfl
  have hout : ∀ i : MacInput,
      walshMomentScan (i.2.1, (List.ofFn (fun j => Dusk.mark (i.2.2.1 j)),
        List.ofFn (fun j => Dusk.mark (i.2.2.2 j)))) =
      i.1.words (macBank i) :=
    fun i => walshMomentScan_records i.2.1 i.2.2.1 i.2.2.2
  have run := scan.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (hin i)) (fun i => congrArg send (hout i))
  refine run.mono ?_ ?_
  · intro i
    have hfac : 16384 * coeffWidth i.2.1 + 8 ≤ 16392 * (coeffWidth i.2.1 + 1) := by
      omega
    have hprod := Nat.mul_le_mul hfac (scanVolume_le i)
    refine hprod.trans ?_
    calc
      16392 * (coeffWidth i.2.1 + 1) * (56 * i.1.volume * (coeffWidth i.2.1 + 1))
          = 917952 * (i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1)) := by
        ring
      _ ≤ 1000000 * (i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1)) :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ = 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) * (coeffWidth i.2.1 + 1) := by
        ring
  · intro i
    refine (Nat.mul_le_mul_left 16392 (scanVolume_le i)).trans ?_
    calc
      16392 * (56 * i.1.volume * (coeffWidth i.2.1 + 1))
          = 917952 * (i.1.volume * (coeffWidth i.2.1 + 1)) := by ring
      _ ≤ 1000000 * (i.1.volume * (coeffWidth i.2.1 + 1)) :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ = 1000000 * i.1.volume * (coeffWidth i.2.1 + 1) := by ring

#print axioms parentRationalMac_bounded

end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
