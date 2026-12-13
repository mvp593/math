/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import ChartBatch
import AdaptiveNativeFieldScan
import AdaptiveNativeLinearMulJoin

set_option maxHeartbeats 1600000

/-!
# Native tile stock: reblocking a flat record stream into a uniform bank

Input type `TileStockInput`: a pair `((tp, tb, ts), flat)` where `tp`
is the tally of `P` prefixes, `tb` of `b` digits per prefix, `ts` of
`S` records per digit, `flat : List (List Word)` is the flat record
stream, and admissibility is `0 < P`, `0 < b`, `0 < S` and
`flat.length = P * b * S`.

Output: `tileBank`, the bank of `P` prefixes, each with `b` digits,
each digit with `S` records, in flat order.

Construction (`BoundedTask`, time and space `≤ 100 * (size input + 1)`
per stage, hence linear in the input size after one final `bound`):

1. `linearTallyMul (tp, tb)` (`linearTallyMul_bounded_ex`) computes the
   unary `P*b` at output-linear cost
   `20 * (size (tp,tb) + size (tally (P*b)) + 1)`; its length is
   `b * P` (`linearTallyMul_length`), and `P*b ≤ flat.length`, so this
   is linear in the input.
2. First `segmentUniformBlocks_bounded` (width `S`): `flat` becomes
   `blocksOfS`, `P*b` blocks of `S` records.
3. Second `segmentUniformBlocks_bounded` (width `b`): `blocksOfS`
   becomes `tileBank`, `P` blocks of `b` blocks.

The header pair `(tp, tb)` is parked (via `boundedTask_left` and an
`Easy` clone/rearrangement) across the product and first segmentation
so that it can serve as the tree header of the second segmentation.
Exact readback: `(tileBank p).flatten.flatten = p.val.2`, so the bank
is inverted by flattening twice.
-/

namespace AdaptiveTape.NativeTileStock

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_length
  linearTallyMul_bounded_ex)

/-- Input: tallies for `P` prefixes, `b` digits, `S` records, and the
flat record stream with `flat.length = P * b * S`, all counts positive. -/
abbrev TileStockInput :=
  { p : (Tally × Tally × Tally) × List (List Word) //
    0 < p.1.1.length ∧ 0 < p.1.2.1.length ∧ 0 < p.1.2.2.length ∧
      p.2.length = p.1.1.length * p.1.2.1.length * p.1.2.2.length }

/-- The unary product `P * b` (length `b * P`), via the output-linear leaf. -/
def prodTally (p : TileStockInput) : Tally :=
  linearTallyMul (p.val.1.1, p.val.1.2.1)

/-- First segmentation: `P*b` blocks of `S` records. -/
def blocksOfS (p : TileStockInput) : List (List (List Word)) :=
  (Piecework.segment
    (List.replicate (p.val.1.1.length * p.val.1.2.1.length)
      (tally p.val.1.2.2.length)) p.val.2).1

/-- The output bank: `P` prefixes of `b` digits of `S` records. -/
def tileBank (p : TileStockInput) : List (List (List (List Word))) :=
  (Piecework.segment
    (List.replicate p.val.1.1.length (tally p.val.1.2.1.length))
    (blocksOfS p)).1

/-!## §1. Generic replicate-segment shape and readback -/

private theorem segment_step {A : Type*} (w k : ℕ) (l : List A) :
    Piecework.segment (List.replicate (k + 1) (tally w)) l =
      (l.take w ::
        (Piecework.segment (List.replicate k (tally w)) (l.drop w)).1,
       (Piecework.segment (List.replicate k (tally w)) (l.drop w)).2) := by
  rw [List.replicate_succ]
  simp [Piecework.segment, cutLists, tally_length]

theorem segment_replicate_shape {A : Type*} (w k : ℕ) (l : List A)
    (hl : l.length = k * w) :
    ((Piecework.segment (List.replicate k (tally w)) l).1).length = k ∧
      ∀ row ∈ (Piecework.segment (List.replicate k (tally w)) l).1,
        row.length = w := by
  induction k generalizing l with
  | zero =>
    simp only [Nat.zero_mul] at hl
    have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => simp at hl
    simp [hl0, Piecework.segment]
  | succ k ih =>
    have hw : w ≤ l.length := by
      rw [hl]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have hdrop : (l.drop w).length = k * w := by
      rw [List.length_drop, hl, Nat.succ_mul]
      omega
    rw [segment_step]
    obtain ⟨hlen', hrows⟩ := ih (l.drop w) hdrop
    refine ⟨by simp [hlen'], ?_⟩
    intro row hrow
    simp only [List.mem_cons] at hrow
    rcases hrow with rfl | hmem
    · exact List.length_take_of_le hw
    · exact hrows row hmem

theorem flatten_segment_replicate {A : Type*} (w k : ℕ) (l : List A)
    (hl : l.length = k * w) :
    ((Piecework.segment (List.replicate k (tally w)) l).1).flatten = l := by
  induction k generalizing l with
  | zero =>
    simp only [Nat.zero_mul] at hl
    have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => simp at hl
    simp [hl0, Piecework.segment]
  | succ k ih =>
    have hdrop : (l.drop w).length = k * w := by
      rw [List.length_drop, hl, Nat.succ_mul]
      omega
    rw [segment_step]
    simp only [List.flatten_cons]
    rw [ih (l.drop w) hdrop, List.take_append_drop]

/-!## §2. Exact shape and readback for the tile stock -/

theorem blocksOfS_shape (p : TileStockInput) :
    (blocksOfS p).length = p.val.1.1.length * p.val.1.2.1.length ∧
      ∀ row ∈ blocksOfS p, row.length = p.val.1.2.2.length :=
  segment_replicate_shape _ _ _ p.property.2.2.2

theorem blocksOfS_flatten (p : TileStockInput) :
    (blocksOfS p).flatten = p.val.2 :=
  flatten_segment_replicate _ _ _ p.property.2.2.2

theorem tileBank_shape (p : TileStockInput) :
    (tileBank p).length = p.val.1.1.length ∧
      ∀ dig ∈ tileBank p, dig.length = p.val.1.2.1.length ∧
        ∀ row ∈ dig, row.length = p.val.1.2.2.length := by
  obtain ⟨hlen, hrows⟩ :=
    segment_replicate_shape p.val.1.2.1.length p.val.1.1.length (blocksOfS p)
      (blocksOfS_shape p).1
  refine ⟨hlen, fun dig hdig => ⟨hrows dig hdig, fun row hrow => ?_⟩⟩
  have hmem : row ∈ blocksOfS p := by
    have hflat : (tileBank p).flatten = blocksOfS p :=
      flatten_segment_replicate _ _ _ (blocksOfS_shape p).1
    rw [← hflat]
    exact List.mem_flatten.mpr ⟨dig, hdig, hrow⟩
  exact (blocksOfS_shape p).2 row hmem

theorem tileBank_flatten (p : TileStockInput) :
    (tileBank p).flatten = blocksOfS p :=
  flatten_segment_replicate _ _ _ (blocksOfS_shape p).1

/-- **Exact readback:** flattening the bank twice recovers the flat stream. -/
theorem tileBank_flatten_flatten (p : TileStockInput) :
    (tileBank p).flatten.flatten = p.val.2 := by
  rw [tileBank_flatten, blocksOfS_flatten]

/-!## §3. Size facts -/

private theorem tally_self (t : Tally) : tally t.length = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    have hx : x = () := Subsingleton.elim x ()
    subst hx
    show List.replicate (t.length + 1) () = () :: t
    rw [List.replicate_succ]
    exact congrArg (List.cons ()) ih

theorem prodTally_length (p : TileStockInput) :
    (prodTally p).length = p.val.1.2.1.length * p.val.1.1.length :=
  linearTallyMul_length _

theorem prodTally_eq (p : TileStockInput) :
    prodTally p = tally (p.val.1.2.1.length * p.val.1.1.length) := by
  rw [← tally_self (prodTally p), prodTally_length]

private theorem list_length_le_size {A : Type*} [Codec A] (l : List A) :
    l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, size_cons]
    omega

private theorem count_eq_size {A : Type*} [Codec A] (x : A) : (send x).count = size x := rfl

private theorem size_eq_flatten_add {A : Type*} [Codec A] (xs : List (List A)) :
    size xs = size xs.flatten + 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := size_append_right x xs.flatten
    simp only [List.flatten_cons, size_cons, List.length_cons]
    omega

/-- Common linear facts about an admissible input, for the stage bounds. -/
private theorem stock_facts (p : TileStockInput) :
    size (p.val.1.1, p.val.1.2.1) ≤ size p.val ∧
    size (prodTally p) ≤ 2 * size p.val ∧
    size (blocksOfS p) ≤ 3 * size p.val ∧
    size (tileBank p) ≤ 4 * size p.val ∧
    size (tally p.val.1.2.2.length) ≤ 2 * size p.val ∧
    size (tally p.val.1.2.1.length) ≤ 2 * size p.val := by
  obtain ⟨hP, hb, hS, hlen⟩ := p.property
  have hflatlen : p.val.1.1.length * p.val.1.2.1.length ≤ p.val.2.length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_right _ hS
  have hlen_le : p.val.2.length ≤ size p.val.2 := list_length_le_size _
  have hflat2 : 2 * p.val.2.length + 1 ≤ size p.val.2 := by
    induction p.val.2 with
    | nil => simp
    | cons r rs ih =>
      have hr := size_pos r
      simp only [List.length_cons, size_cons] at ih ⊢
      omega
  have hsize : size p.val = size p.val.1.1 + size p.val.1.2.1 +
      size p.val.1.2.2 + size p.val.2 + 3 := by
    simp only [size_prod]
    omega
  have htsize : size (tally p.val.1.2.2.length) = 2 * p.val.1.2.2.length + 1 := by
    rw [size_tally, tally_length]
  have hbsize : size (tally p.val.1.2.1.length) = 2 * p.val.1.2.1.length + 1 := by
    rw [size_tally, tally_length]
  have hSle : p.val.1.2.2.length ≤ p.val.2.length := by
    rw [hlen]
    have h1 : p.val.1.2.2.length ≤ p.val.1.2.1.length * p.val.1.2.2.length :=
      Nat.le_mul_of_pos_left _ hb
    have h2 : p.val.1.2.1.length * p.val.1.2.2.length ≤
        (p.val.1.1.length * p.val.1.2.1.length) * p.val.1.2.2.length :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hP)
    omega
  have hble : p.val.1.2.1.length ≤ p.val.2.length := by
    rw [hlen]
    have h1 : p.val.1.2.1.length ≤ p.val.1.1.length * p.val.1.2.1.length :=
      Nat.le_mul_of_pos_left _ hP
    have h2 : p.val.1.1.length * p.val.1.2.1.length ≤
        (p.val.1.1.length * p.val.1.2.1.length) * p.val.1.2.2.length :=
      Nat.le_mul_of_pos_right _ hS
    omega
  have hprodlen : (prodTally p).length ≤ p.val.2.length := by
    rw [prodTally_length, Nat.mul_comm]
    exact hflatlen
  have hprodsize : size (prodTally p) = 2 * (prodTally p).length + 1 := by
    rw [size_tally]
  have hblocks : size (blocksOfS p) = size p.val.2 +
      2 * (p.val.1.1.length * p.val.1.2.1.length) := by
    rw [size_eq_flatten_add, blocksOfS_flatten, (blocksOfS_shape p).1]
  have htile : size (tileBank p) = size (blocksOfS p) + 2 * p.val.1.1.length := by
    rw [size_eq_flatten_add, tileBank_flatten, (tileBank_shape p).1]
  have hPle : p.val.1.1.length ≤ p.val.2.length := by
    rw [hlen]
    have h1 : p.val.1.1.length ≤ p.val.1.1.length * p.val.1.2.1.length :=
      Nat.le_mul_of_pos_right _ hb
    have h2 : p.val.1.1.length * p.val.1.2.1.length ≤
        (p.val.1.1.length * p.val.1.2.1.length) * p.val.1.2.2.length :=
      Nat.le_mul_of_pos_right _ hS
    omega
  have hPle2 : p.val.1.1.length ≤ size p.val := by
    have := hPle.trans hlen_le
    omega
  have hsz : size p.val = size p.val.1 + size p.val.2 + 1 := size_prod _
  have hp1 : size p.val.1 =
      size p.val.1.1 + size p.val.1.2.1 + size p.val.1.2.2 + 2 := by
    simp only [size_prod]; omega
  have htile4 : size (tileBank p) ≤ 4 * size p.val := by
    have h1 : size (tileBank p) ≤ size p.val.2 + 2 * (p.val.1.1.length * p.val.1.2.1.length) +
        2 * p.val.1.1.length := by omega
    have h2 : p.val.1.1.length * p.val.1.2.1.length ≤ size p.val.2 :=
      hflatlen.trans hlen_le
    have h3 : p.val.1.1.length ≤ size p.val.2 := hPle.trans hlen_le
    have h4 : size p.val.2 ≤ size p.val := by
      rw [hsz]; omega
    omega
  have hblocks3 : size (blocksOfS p) ≤ 3 * size p.val := by
    have h2 : p.val.1.1.length * p.val.1.2.1.length ≤ size p.val.2 :=
      hflatlen.trans hlen_le
    have h4 : size p.val.2 ≤ size p.val := by
      rw [hsz]; omega
    omega
  refine ⟨by simp only [size_prod]; omega, by omega, hblocks3, htile4,
    by omega, by omega⟩

/-!## §4. The bounded task -/

/-- **Tile stock is a `BoundedTask` at linear time and space.**
From `((tally P, tally b, tally S), flat)` with `flat.length = P*b*S`
(all counts positive) to the bank of `P` prefixes of `b` digits of
`S` records, with time and space `size input` (up to the uniform
constant packaged in `BoundedTask`).  The unary product `P*b` is
computed by `linearTallyMul` at output-linear cost; the flat stream
is segmented twice by `segmentUniformBlocks_bounded` (first `P*b`
blocks of width `S`, then `P` blocks of width `b`), with the header
pair parked across the first stages. -/
theorem tileStock_bounded:
    BoundedTask (fun p : TileStockInput => size p.val)
      (fun p : TileStockInput => size p.val)
      (fun p => send p.val) (fun p => send (tileBank p)) := by
  obtain ⟨tm, rm, hmul, htm, hrm⟩ := linearTallyMul_bounded_ex
  -- Stage 0: clone the header pair, Easy rearrangement.
  have e0 : Easy (fun q : (Tally × Tally × Tally) × List (List Word) =>
      ((q.1.1, q.1.2.1), ((q.1.1, q.1.2.1), (q.1.2.2, q.2)))) := by fun_prop
  have st0u := BoundedTask.of_time (e0.on (fun p : TileStockInput => p.val))
  have st0 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send p.val)
      (fun p => send ((p.val.1.1, p.val.1.2.1),
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2)))) :=
    st0u.mono (fun p => by omega)
      (fun p => by simp only [count_eq_size]; omega)
  -- Stage 1: unary product, header pair parked.
  have mulOn := hmul.on (fun p : TileStockInput => (p.val.1.1, p.val.1.2.1))
  have mulLeft := boundedTask_left mulOn
    (fun p : TileStockInput => send ((p.val.1.1, p.val.1.2.1),
      (p.val.1.2.2, p.val.2)))
  have st1u : BoundedTask (fun p : TileStockInput => tm (p.val.1.1, p.val.1.2.1))
      (fun p : TileStockInput => rm (p.val.1.1, p.val.1.2.1) +
        size ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2)))
      (fun p => send ((p.val.1.1, p.val.1.2.1),
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2))))
      (fun p => send (prodTally p,
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2)))) :=
    mulLeft.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have st1 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send ((p.val.1.1, p.val.1.2.1),
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2))))
      (fun p => send (prodTally p,
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2)))) := by
    refine st1u.mono (fun p => ?_) (fun p => ?_)
    · have h1 := htm (p.val.1.1, p.val.1.2.1)
      have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hfexp : size (p.val.1.1, p.val.1.2.1) =
          size p.val.1.1 + size p.val.1.2.1 + 1 := size_prod _
      have hprod : size (linearTallyMul (p.val.1.1, p.val.1.2.1)) = size (prodTally p) := rfl
      omega
    · have h2 := hrm (p.val.1.1, p.val.1.2.1)
      have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hfexp : size (p.val.1.1, p.val.1.2.1) =
          size p.val.1.1 + size p.val.1.2.1 + 1 := size_prod _
      have hprod : size (linearTallyMul (p.val.1.1, p.val.1.2.1)) = size (prodTally p) := rfl
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
  -- Stage 2: rearrange to the first segmentation input, pair parked.
  have e1 : Easy (fun q : Tally × (Tally × Tally) × (Tally × List (List Word)) =>
      (((q.1, q.2.2.1), q.2.2.2), q.2.1)) := by fun_prop
  have st2u := BoundedTask.of_time (e1.on
    (fun p : TileStockInput => (prodTally p,
      ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2)))))
  have st2 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send (prodTally p,
        ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2))))
      (fun p => send (((prodTally p, p.val.1.2.2), p.val.2),
        (p.val.1.1, p.val.1.2.1))) := by
    refine st2u.mono (fun p => ?_) (fun p => ?_)
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hexp : size (prodTally p, ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2))) =
          size (prodTally p) + size p.val.1.1 + size p.val.1.2.1 +
            size p.val.1.2.2 + size p.val.2 + 4 := by
        simp only [size_prod]; omega
      have hexp2 : size (((prodTally p, p.val.1.2.2), p.val.2), (p.val.1.1, p.val.1.2.1)) =
          size (prodTally p) + size p.val.1.1 + size p.val.1.2.1 +
            size p.val.1.2.2 + size p.val.2 + 4 := by
        simp only [size_prod]; omega
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hexp : size (prodTally p, ((p.val.1.1, p.val.1.2.1), (p.val.1.2.2, p.val.2))) =
          size (prodTally p) + size p.val.1.1 + size p.val.1.2.1 +
            size p.val.1.2.2 + size p.val.2 + 4 := by
        simp only [size_prod]; omega
      have hexp2 : size (((prodTally p, p.val.1.2.2), p.val.2), (p.val.1.1, p.val.1.2.1)) =
          size (prodTally p) + size p.val.1.1 + size p.val.1.2.1 +
            size p.val.1.2.2 + size p.val.2 + 4 := by
        simp only [size_prod]; omega
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
  -- Stage 3: first segmentation, width S, pair parked.
  have seg1u := (segmentUniformBlocks_bounded (A := List Word)).on
    (fun p : TileStockInput => (⟨(p.val.1.2.2.length, blocksOfS p),
      p.property.2.2.1, fun row hrow => (blocksOfS_shape p).2 row hrow⟩ :
      { q : ℕ × List (List (List Word)) //
        0 < q.1 ∧ ∀ row ∈ q.2, row.length = q.1 }))
  have seg1 : BoundedTask
      (fun p : TileStockInput => size (tally p.val.1.2.2.length) + size p.val.2)
      (fun p : TileStockInput => size (tally p.val.1.2.2.length) + size p.val.2)
      (fun p => send ((prodTally p, p.val.1.2.2), p.val.2))
      (fun p => send (blocksOfS p)) := by
    refine seg1u.conform (fun p => by
      rw [blocksOfS_flatten]) (fun p => by rw [blocksOfS_flatten]) (fun p => ?_)
      (fun _ => rfl)
    have e1 : tally (blocksOfS p).length = prodTally p := by
      rw [prodTally_eq, (blocksOfS_shape p).1, Nat.mul_comm]
    have e2 : tally p.val.1.2.2.length = p.val.1.2.2 := tally_self _
    rw [e1, e2, blocksOfS_flatten]
  have seg1L := boundedTask_left seg1
    (fun p : TileStockInput => send (p.val.1.1, p.val.1.2.1))
  have st3 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send (((prodTally p, p.val.1.2.2), p.val.2),
        (p.val.1.1, p.val.1.2.1)))
      (fun p => send (blocksOfS p, (p.val.1.1, p.val.1.2.1))) := by
    refine (seg1L.conform (fun _ => rfl)
      (fun p => by simp only [count_eq_size, size_prod]) (fun _ => rfl)
      (fun _ => rfl) :
      BoundedTask (fun p : TileStockInput => size (tally p.val.1.2.2.length) + size p.val.2)
        (fun p : TileStockInput => size (tally p.val.1.2.2.length) + size p.val.2 +
          size (p.val.1.1, p.val.1.2.1))
        (fun p => send (((prodTally p, p.val.1.2.2), p.val.2), (p.val.1.1, p.val.1.2.1)))
        (fun p => send (blocksOfS p, (p.val.1.1, p.val.1.2.1)))).mono (fun p => ?_) (fun p => ?_)
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      omega
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
  -- Stage 4: swap to the second segmentation input.
  have e2 : Easy (fun q : List (List (List Word)) × (Tally × Tally) =>
      (q.2, q.1)) := by fun_prop
  have st4u := BoundedTask.of_time (e2.on
    (fun p : TileStockInput => (blocksOfS p, (p.val.1.1, p.val.1.2.1))))
  have st4 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send (blocksOfS p, (p.val.1.1, p.val.1.2.1)))
      (fun p => send ((p.val.1.1, p.val.1.2.1), blocksOfS p)) := by
    refine st4u.mono (fun p => ?_) (fun p => ?_)
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hexp : size (blocksOfS p, (p.val.1.1, p.val.1.2.1)) =
          size (blocksOfS p) + size p.val.1.1 + size p.val.1.2.1 + 2 := by
        simp only [size_prod]; omega
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      have hexp : size ((p.val.1.1, p.val.1.2.1), blocksOfS p) =
          size (blocksOfS p) + size p.val.1.1 + size p.val.1.2.1 + 2 := by
        simp only [size_prod]; omega
      have hexp0 : size (blocksOfS p, (p.val.1.1, p.val.1.2.1)) =
          size (blocksOfS p) + size p.val.1.1 + size p.val.1.2.1 + 2 := by
        simp only [size_prod]; omega
      simp only [size_prod] at hf ⊢
      simp only [count_eq_size] at *
      omega
  -- Stage 5: second segmentation, width b.
  have seg2u := (segmentUniformBlocks_bounded (A := List (List Word))).on
    (fun p : TileStockInput => (⟨(p.val.1.2.1.length, tileBank p),
      p.property.2.1, fun dig hdig => (tileBank_shape p).2 dig hdig |>.1⟩ :
      { q : ℕ × List (List (List (List Word))) //
        0 < q.1 ∧ ∀ row ∈ q.2, row.length = q.1 }))
  have seg2 : BoundedTask
      (fun p : TileStockInput => size (tally p.val.1.2.1.length) + size (blocksOfS p))
      (fun p : TileStockInput => size (tally p.val.1.2.1.length) + size (blocksOfS p))
      (fun p => send ((p.val.1.1, p.val.1.2.1), blocksOfS p))
      (fun p => send (tileBank p)) := by
    refine seg2u.conform (fun p => by rw [tileBank_flatten])
      (fun p => by rw [tileBank_flatten]) (fun p => ?_) (fun _ => rfl)
    have e1 : tally (tileBank p).length = p.val.1.1 := by
      rw [(tileBank_shape p).1]
      exact tally_self _
    have e2 : tally p.val.1.2.1.length = p.val.1.2.1 := tally_self _
    rw [e1, e2, tileBank_flatten]
  have st5 : BoundedTask (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p : TileStockInput => 100 * (size p.val + 1))
      (fun p => send ((p.val.1.1, p.val.1.2.1), blocksOfS p))
      (fun p => send (tileBank p)) := by
    refine seg2.mono (fun p => ?_) (fun p => ?_)
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      omega
    · have hf := stock_facts p
      have hszp : size p.val = size p.val.1.1 + size p.val.1.2.1 +
          size p.val.1.2.2 + size p.val.2 + 3 := by
        simp only [size_prod]; omega
      omega
  -- Compose and reprice from `100 * (size + 1)` per stage to `size`.
  have all := ((((st0.compose st1).compose st2).compose st3).compose st4).compose st5
  refine all.bound 700 700 (fun p => ?_) (fun p => ?_) <;> omega

#print axioms tileBank_flatten_flatten
#print axioms tileStock_bounded

end AdaptiveTape.NativeTileStock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
