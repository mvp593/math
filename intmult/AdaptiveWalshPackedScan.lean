/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedRational
import ChartBatch

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

open private shortWidth from AdaptiveWalshPackedRational
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

/-- Stream one row multiply-add over the packed source and destination
records. Coefficients can vary with the address. The scratch from one
record is reused at the next record. -/
theorem walshPackedScan_bounded {I : Type} (rows : I → List WalshPackedMulAddInput)
    (recordSize coefficientWidth : I → ℕ)
    (hsize : ∀ i p, p ∈ rows i → size p + 1 ≤ recordSize i)
    (hwidth : ∀ i p, p ∈ rows i → shortWidth p ≤ coefficientWidth i) :
    let out i := (rows i).map walshPackedMulAdd
    BoundedTask
      (fun i => size (rows i) + size (out i) +
        (rows i).length * (16384 * (recordSize i * coefficientWidth i)))
      (fun i => size (rows i) + size (out i) + 16384 * recordSize i)
      (fun i => send (rows i)) (fun i => send (out i)) := by
  intro out
  let time (p : WalshPackedMulAddInput) := 16384 * ((size p + 1) * shortWidth p)
  let space (p : WalshPackedMulAddInput) := 16384 * (size p + 1)
  let input (p : (i : I) × Fin (rows i).length) := (rows p.1)[p.2.val]
  have run := boundedRowMapEncoded rows id walshPackedMulAdd time space
    (fun i => 16384 * recordSize i) (walshPackedMulAdd_bounded.on input)
    (fun i p hp => Nat.mul_le_mul_left _ (hsize i p hp))
  simp only [List.map_id_fun, id_eq] at run
  refine run.mono (fun i => ?_) (fun _ => le_rfl)
  apply Nat.add_le_add_left
  have total := Finset.sum_le_sum (s := Finset.range (rows i).length)
    (g := fun _ => 16384 * (recordSize i * coefficientWidth i))
    (f := fun j => ((rows i)[j]?.map time).getD 0) ?_
  · simpa using total
  · intro j hj
    have h := Finset.mem_range.mp hj
    have hp := List.getElem_mem h
    simp only [getElem?_pos (rows i) j h, Option.map_some, Option.getD_some, time]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hsize i _ hp) (hwidth i _ hp))

#print axioms walshPackedScan_bounded

/-- Run the packed scan on fixed-point records. Every emitted record has
the original width, including inputs outside the accuracy guard. -/
theorem walshFixedPointScan_bounded {I : Type} (k m b : I → ℕ)
    (q : (i : I) → Fin (m i) → HermiteFraction)
    (x a : (i : I) → Fin (m i) → FixedPoint.Record (k i))
    (coeffWidth : ∀ i j, (q i j).1.2.length + (q i j).2.length + 1 ≤ b i) :
    let src i := List.ofFn (fun j => (q i j, Dusk.mark (x i j), Dusk.mark (a i j)))
    let width i := 768 * k i + 2 * b i + 52
    let y i j := walshGrainMulAdd (q i j) (x i j) (a i j)
    BoundedTask
      (fun i => size (src i) + (m i * (384 * k i + 24) + 1) +
        m i * (16384 * (width i * b i)))
      (fun i => size (src i) + (m i * (384 * k i + 24) + 1) + 16384 * width i)
      (fun i => send (src i)) (fun i => send (List.ofFn (fun j => Dusk.mark (y i j)))) := by
  intro src width y
  have s (i : I) (p : WalshPackedMulAddInput) (hp : p ∈ src i) : size p + 1 ≤ width i := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    change size (q i j, (Dusk.mark (x i j), Dusk.mark (a i j))) + 1 ≤
      768 * k i + 2 * b i + 52
    rw [size_prod, size_prod (Dusk.mark (x i j), Dusk.mark (a i j)),
      hermiteFraction_size (q i j), FixedPoint.record_size (k i) (x i j),
      FixedPoint.record_size (k i) (a i j)]
    have := coeffWidth i j
    omega
  have w (i : I) (p : WalshPackedMulAddInput) (hp : p ∈ src i) : shortWidth p ≤ b i := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact coeffWidth i j
  have dst (i : I) : (src i).map walshPackedMulAdd = List.ofFn (fun j => Dusk.mark (y i j)) := by
    rw [show src i = List.ofFn _ by rfl, List.map_ofFn]
    exact congrArg List.ofFn (funext (fun j => walshGrainMulAdd_mark (q i j) (x i j) (a i j)))
  have tallySize (k' : ℕ) (l : List Dusk.Pair) (h : ∀ p ∈ l, size p = 384 * k' + 23) :
      size l = l.length * (384 * k' + 24) + 1 := by
    induction l with
    | nil => simp [size_nil]
    | cons p l ih =>
      rw [size_cons, h p (by simp), ih (fun r hr => h r (List.mem_cons_of_mem p hr))]
      change _ = (l.length + 1) * (384 * k' + 24) + 1
      rw [Nat.add_mul, one_mul]
      omega
  have volume (i : I) : size ((src i).map walshPackedMulAdd) = m i * (384 * k i + 24) + 1 := by
    rw [dst, tallySize (k i), List.length_ofFn]
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact FixedPoint.record_size (k i) (y i j)
  exact (walshPackedScan_bounded src width b s w).conform
    (fun i => by rw [volume]; simp [src]) (fun i => by rw [volume])
    (fun _ => rfl) (fun i => congrArg send (dst i))

#print axioms walshFixedPointScan_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
