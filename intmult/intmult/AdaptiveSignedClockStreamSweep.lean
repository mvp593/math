/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockStreamTick

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

set_option maxHeartbeats 500000

/-- A single fixed command routes both axes, aligns the supplied destination
weights with the routed streams, and consumes the resulting arithmetic rows. -/
theorem tick_bounded :
    let I := {p : Wire // (lands p.2).length = (falls p.2).length ∧
      p.1.length = ((lands p.2).zip (falls p.2)).length}
    BoundedTask
      (fun p : I => size p.val + size (lands p.val.2, falls p.val.2) +
        2 * size (p.val.1, (lands p.val.2).zip (falls p.val.2)) +
        (size (cells p.val) + size (tick p.val) +
         ∑ j ∈ Finset.range (cells p.val).length, ((cells p.val)[j]?.map cellTime).getD 0))
      (fun p : I => 2 * size p.val + 2 * size (lands p.val.2, falls p.val.2) +
        2 * size (p.val.1, (lands p.val.2).zip (falls p.val.2)) +
        (size (cells p.val) + size (tick p.val) + ((cells p.val).map cellPeak).foldr max 0))
      (fun p => send p.val) (fun p => send (tick p.val)) := by
  intro I
  have routed : Easy (fun p : Wire => ((lands p.2, falls p.2), p.1)) := by
    have e₁ : Easy (lands) := (predecessor_easy.mapping).compose
      (Easy.flatten.compose (Easy.flatten.compose Easy.flatten))
    have e₂ : Easy (falls) := (predecessor_easy.mapping.mapping).compose
      (Easy.flatten.compose (Easy.flatten.compose Easy.flatten))
    exact ((Easy.snd : Easy (Prod.snd : Wire → Slabs Signed)).compose (e₁.pair e₂)).pair
      (Easy.fst : Easy (Prod.fst : Wire → List Header))
  have route := (BoundedTask.of_time routed).on (fun p : I => p.val)
  let Z₁ (p : I) : {i : List Signed × List Signed // i.1.length = i.2.length} :=
    ⟨(lands p.val.2, falls p.val.2), p.property.1⟩
  have zip₁ := (BoundedTask.of_time (zip_spec.on Z₁)).left (fun p => send p.val.1)
  have swap := (BoundedTask.of_time (Easy.snd.pair Easy.fst :
    Easy (fun p : List (Signed × Signed) × List Header => (p.2, p.1)))).on
    (fun p : I => ((lands p.val.2).zip (falls p.val.2), p.val.1))
  let Z₂ (p : I) : {i : List Header × List (Signed × Signed) // i.1.length = i.2.length} :=
    ⟨(p.val.1, (lands p.val.2).zip (falls p.val.2)), p.property.2⟩
  have zip₂ := BoundedTask.of_time (zip_spec.on Z₂)
  let W (p : I) := ((cells p.val).map cellPeak).foldr max 0
  have room (p : I) (r : Cell) (hr : r ∈ cells p.val) : cellPeak r ≤ W p := by
    have h (l : List Cell) (hr : r ∈ l) : cellPeak r ≤ (l.map cellPeak).foldr max 0 := by
      induction l with
      | nil => simp at hr
      | cons a l ih =>
        rcases List.mem_cons.mp hr with h | h
        · subst a; exact le_max_left ..
        · exact (ih h).trans (le_max_right ..)
    exact h _ hr
  let rows₀ (p : I) : List Cell := cells p.val
  let select (p : (i : I) × Fin (rows₀ i).length) : Cell := (rows₀ p.1)[p.2.val]
  have scan := boundedRowMapEncoded (I := I) (P := Cell) (R := Cell) (S := Signed)
    rows₀ id compute cellTime cellPeak W (cell_bounded.on select) room
  -- The administrative exchange can be charged to the second zip volume.
  have swapSize (p : I) : size ((lands p.val.2).zip (falls p.val.2), p.val.1) =
      size (p.val.1, (lands p.val.2).zip (falls p.val.2)) := by simp [size_prod, Nat.add_comm]
  let M (p : I) := size (cells p.val) + size (tick p.val)
  have mapTask : BoundedTask
      (fun p : I => M p + ∑ j ∈ Finset.range (cells p.val).length,
        ((cells p.val)[j]?.map cellTime).getD 0)
      (fun p => M p + W p)
      (fun p => send (cells p.val)) (fun p => send (tick p.val)) :=
    scan.conform (fun p => by simp [M, tick, rows₀]) (fun p => by simp [M, tick, rows₀])
      (fun p => by simp [rows₀]) (fun _ => rfl)
  have st₁ := route.compose (zip₁.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl))
  have st₂ := st₁.compose (swap.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl))
  have st₃ := st₂.compose zip₂
  have all := st₃.compose mapTask
  refine all.mono
    (fun p => by dsimp only [M, Z₁, Z₂]; simp only [swapSize]; omega)
    (fun p => by dsimp only [M, W, Z₁, Z₂]; have h (X : Type) [Codec X] (x : X) : (send x).count = size x := rfl; simp only [h, swapSize, size_prod, max_le_iff]; omega)

#print axioms tick_bounded

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
