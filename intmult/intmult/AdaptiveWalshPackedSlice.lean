/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedScan

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

private theorem zip_rows {A B : Type} {m : ℕ} (x : Fin m → A) (a : Fin m → B) :
    (List.ofFn x).zip (List.ofFn a) = List.ofFn (fun j => (x j, a j)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_zip, List.getElem_ofFn]

private theorem zip_volume {A B : Type} [Codec A] [Codec B] (xs : List A) (ys : List B) :
    size (xs.zip ys) ≤ size xs + size ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have tail := ih ys
      simp only [List.zip_cons_cons, size_cons]
      have pair : size (x, y) = size x + size y + 1 := size_prod _
      rw [pair]
      omega

private theorem alignSlice {I : Type} (m : I → ℕ)
    (q : (i : I) → Fin (m i) → HermiteFraction) (x a : (i : I) → Fin (m i) → Dusk.Pair) :
    let input i := (List.ofFn (q i), (List.ofFn (x i), List.ofFn (a i)))
    BoundedTask (fun i => 2 * size (input i)) (fun i => 2 * size (input i))
      (fun i => send (input i))
      (fun i => send (List.ofFn (fun j => (q i j, x i j, a i j)))) := by
  intro input
  let data (i : I) : {p : List Dusk.Pair × List Dusk.Pair // p.1.length = p.2.length} :=
    ⟨(input i).2, by simp [input]⟩
  let mid (i : I) : {p : List HermiteFraction × List (Dusk.Pair × Dusk.Pair) //
      p.1.length = p.2.length} :=
    ⟨((input i).1, (data i).val.1.zip (data i).val.2), by simp [input, data]⟩
  have into := (BoundedTask.of_time (zip_spec.on data)).right (fun i => send (input i).1)
  have zip := into.compose (BoundedTask.of_time (zip_spec.on mid))
  have zipped (i : I) : send ((mid i).val.1.zip (mid i).val.2) =
      send (List.ofFn (fun j => (q i j, x i j, a i j))) := by
    change send ((List.ofFn (q i)).zip ((List.ofFn (x i)).zip (List.ofFn (a i)))) = _
    rw [zip_rows, zip_rows]
  refine (zip.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) zipped).mono ?_ ?_
  all_goals
    intro i
    have smaller : size (mid i).val ≤ size (input i) := by
      have h := zip_volume (data i).val.1 (data i).val.2
      rw [size_prod (mid i).val, size_prod (input i), size_prod (input i).2]
      change size (input i).1 + size ((data i).val.1.zip (data i).val.2) + 1 ≤ _
      exact Nat.add_le_add_right (Nat.add_le_add_left (h.trans (Nat.le_succ _)) _) _
    have full : size (input i) = size (input i).1 + size (data i).val + 1 := size_prod _
  · change size (input i).1 + size (data i).val + size (mid i).val ≤ 2 * size (input i)
    omega
  · change max (size (data i).val + size (data i).val + size (input i).1)
      (size (mid i).val + size (mid i).val) ≤ 2 * size (input i)
    omega

/-- Apply an addressed rational multiplier stream to an extracted source
slice and destination slice. The two alignments are full linear scans. The
coefficient stream is read once and the destination is returned at its
original stride in the pinned packed format. -/
theorem walshFixedPointSlice_bounded {I : Type} (k m b : I → ℕ)
    (q : (i : I) → Fin (m i) → HermiteFraction)
    (x a : (i : I) → Fin (m i) → FixedPoint.Record (k i))
    (coeffWidth : ∀ i j, (q i j).1.2.length + (q i j).2.length + 1 ≤ b i) :
    let input i := (List.ofFn (q i), (List.ofFn (fun j => Dusk.mark (x i j)),
      List.ofFn (fun j => Dusk.mark (a i j))))
    let width i := 768 * k i + 2 * b i + 52
    let volume i := m i * (384 * k i + 24) + 1
    let y i j := walshGrainMulAdd (q i j) (x i j) (a i j)
    BoundedTask
      (fun i => 3 * size (input i) + volume i + m i * (16384 * (width i * b i)))
      (fun i => 2 * size (input i) + volume i + 16384 * width i)
      (fun i => send (input i)) (fun i => send (List.ofFn (fun j => Dusk.mark (y i j)))) := by
  intro input width volume y
  have scan := walshFixedPointScan_bounded k m b q x a coeffWidth
  have prepare := alignSlice m q (fun i j => Dusk.mark (x i j)) (fun i j => Dusk.mark (a i j))
  have fit (i : I) : size (List.ofFn (fun j => (q i j, Dusk.mark (x i j), Dusk.mark (a i j)))) ≤
      size (input i) := by
    rw [← zip_rows (q i) (fun j => (Dusk.mark (x i j), Dusk.mark (a i j))),
      ← zip_rows (fun j => Dusk.mark (x i j)) (fun j => Dusk.mark (a i j))]
    have h₁ := zip_volume (input i).2.1 (input i).2.2
    have h₂ := zip_volume (input i).1 ((input i).2.1.zip (input i).2.2)
    change size ((input i).1.zip ((input i).2.1.zip (input i).2.2)) ≤ _
    rw [size_prod (input i), size_prod (input i).2]
    omega
  refine (prepare.compose scan).mono ?_ ?_
  · intro i
    have h := fit i
    change 2 * size (input i) + (size (List.ofFn
      (fun j => (q i j, Dusk.mark (x i j), Dusk.mark (a i j)))) + volume i +
      m i * (16384 * (width i * b i))) ≤ _
    omega
  · intro i
    have h := fit i
    change max (2 * size (input i)) (size (List.ofFn
      (fun j => (q i j, Dusk.mark (x i j), Dusk.mark (a i j)))) + volume i + 16384 * width i) ≤ _
    omega

#print axioms walshFixedPointSlice_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
