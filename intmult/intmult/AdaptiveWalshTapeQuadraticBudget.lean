/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeQuadraticPhase
import AdaptiveInterpolationFold

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private updateAddressSign from AdaptiveWalshTapeQuadraticPhase
open private interpolationForestRangeSend from AdaptiveInterpolationFold
open scoped BigOperators

private def largestColumn (columns : List Word) : ℕ :=
  (columns.map size).foldr max 0

private theorem size_le_largestColumn {columns : List Word} {x : Word} (hx : x ∈ columns) :
    size x ≤ largestColumn columns := by
  induction columns with
  | nil => simp at hx
  | cons y ys ih =>
    change size x ≤ max (size y) (largestColumn ys)
    rcases List.mem_cons.mp hx with h | h
    · subst y
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Evaluate all columns with time linear in the encoded column list plus one
polynomially bounded update per column. Its workspace includes one shared
copy of the coefficients and one column's computation. -/
theorem walshTapeQuadraticAddress_bounded :
    ∃ C d : ℕ,
      let perColumn (p : List Word × List Word) :=
        let B := largestColumn p.1 + size p.2 + 4
        B + C * (B + 1) ^ d + 2
      BoundedTask (fun p => 3 * size p + (p.1.length + 1) * perColumn p)
        (fun p => 4 * size p + perColumn p) send (fun p => send (walshTapeQuadraticAddress p)) := by
  let Step := Word × (List Word × Bool)
  let step (q : Step) := (q.2.1, updateAddressSign q.2.1 q.1 q.2.2)
  have input : Easy (fun q : Step => (q.1, q.2.1)) := by fun_prop
  have xor : Easy (fun q : Bool × Bool => q.1 ^^ q.2) := Easy.finite _
  have prep : Easy (fun q : Step => q.2.2) := by fun_prop
  have rows : Easy (fun q : Step => q.2.1) := by fun_prop
  have poly : Poly step := rows.poly.pair
    ((prep.poly.pair (input.poly.compose walshTapeQuadraticPhase_poly)).compose xor.poly)
  obtain ⟨cost, ⟨d, C, hc⟩, eval⟩ := poly
  refine ⟨C, d, ?_⟩
  intro perColumn
  let B (p : List Word × List Word) := largestColumn p.1 + size p.2 + 4
  let inputSize (p : List Word × List Word) := size p
  let time (q : Step) := C * (size q + 1) ^ d
  let room (q : Step) := size q + time q
  have consume : BoundedTask time room
      (fun q : Step => .fork (send q.1) (send (q.2.1,q.2.2)))
      (fun q => send (step q)) :=
    (BoundedTask.of_time (eval.mono hc)).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  have boolSize (z : Bool) : size z = 1 := by cases z <;> rfl
  have stateSize (p : List Word × List Word) (z : Bool) : size (p.2,z) = size p.2 + 2 := by
    rw [size_prod, boolSize]
  have stepSize (p : List Word × List Word) (j : ℕ) (hj : j < p.1.length) (z : Bool) :
      size (p.1[j]?.getD default,(p.2,z)) ≤ B p := by
    rw [size_prod, stateSize, List.getElem?_eq_getElem hj, Option.getD_some]
    have hs := size_le_largestColumn (List.getElem_mem (l := p.1) hj)
    dsimp only [B]
    omega
  have stepTime (p : List Word × List Word) (j : ℕ) (hj : j < p.1.length) (z : Bool) :
      time (p.1[j]?.getD default,(p.2,z)) ≤ C * (B p + 1) ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (stepSize p j hj z)) _)
  let vol (p : List Word × List Word) := inputSize p + perColumn p
  have fold := sharedInterpolationFold_bounded time room false updateAddressSign consume vol
    (fun p => by
      rw [interpolationForestRangeSend]
      change size p.1 ≤ _
      simp only [vol, inputSize, size_prod]
      omega)
    (fun p j _ => by
      change size (p.2, (p.1.take j).foldl (fun acc node => updateAddressSign p.2 node acc) false) ≤ _
      rw [stateSize]
      have hp := size_pos p.1
      simp only [vol, inputSize, size_prod]
      omega)
    (fun p j hj => by
      let z := (p.1.take j).foldl (fun acc node => updateAddressSign p.2 node acc) false
      have h₁ := stepSize p j hj z
      have h₂ := stepTime p j hj z
      change room (p.1[j]?.getD default, (p.2, z)) ≤ vol p
      dsimp only [room, vol, perColumn, B] at *
      omega)
  have setup : Easy (fun p : List Word × List Word => (p.1,(p.2,false))) := by fun_prop
  have finish : Easy (fun p : List Word × Bool => p.2) := Easy.snd
  have run := (BoundedTask.of_time setup).compose fold |>.compose
    ((BoundedTask.of_time finish).on fun p : List Word × List Word =>
      (p.2, walshTapeQuadraticAddress p))
  apply run.bound 4 4
  · intro p
    have updateBound (j : ℕ) (hj : j ∈ Finset.range p.1.length) :
        time (p.1[j]?.getD default,
          (p.2, (p.1.take j).foldl (fun acc node => updateAddressSign p.2 node acc) false)) +
        size (p.1[j]?.getD (default : Word)) + 1 ≤ perColumn p := by
      have h := Finset.mem_range.mp hj
      have hc := stepTime p j h ((p.1.take j).foldl (fun acc node => updateAddressSign p.2 node acc) false)
      have hs := stepSize p j h false
      rw [size_prod, stateSize] at hs
      change size (p.1[j]?.getD (default : Word)) + (size p.2 + 2) + 1 ≤ B p at hs
      dsimp only [perColumn]
      change _ ≤ B p + C * (B p + 1) ^ d + 2
      omega
    have sum := Finset.sum_le_sum updateBound
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at sum
    change size p + ((_ + 1) + size (p.2, walshTapeQuadraticAddress p)) +
      size (p.2, walshTapeQuadraticAddress p) + 1 ≤ _
    simp only [show ∀ w : Word, (send w).count = size w from fun _ => rfl]
    rw [stateSize, Nat.add_mul]
    have sp := size_pos p.1
    simp only [size_prod] at *
    omega
  · intro p
    have hp := size_pos p.1
    change max (max (size p + size p) (max (vol p)
      (size (p.2, walshTapeQuadraticAddress p) + size (p.2, walshTapeQuadraticAddress p))))
      (size (p.2, walshTapeQuadraticAddress p) + size (p.2, walshTapeQuadraticAddress p)) + 1 ≤ _
    rw [stateSize]
    simp only [vol, inputSize, size_prod, ← Nat.add_max_add_right, max_le_iff]
    omega

#print axioms walshTapeQuadraticAddress_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
