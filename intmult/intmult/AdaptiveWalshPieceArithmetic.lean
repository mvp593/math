/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedSlice
import AdaptiveWalshArrayExecution
import OAI.Computability.NearSquareRoot.PhysicalWalshBoundary

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces

open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

private theorem packedPieceWords {k : ℕ} (m : ℕ) (x : ℕ → FixedPoint.Record k) :
    words m x = List.ofFn (fun j : Fin m => Dusk.mark (x j)) := by
  rw [words_ofFn, List.map_ofFn]
  rfl

private theorem packedPieceVolume {k : ℕ} (m : ℕ) (x : ℕ → FixedPoint.Record k) :
    size (words m x) = m * (384 * k + 24) + 1 := by
  rw [words_size, FixedPoint.componentBits]
  ring

private theorem list_width_bound {A : Type} [Codec A] (l : List A) (w : ℕ)
    (bound : ∀ x ∈ l, size x ≤ w) : size l ≤ l.length * (w + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have first := bound x (by simp)
    have rest := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    simp only [size_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The rounded destination slice in physical address order. Entries past
the slice are unmodified. -/
def walshPieceMultiplyAdd {k m : ℕ} (q : Fin m → HermiteFraction)
    (x a : ℕ → FixedPoint.Record k) (j : ℕ) : FixedPoint.Record k :=
  if hj : j < m then walshGrainMulAdd (q ⟨j, hj⟩) (x j) (a j) else a j

theorem walshPieceMultiplyAdd_accuracy {k m : ℕ} (q : Fin m → HermiteFraction)
    (x a : ℕ → FixedPoint.Record k) (j : Fin m) (valid : hermiteFractionValid (q j))
    (headroom : ‖((hermiteFractionValue (q j) : ℝ) : ℂ) *
      FixedPoint.value k (x j) + FixedPoint.value k (a j)‖ ≤ (2 : ℝ)^(24*k)) :
    ‖FixedPoint.value k (walshPieceMultiplyAdd q x a j) -
      (((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j) +
        FixedPoint.value k (a j))‖ ≤ 1 / (2 : ℝ)^(70*k) := by
  simpa [walshPieceMultiplyAdd, j.isLt] using
    walshFixedPointMulAdd_accuracy (q j) (x j) (a j) valid (walshFixedPoint_headroom _ headroom)

theorem walshPieceMultiplyAdd_entry {k m : ℕ} (q : Fin m → HermiteFraction)
    (v : ℕ → FixedPoint.Record k) (x a : ℕ → ℕ) (j : Fin m) :
    walshPieceMultiplyAdd q (v ∘ x) (v ∘ a) j =
      (WalshArrayEntry.mulAdd (q j) (x j) (a j)).rounded v := by
  simp [walshPieceMultiplyAdd, WalshArrayEntry.rounded, j.isLt]

#print axioms walshPieceMultiplyAdd_entry

/-- The multiply-add of two slices of an even Walsh piece uses the same
stream encoding as the sweep. Once a coefficient fits within the record
width, the extra banks occupy a constant multiple of the two slice banks,
and the time is linear in their volume times the short coefficient width. -/
theorem walshPieceMultiplyAdd_bounded {I : Type} (k m b : I → ℕ)
    (q : (i : I) → Fin (m i) → HermiteFraction)
    (x a : (i : I) → ℕ → FixedPoint.Record (k i))
    (coeffWidth : ∀ i j, (q i j).1.2.length + (q i j).2.length + 1 ≤ b i)
    (short : ∀ i, b i ≤ k i + 1) :
    let input i := (List.ofFn (q i), (words (m i) (x i), words (m i) (a i)))
    let width i := 770 * k i + 54
    let volume i := m i * (384 * k i + 24) + 1
    BoundedTask
      (fun i => 16 * volume i + m i * (16384 * (width i * b i)))
      (fun i => 11 * volume i + 16384 * width i)
      (fun i => send (input i))
      (fun i => send (words (m i) (walshPieceMultiplyAdd (q i) (x i) (a i)))) := by
  intro input width volume
  have scan := walshFixedPointSlice_bounded k m b q (fun i j => x i j) (fun i j => a i j) coeffWidth
  have output (i : I) : words (m i) (walshPieceMultiplyAdd (q i) (x i) (a i)) =
      List.ofFn (fun j => Dusk.mark (walshGrainMulAdd (q i j) (x i j) (a i j))) := by
    rw [packedPieceWords]
    congr 1
    funext j
    simp [walshPieceMultiplyAdd, j.isLt]
  have entry (i : I) : (List.ofFn (q i), (List.ofFn (fun j : Fin (m i) => Dusk.mark (x i j)),
      List.ofFn (fun j : Fin (m i) => Dusk.mark (a i j)))) = input i := by
    simp only [input, packedPieceWords]
  have inputSize (i : I) : size (input i) ≤ 3 * volume i + 2 := by
    have hq := list_width_bound (List.ofFn (q i)) (384 * k i + 23) (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      rw [hermiteFraction_size]
      have hb := coeffWidth i j
      have hs := short i
      omega)
    simp only [List.length_ofFn] at hq
    rw [show 384 * k i + 23 + 1 = 384 * k i + 24 by omega] at hq
    change size (List.ofFn (q i), (words (m i) (x i), words (m i) (a i))) ≤ _
    rw [size_prod, size_prod (words (m i) (x i), words (m i) (a i)),
      packedPieceVolume, packedPieceVolume]
    change size (List.ofFn (q i)) + (volume i + volume i + 1) + 1 ≤ _
    exact by dsimp only [volume] at *; omega
  have small (i : I) : 768 * k i + 2 * b i + 52 ≤ width i := by
    have h := short i
    dsimp only [width]
    omega
  have one (i : I) : 1 ≤ volume i := Nat.le_add_left ..
  have task := scan.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (entry i)) (fun i => congrArg send (output i).symm)
  refine task.mono ?_ ?_
  · intro i
    have head := inputSize i
    have hv := one i
    have hwidth := Nat.mul_le_mul_left (m i) (Nat.mul_le_mul_left 16384
      (Nat.mul_le_mul_right (b i) (small i)))
    simpa only [entry] using (show 3 * size (input i) + volume i +
      m i * (16384 * ((768 * k i + 2 * b i + 52) * b i)) ≤ _ by omega)
  · intro i
    have base : 2 * size (input i) + volume i ≤ 11 * volume i := by
      have head := inputSize i
      have hv := one i
      omega
    simpa only [entry] using Nat.add_le_add base (Nat.mul_le_mul_left 16384 (small i))

#print axioms walshPieceMultiplyAdd_bounded
#print axioms walshPieceMultiplyAdd_accuracy

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
