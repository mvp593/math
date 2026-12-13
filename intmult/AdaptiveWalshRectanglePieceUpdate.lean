/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleDescriptors
import AdaptiveWalshPieceArithmetic
import AdaptiveWalshWidthBudget

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.LinearAlgebra.FiniteFourier
open Filter

private theorem walshRectangleCoefficientWidth_le_batch (k : ℕ) :
    2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ walshBatchWidth k := by
  let m := walshHalfLabels k
  let q := walshQueryCount k
  have hclog : Nat.clog 2 (4 * m + 1) ≤ 4 * m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 4 * m + 1)).le
  have hWidth : 2 * walshRectangleWordWidth m + 1 ≤ 16 * (m + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right m hclog
    unfold walshRectangleWordWidth
    nlinarith only [h]
  have hm : m + 1 ≤ q := by
    have h₁ := (walshHalfLabels_bounds k).1
    have h₂ := Nat.lt_two_pow_self (n := walshQueryExponent k)
    dsimp only [m, q, walshQueryCount]
    omega
  have hq : 2 ≤ q := by
    have h := Nat.two_pow_pos (walshQueryExponent k)
    dsimp only [q, walshQueryCount]
    omega
  have hCoeff : 16 * (m + 1) ^ 2 ≤ q ^ 6 := by
    have hq4 : 16 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    simpa only [← pow_add] using Nat.mul_le_mul hq4 (Nat.pow_le_pow_left hm 2)
  have hshift : (2 : ℕ) ^ walshShiftMoment k ≤ walshShiftCount k := by
    have hdegree : 1 ≤ walshShiftDegree k :=
      Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
    unfold walshShiftCount
    apply Nat.pow_le_pow_left
    change 2 ^ 1 ≤ 2 ^ walshShiftDegree k
    exact Nat.pow_le_pow_right (by decide) hdegree
  have hbatch : walshShiftCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact hWidth.trans (hCoeff.trans ((walshQueryCount_pow_six_le k).trans (hshift.trans hbatch)))

theorem walshRectangleCoefficientWidth_fits :
    ∀ᶠ k : ℕ in atTop, 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ k + 1 := by
  filter_upwards [walshBatchWidth_pow_fits 1] with k hk
  have hbatch : walshBatchWidth k ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 1 := by
    simpa only [pow_one, one_mul] using
      Nat.mul_le_mul_right (walshBatchWidth k) (show 1 ≤ Nat.log 2 k + 1 by omega)
  exact (walshRectangleCoefficientWidth_le_batch k).trans
    (hbatch.trans (hk.trans (by omega)))

/-- The rectangle coefficient is constant over the slice. This is the
packed rounded multiply-add used to deliver the rectangle contribution. -/
theorem walshRectanglePieceUpdate_bounded {I : Type} (k n : I → ℕ)
    (r : (i : I) → WalshRectangleAt (k i))
    (x a : (i : I) → ℕ → FixedPoint.Record (k i))
    (fits : ∀ i, 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1 ≤ k i + 1) :
    let q (i : I) (_ : Fin (n i)) := walshRectangleAtCoefficientWord (k i) (r i)
    let b (i : I) := 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1
    let w (i : I) := 770 * k i + 54
    let v (i : I) := n i * (384 * k i + 24) + 1
    BoundedTask
      (fun i => 16 * v i + n i * (16384 * (w i * b i)))
      (fun i => 11 * v i + 16384 * w i)
      (fun i => send (List.ofFn (q i), (words (n i) (x i), words (n i) (a i))))
      (fun i => send (words (n i) (walshPieceMultiplyAdd (q i) (x i) (a i)))) := by
  intro q b w v
  exact walshPieceMultiplyAdd_bounded k n b q x a
    (fun i _ => (walshRectangleAtCoefficientWord_width (k i) (r i)).le) fits

open private packedPieceWords packedPieceVolume from AdaptiveWalshPieceArithmetic
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

private theorem walshRectangleCoefficientCopies {I : Type} (k n : I → ℕ)
    (c : I → HermiteFraction) (x a : (i : I) → ℕ → FixedPoint.Record (k i))
    (fits : ∀ i, (c i).1.2.length + (c i).2.length + 1 ≤ k i + 1) :
    let u i := (n i + 1) * (384 * k i + 24) + 1
    BoundedTask (fun i => 6 * u i) (fun i => 9 * u i)
      (fun i => send (c i, (words (n i) (x i), words (n i) (a i))))
      (fun i => send (List.ofFn (fun _ : Fin (n i) => c i),
        (words (n i) (x i), words (n i) (a i)))) := by
  intro u
  let banks i := (words (n i) (x i), words (n i) (a i))
  let input i := (c i, banks i)
  have prep : Easy (fun p : HermiteFraction × (List Dusk.Pair × List Dusk.Pair) =>
      ((ruler p.2.1, p.1), p.2)) := by fun_prop
  have generateCopies := ((generate (X := HermiteFraction)).on
    (fun i => (ruler (banks i).1, c i))).left (fun i => send (banks i))
  have run := BoundedTask.of_time ((prep.on input).compose generateCopies)
  have word (i : I) : size (c i) ≤ 384 * k i + 24 := by
    rw [hermiteFraction_size]
    have h := fits i
    omega
  have volume (i : I) : size (input i) ≤ 3 * u i := by
    have h := word i
    change size (c i, (words (n i) (x i), words (n i) (a i))) ≤ _
    rw [size_prod, size_prod (words (n i) (x i), words (n i) (a i)),
      packedPieceVolume, packedPieceVolume]
    dsimp only [u]
    rw [Nat.add_mul]
    omega
  have count (i : I) : (ruler (banks i).1).length = n i := by
    simp only [banks, ruler_length, packedPieceWords, List.length_ofFn]
  have copies (i : I) : ((ruler (banks i).1).length + 1) * size (c i) ≤ u i := by
    rw [count]
    exact (Nat.mul_le_mul_left _ (word i)).trans (Nat.le_succ _)
  apply (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
    simp only [List.ofFn_const, count, banks, send_prod])).mono
  · intro i
    have h := volume i
    have g := copies i
    change size (input i) + ((ruler (banks i).1).length + 1) * size (c i) ≤ _
    omega
  · intro i
    have h := volume i
    have g := copies i
    change size (input i) + (size (input i) + ((ruler (banks i).1).length + 1) * size (c i)) ≤ _
    omega

/-- Read one coefficient from the frame and broadcast it to the records
in address order before applying the packed multiply-add. -/
theorem walshRectanglePieceDelivery_bounded {I : Type} (k n : I → ℕ)
    (r : (i : I) → WalshRectangleAt (k i))
    (x a : (i : I) → ℕ → FixedPoint.Record (k i))
    (fits : ∀ i, 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1 ≤ k i + 1) :
    let c i := walshRectangleAtCoefficientWord (k i) (r i)
    let q (i : I) (_ : Fin (n i)) := c i
    let b (i : I) := 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1
    let w (i : I) := 770 * k i + 54
    let v (i : I) := n i * (384 * k i + 24) + 1
    let u (i : I) := (n i + 1) * (384 * k i + 24) + 1
    BoundedTask
      (fun i => 6 * u i + (16 * v i + n i * (16384 * (w i * b i))))
      (fun i => max (9 * u i) (11 * v i + 16384 * w i))
      (fun i => send (c i, (words (n i) (x i), words (n i) (a i))))
      (fun i => send (words (n i) (walshPieceMultiplyAdd (q i) (x i) (a i)))) := by
  intro c q b w v u
  have copies := walshRectangleCoefficientCopies k n c x a (fun i =>
    (walshRectangleAtCoefficientWord_width (k i) (r i)).le.trans (fits i))
  exact copies.compose (walshRectanglePieceUpdate_bounded k n r x a fits)

theorem walshRectanglePieceUpdate_accuracy {k n : ℕ} (r : WalshRectangleAt k)
    (x a : ℕ → FixedPoint.Record k) (j : Fin n)
    (headroom : ‖((walshRectangleAtWeight k r : ℝ) : ℂ) *
      FixedPoint.value k (x j) + FixedPoint.value k (a j)‖ ≤ (2 : ℝ) ^ (24 * k)) :
    let q (_ : Fin n) := walshRectangleAtCoefficientWord k r
    ‖FixedPoint.value k (walshPieceMultiplyAdd q x a j) -
      (((walshRectangleAtWeight k r : ℝ) : ℂ) * FixedPoint.value k (x j) +
        FixedPoint.value k (a j))‖ ≤ 1 / (2 : ℝ) ^ (70 * k) := by
  intro q
  have h := walshRectangleAtCoefficientWord_spec k r
  simpa only [q, h.1] using walshPieceMultiplyAdd_accuracy q x a j h.2 (by simpa only [q, h.1])

#print axioms walshRectangleCoefficientWidth_fits
#print axioms walshRectanglePieceDelivery_bounded
#print axioms walshRectanglePieceUpdate_accuracy

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
