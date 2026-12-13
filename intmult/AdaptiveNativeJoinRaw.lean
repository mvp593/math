/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import AdaptiveWalshTapeShift
import AdaptiveNativePhysicalScale

/-! Specialisation of the raw phrase-row bank to the native predictor window.

`AdaptiveNativePhysicalCoeff.olean` is absent at check time, so this file
cannot import it.  The result is therefore proved conditional on the exact
`rawPhraseRows_bounded` statement of that source (with a parameter `raw`
standing for `rawPhraseRows`) together with `rawPhraseRows_correct`:
once the coefficient module is installed, instantiate
`raw := AdaptiveTape.NativeGood.rawPhraseRows`, whose bounded task is
`rawPhraseRows_bounded` and whose row correctness is
`rawPhraseRows_correct`.  The conclusion is a single uniform command:
for `m ≥ 2`, with `d = Nat.clog 2 m`, `v = 6 * d` and `R = 2 ^ (d * v)`,
it sends `(tally d, tally v)` to all phrases of width `d * v`, in time
and space `C * (R + 1) ^ e`, with `C, e` independent of `m`. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

theorem nativeJoinRaw_bounded_of_raw
    (raw : Tally × Tally → List Word)
    (hRawBounded :
      ∃ C e : ℕ,
        BoundedTask
          (fun p : {p : Tally × Tally // 0 < p.1.length ∧ 0 < p.2.length} =>
            C * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e)
          (fun p : {p : Tally × Tally // 0 < p.1.length ∧ 0 < p.2.length} =>
            size p.val + C * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e)
          (fun p => send p.val) (fun p => send (raw p.val)))
    (hRawCorrect : ∀ d v : ℕ,
      raw (tally d, tally v) =
        List.ofFn (fun i : Fin (2 ^ (d * v)) => phrase (d * v) i.val)) :
    ∃ C e : ℕ,
      let budget (m : {n : ℕ // 2 ≤ n}) : ℕ :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        let R := 2 ^ (d * v)
        C * (R + 1) ^ e
      BoundedTask budget budget
        (fun m => let d := Nat.clog 2 m.val; let v := 6 * d; send (tally d, tally v))
        (fun m => let d := Nat.clog 2 m.val; let v := 6 * d;
          send (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val))) := by
  obtain ⟨C0, e0, hB⟩ := hRawBounded
  have hdpos : ∀ m : {n : ℕ // 2 ≤ n}, 0 < Nat.clog 2 m.val := by
    intro m
    by_contra h
    have hle : m.val ≤ 2 ^ (Nat.clog 2 m.val) := Nat.le_pow_clog (by norm_num) m.val
    rw [Nat.eq_zero_of_not_pos h] at hle
    simp at hle
    have hm := m.property
    omega
  -- Reindex the positive-tally task to `m ≥ 2` via `(tally d, tally (6 * d))`.
  let f : {n : ℕ // 2 ≤ n} → {p : Tally × Tally // 0 < p.1.length ∧ 0 < p.2.length} :=
    fun m => ⟨(tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
      by simp [tally_length, hdpos m]⟩
  have hf : ∀ m : {n : ℕ // 2 ≤ n},
      (f m).val = (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)) :=
    fun m => rfl
  have hOn := hB.on f
  -- Common clock dominators, per `m`.
  have htime : ∀ m : {n : ℕ // 2 ≤ n},
      C0 * (binarySearchScale ((f m).val.1.length * (f m).val.2.length) + 1) ^ e0 ≤
        (C0 + 5) * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
    intro m
    have hscale : binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 ≤
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3 :=
      (physicalScale_bounds m.property).2.2.2
    have hpow : (binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ e0 ≤
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
      calc (binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ e0 ≤
            ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3) ^ e0 :=
          Nat.pow_le_pow_left hscale e0
        _ = (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0) := by
          rw [← pow_mul]
        _ ≤ (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hC : C0 * (binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ e0 ≤
        C0 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) :=
      Nat.mul_le_mul_left C0 hpow
    have hC' : C0 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) ≤
        (C0 + 5) * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [hf m, tally_length]
    exact hC.trans hC'
  have hspace : ∀ m : {n : ℕ // 2 ≤ n},
      size (f m).val +
        C0 * (binarySearchScale ((f m).val.1.length * (f m).val.2.length) + 1) ^ e0 ≤
        (C0 + 5) * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
    intro m
    have hdpos_m := hdpos m
    have hvpos : 0 < 6 * Nat.clog 2 m.val := by omega
    have hdv : Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) :=
      (physicalScale_bounds m.property).2.1
    have hd_le : Nat.clog 2 m.val ≤ 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) :=
      (Nat.le_mul_of_pos_right _ hvpos).trans hdv
    have hv_le : 6 * Nat.clog 2 m.val ≤ 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) :=
      (Nat.le_mul_of_pos_left _ hdpos_m).trans hdv
    have hsize_eq : size (f m).val =
        2 * Nat.clog 2 m.val + 1 + (2 * (6 * Nat.clog 2 m.val) + 1) + 1 := by
      rw [hf m]
      simp [size_prod, size_tally, tally_length]
    have hbase : 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 ≤
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) :=
      Nat.le_self_pow (by omega) _
    have hsize_le : size (f m).val ≤
        5 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
      have h5 := Nat.mul_le_mul_left 5 hbase
      omega
    have htime_m := htime m
    have hexp : (C0 + 5) * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) =
        5 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) +
        C0 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by ring
    have htime_le : C0 * (binarySearchScale ((f m).val.1.length * (f m).val.2.length) + 1) ^ e0 ≤
        C0 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
      have hscale : binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 ≤
          (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3 :=
        (physicalScale_bounds m.property).2.2.2
      have hpow : (binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ e0 ≤
          (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) := by
        calc (binarySearchScale (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ e0 ≤
              ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3) ^ e0 :=
            Nat.pow_le_pow_left hscale e0
          _ = (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0) := by
            rw [← pow_mul]
          _ ≤ (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0 + 3) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      simp only [hf m, tally_length]
      exact Nat.mul_le_mul_left C0 hpow
    rw [hexp]
    omega
  have hMono := hOn.mono htime hspace
  refine ⟨C0 + 5, 3 * e0 + 3, ?_⟩
  refine hMono.conform (fun m => rfl) (fun m => rfl) (fun m => ?_) (fun m => ?_)
  · show send (f m).val =
      send (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))
    rw [hf m]
  · show send (raw (f m).val) =
      send (List.ofFn (fun r : Fin ((2 ^ (Nat.clog 2 m.val)) ^ (6 * Nat.clog 2 m.val)) =>
        phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))
    rw [hf m, hRawCorrect]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact pow_mul 2 _ _
    · intro i _ _
      simp [List.getElem_ofFn]

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeJoinRaw_bounded_of_raw
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
