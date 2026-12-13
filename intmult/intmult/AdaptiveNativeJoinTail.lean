/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import AdaptiveNativePhysicalScale
import AdaptiveNativePhysicalMod
import AdaptiveNativePhysicalScan

/-! Uniform bounded tape command for the native coefficient-shift join on the
physical input determined by `m ≥ 2`: with `d = Nat.clog 2 m`, `v = 6 * d` and
`R = 2 ^ (d * v)`, the single command for `nativeCoeffShiftRows` (uniform in
its input, `AdaptiveNativePhysicalPoly`) is restricted along the physical
input family.  The input size is bounded by a fixed multiple of `(R + 1) ^ 3`
using `q_spec` for the modulus word and `physicalCoeffScan_all_correct` for
the scanned coefficient bank, so enlarging the clock by `.mono` gives the
uniform bound `C * (R + 1) ^ e` for both time and space. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-- Size of a list whose elements all have size at most `S`. -/
private theorem size_list_le {α : Type*} [Codec α] (l : List α) (S : ℕ)
    (h : ∀ x ∈ l, size x ≤ S) : size l ≤ l.length * (S + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : size x ≤ S := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      simp only [size_cons, List.length_cons] at hxs ⊢
      have : (xs.length + 1) * (S + 1) + 1 = xs.length * (S + 1) + (S + 1) + 1 := by ring
      omega

/-- Uniform `BoundedTask`, with identical time and space clocks
`C * (R + 1) ^ e`, for the single tape command sending the physical input
below to `nativeCoeffShiftRows` applied to it.  Here `m : {n // 2 ≤ n}`,
`d = Nat.clog 2 m`, `v = 6 * d`, `R = 2 ^ (d * v)`. -/
theorem nativeJoinTail_bounded :
    ∃ C e : ℕ,
      let budget (m : {n : ℕ // 2 ≤ n}) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        let R := 2 ^ (d * v)
        C * (R + 1) ^ e
      let raw (m : {n : ℕ // 2 ≤ n}) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)
      let input (m : {n : ℕ // 2 ≤ n}) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        ((q m.val, List.ofFn (fun i : Fin m.val => phrase d i.val)),
          physicalCoeffScan ((tally d, tally v), raw m))
      BoundedTask budget budget (fun m => send (input m))
        (fun m => send (nativeCoeffShiftRows (input m))) := by
  obtain ⟨C0, e0, htask⟩ := nativeCoeffShiftRows_bounded_same
  have htask' : BoundedTask (fun z : (Word × List Word) × List (List Word) =>
        C0 * (size z + 1) ^ e0)
      (fun z : (Word × List Word) × List (List Word) => C0 * (size z + 1) ^ e0)
      (fun z => send z)
      (fun z => send (z.2.map (fun cs => binaryWordShiftRow ((z.1.1, cs), z.1.2)))) :=
    htask
  refine ⟨C0 * 100 ^ e0, 3 * e0, ?_⟩
  show BoundedTask
    (fun m : {n : ℕ // 2 ≤ n} =>
      C0 * 100 ^ e0 *
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0))
    (fun m : {n : ℕ // 2 ≤ n} =>
      C0 * 100 ^ e0 *
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0))
    (fun m : {n : ℕ // 2 ≤ n} =>
      send ((q m.val, List.ofFn (fun i : Fin m.val =>
          phrase (Nat.clog 2 m.val) i.val)),
        physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
            phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))))
    (fun m : {n : ℕ // 2 ≤ n} =>
      send (nativeCoeffShiftRows ((q m.val, List.ofFn (fun i : Fin m.val =>
          phrase (Nat.clog 2 m.val) i.val)),
        physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
            phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val)))))
  have hscan_bound : ∀ m : {n : ℕ // 2 ≤ n},
      size ((q m.val, List.ofFn (fun i : Fin m.val =>
          phrase (Nat.clog 2 m.val) i.val)),
        physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
            phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))) + 1
        ≤ 100 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3 := by
    intro m
    set d := Nat.clog 2 m.val with hd
    set v := 6 * d with hv
    set R := 2 ^ (d * v) with hR
    have hm : 2 ≤ m.val := m.property
    have hdpos : 0 < d := clog_two_pos hm
    have hvpos : 0 < v := by omega
    -- Modulus word size, from `q_spec`.
    have hq_len : (q m.val).length = d + 1 := (q_spec hm).2.2.2
    have hq : size (q m.val) = 2 * d + 3 := by
      rw [size_word, hq_len]; ring
    -- Node list size: `m` words of length `d`.
    have hword : ∀ w : Word, w.length = d → size w ≤ 2 * d + 1 := by
      intro w hw; rw [size_word, hw]
    have hnodes : size (List.ofFn (fun i : Fin m.val => phrase d i.val))
        ≤ m.val * (2 * d + 2) + 1 := by
      have h := size_list_le (List.ofFn (fun i : Fin m.val => phrase d i.val)) (2 * d + 1)
        (fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact hword _ (phrase_length d i.val))
      simpa using h
    -- Scanned bank size, from `physicalCoeffScan_all_correct`:
    -- `(2^d)^v = R` rows, each `v` words of length `d`.
    have hR_eq : (2 ^ d) ^ v = R := by simp [hR, hv, pow_mul, Nat.mul_comm]
    have hinner : ∀ r : Fin ((2 ^ d) ^ v),
        size (List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d))))
          ≤ v * (2 * d + 2) + 1 := by
      intro r
      have h := size_list_le
        (List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d))))
        (2 * d + 1)
        (fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact hword _ (phrase_length d _))
      simpa using h
    have hscan : size (physicalCoeffScan ((tally d, tally v),
          List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)))
        ≤ R * (v * (2 * d + 2) + 2) + 1 := by
      rw [physicalCoeffScan_all_correct]
      have h := size_list_le
        (List.ofFn (fun r : Fin ((2 ^ d) ^ v) =>
          List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d)))))
        (v * (2 * d + 2) + 1)
        (fun x hx => by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
          exact hinner r)
      have hlen : (List.ofFn (fun r : Fin ((2 ^ d) ^ v) =>
            List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d))))).length
          = R := by rw [List.length_ofFn, hR_eq]
      rw [hlen] at h
      have heq : R * ((v * (2 * d + 2) + 1) + 1) + 1 = R * (v * (2 * d + 2) + 2) + 1 := by ring
      rw [heq] at h
      exact h
    -- Scale comparisons against `R`.
    have hm_le : m.val ≤ R := by
      have h1 : m.val ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) m.val
      have h2 : 2 ^ d ≤ R := by
        rw [hR]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right d hvpos)
      exact h1.trans h2
    have hd_le : d ≤ R := by
      have h1 : d < 2 ^ d := Nat.lt_two_pow_self
      have h2 : 2 ^ d ≤ R := by
        rw [hR]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right d hvpos)
      exact h1.le.trans h2
    have hv_le : v ≤ R := by
      have h1 : v < 2 ^ v := Nat.lt_two_pow_self
      have h2 : 2 ^ v ≤ R := by
        rw [hR]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left v hdpos)
      exact h1.le.trans h2
    -- Assemble the size bound.
    have hinput : size ((q m.val, List.ofFn (fun i : Fin m.val => phrase d i.val)),
          physicalCoeffScan ((tally d, tally v),
            List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)))
        = size (q m.val) + size (List.ofFn (fun i : Fin m.val => phrase d i.val))
          + size (physicalCoeffScan ((tally d, tally v),
              List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val))) + 2 := by
      simp only [size_prod]; ring
    have hX1 : 1 ≤ R + 1 := by omega
    have hX2 : (R + 1) ≤ (R + 1) ^ 3 := by
      calc R + 1 = (R + 1) ^ 1 := (pow_one _).symm
        _ ≤ (R + 1) ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
    have hX2' : (R + 1) ^ 2 ≤ (R + 1) ^ 3 :=
      Nat.pow_le_pow_right hX1 (by norm_num)
    have ha_nodes : m.val * (2 * d + 2) ≤ (R + 1) * (2 * (R + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have ha_scan : R * (v * (2 * d + 2) + 2)
        ≤ (R + 1) * ((R + 1) * (2 * (R + 1) + 2) + 2) :=
      Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2)
    rw [hinput, hq]
    nlinarith [hnodes, hscan, ha_nodes, ha_scan, hX1, hX2, hX2',
      Nat.mul_le_mul ha_nodes (le_refl (R + 1))]
  have hon := htask'.on (fun m : {n : ℕ // 2 ≤ n} =>
    ((q m.val, List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val)),
      physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
        List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
          phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))))
  refine (hon.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mono ?_ ?_
  · intro m
    have h := hscan_bound m
    calc C0 * (size ((q m.val, List.ofFn (fun i : Fin m.val =>
              phrase (Nat.clog 2 m.val) i.val)),
            physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
              List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
                phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))) + 1) ^ e0
        ≤ C0 * (100 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3) ^ e0 :=
          Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left h e0)
      _ = C0 * 100 ^ e0 *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0) := by
          rw [mul_pow, ← pow_mul]; ring
  · intro m
    have h := hscan_bound m
    calc C0 * (size ((q m.val, List.ofFn (fun i : Fin m.val =>
              phrase (Nat.clog 2 m.val) i.val)),
            physicalCoeffScan ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
              List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 m.val) ^ (6 * Nat.clog 2 m.val)) =>
                phrase (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) r.val))) + 1) ^ e0
        ≤ C0 * (100 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 3) ^ e0 :=
          Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left h e0)
      _ = C0 * 100 ^ e0 *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (3 * e0) := by
          rw [mul_pow, ← pow_mul]; ring

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeJoinTail_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
