/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import AdaptiveNativePhysicalScan
import AdaptiveNativePhysicalScale

/-! Uniform join of the physical coefficient scan at the native predictor
scale.  For `m ≥ 2`, with `d = Nat.clog 2 m`, `v = 6 * d` and
`R = 2 ^ (d * v)`, the uniform scan `physicalCoeffScan` sends
`((tally d, tally v), raw)` to `physicalCoeffScan ((tally d, tally v), raw)`,
where `raw` is the list of all packed rows `phrase (d * v) r`, with both
time and space bounded by the single uniform budget `C * (R + 1) ^ e`.
The existing uniform `physicalCoeffScan_bounded` task is restricted along
`m ↦ ((tally d, tally v), raw)` and its size polynomial is absorbed into a
power of `R + 1` using `physicalScale_bounds`. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-- A list of words whose entries all have size at most `a` has size at
most `length * (a + 1) + 1`. -/
private theorem size_word_list_le (l : List Word) (a : ℕ)
    (h : ∀ w ∈ l, size w ≤ a) : size l ≤ l.length * (a + 1) + 1 := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    have hws := ih (fun u hu => h u (List.mem_cons_of_mem w hu))
    have hw : size w ≤ a := h w (by simp)
    rw [size_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Size of the packed-row scan input at the native scale:
`size ((tally d, tally v), raw) + 1 ≤ 10 * (R + 1) ^ 2`. -/
private theorem packed_input_size_le {n : ℕ} (hn : 2 ≤ n) :
    size ((tally (Nat.clog 2 n), tally (6 * Nat.clog 2 n)),
      List.ofFn (fun r : Fin ((2 ^ Nat.clog 2 n) ^ (6 * Nat.clog 2 n)) =>
        phrase (Nat.clog 2 n * (6 * Nat.clog 2 n)) r.val)) + 1 ≤
      10 * (2 ^ (Nat.clog 2 n * (6 * Nat.clog 2 n)) + 1) ^ 2 := by
  set d := Nat.clog 2 n with hd
  set v := 6 * d with hv
  set R := 2 ^ (d * v) with hR
  obtain ⟨-, hdvR, -, -⟩ := physicalScale_bounds hn
  have hd_pos : 0 < d := Nat.clog_pos (by norm_num) (by omega)
  have hdR : d ≤ R := by
    calc d ≤ d * v := by
          nth_rewrite 1 [← Nat.mul_one d]
          exact Nat.mul_le_mul_left d (by omega)
      _ ≤ R := hdvR
  have hvR : v ≤ R := by
    calc v ≤ d * v := by
          nth_rewrite 1 [← Nat.one_mul v]
          exact Nat.mul_le_mul_right v hd_pos
      _ ≤ R := hdvR
  have hRpos : 0 < R := by positivity
  have hlen : (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)).length = R := by
    rw [List.length_ofFn, ← pow_mul, hR]
  have hmem : ∀ w ∈ List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val),
      size w ≤ 2 * R + 1 := by
    intro w hw
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hw
    rw [size_word, phrase_length]
    have hdvR' : d * v ≤ R := hdvR
    omega
  have hraw : size (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)) ≤
      R * (2 * R + 2) + 1 := by
    calc size (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val))
        ≤ (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)).length *
            (2 * R + 1 + 1) + 1 := size_word_list_le _ (2 * R + 1) hmem
      _ = R * (2 * R + 2) + 1 := by rw [hlen]
  have htal : size (tally d, tally v) = 2 * d + 2 * v + 3 := by
    simp only [size_prod, size_tally, tally_length]
    ring
  calc size ((tally d, tally v),
        List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)) + 1
      = (size (tally d, tally v) +
          size (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)) + 1) + 1 := by
        rw [size_prod]
    _ ≤ (2 * d + 2 * v + 3) + (R * (2 * R + 2) + 1) + 1 + 1 := by
        have h1 : size (tally d, tally v) +
            size (List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)) + 1 ≤
            (2 * d + 2 * v + 3) + (R * (2 * R + 2) + 1) + 1 := by
          rw [htal]
          exact Nat.add_le_add_right (Nat.add_le_add_left hraw _) 1
        exact Nat.add_le_add_right h1 1
    _ ≤ 10 * (R + 1) ^ 2 := by nlinarith [hdR, hvR, hRpos]

/-- Absorb a size-polynomial factor: if `S + 1 ≤ 10 * (R + 1) ^ 2` then
`(S + 1) ^ e ≤ 10 ^ e * (R + 1) ^ (2 * e)`. -/
private theorem pow_size_le {S R e : ℕ} (hS : S + 1 ≤ 10 * (R + 1) ^ 2) :
    (S + 1) ^ e ≤ 10 ^ e * (R + 1) ^ (2 * e) := by
  calc (S + 1) ^ e ≤ (10 * (R + 1) ^ 2) ^ e := Nat.pow_le_pow_left hS e
    _ = 10 ^ e * ((R + 1) ^ 2) ^ e := mul_pow _ _ _
    _ = 10 ^ e * (R + 1) ^ (2 * e) := by rw [← pow_mul]

/-- The uniform physical coefficient scan at the packed-row input for
`m ≥ 2`, at time and space `C * (R + 1) ^ e` with `R = 2 ^ (d * v)`. -/
theorem physicalCoeffScan_join_bounded :
    ∃ C e : ℕ,
      let budget (m : { n : ℕ // 2 ≤ n }) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        let R := 2 ^ (d * v)
        C * (R + 1) ^ e
      let input (m : { n : ℕ // 2 ≤ n }) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        let raw := List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)
        ((tally d, tally v), raw)
      BoundedTask budget budget (fun m => send (input m))
        (fun m => send (physicalCoeffScan (input m))) := by
  obtain ⟨C₀, e₀, task⟩ := physicalCoeffScan_bounded
  refine ⟨10 + C₀ * 10 ^ e₀, 2 * e₀ + 2, ?_⟩
  let f : { n : ℕ // 2 ≤ n } → (Tally × Tally) × List Word := fun m =>
    let d := Nat.clog 2 m.val
    let v := 6 * d
    let raw := List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)
    ((tally d, tally v), raw)
  have hmain : BoundedTask
      (fun m : { n : ℕ // 2 ≤ n } =>
        (10 + C₀ * 10 ^ e₀) *
          ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2)))
      (fun m : { n : ℕ // 2 ≤ n } =>
        (10 + C₀ * 10 ^ e₀) *
          ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2)))
      (fun m => send (f m)) (fun m => send (physicalCoeffScan (f m))) := by
    refine BoundedTask.mono (task.on f) (fun m => ?_) (fun m => ?_)
    · -- Time bound: `C₀ * (size (f m) + 1) ^ e₀ ≤ budget m`.
      show C₀ * (size (f m) + 1) ^ e₀ ≤
        (10 + C₀ * 10 ^ e₀) *
          ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2))
      have hpow : (size (f m) + 1) ^ e₀ ≤
          10 ^ e₀ * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀) :=
        pow_size_le (packed_input_size_le m.property)
      calc C₀ * (size (f m) + 1) ^ e₀
          ≤ C₀ * (10 ^ e₀ *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀)) :=
            Nat.mul_le_mul_left C₀ hpow
        _ = (C₀ * 10 ^ e₀) *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀) := by
            rw [Nat.mul_assoc]
        _ ≤ (C₀ * 10 ^ e₀) *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
        _ ≤ (10 + C₀ * 10 ^ e₀) *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) := by
            apply Nat.mul_le_mul_right
            omega
    · -- Space bound: `size (f m) + C₀ * (size (f m) + 1) ^ e₀ ≤ budget m`.
      show size (f m) + C₀ * (size (f m) + 1) ^ e₀ ≤
        (10 + C₀ * 10 ^ e₀) *
          ((2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2))
      have hpow : (size (f m) + 1) ^ e₀ ≤
          10 ^ e₀ * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀) :=
        pow_size_le (packed_input_size_le m.property)
      have htime : C₀ * (size (f m) + 1) ^ e₀ ≤
          (C₀ * 10 ^ e₀) *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) := by
        calc C₀ * (size (f m) + 1) ^ e₀
            ≤ C₀ * (10 ^ e₀ *
                (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀)) :=
              Nat.mul_le_mul_left C₀ hpow
          _ = (C₀ * 10 ^ e₀) *
                (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀) := by
              rw [Nat.mul_assoc]
          _ ≤ (C₀ * 10 ^ e₀) *
                (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) :=
              Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      have hsize : size (f m) + 1 ≤
          10 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) := by
        calc size (f m) + 1
            ≤ 10 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 2 :=
              packed_input_size_le m.property
          _ ≤ 10 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) :=
              Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      calc size (f m) + C₀ * (size (f m) + 1) ^ e₀
          ≤ (size (f m) + 1) + (C₀ * 10 ^ e₀) *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) :=
            Nat.add_le_add (by omega) htime
        _ ≤ 10 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) +
              (C₀ * 10 ^ e₀) *
                (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) :=
            Nat.add_le_add_right hsize _
        _ = (10 + C₀ * 10 ^ e₀) *
              (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (2 * e₀ + 2) := by
            rw [add_mul]
  exact hmain

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.physicalCoeffScan_join_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
