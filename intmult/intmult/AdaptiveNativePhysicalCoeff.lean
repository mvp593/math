/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Uniform generation of all raw phrase rows of width `d * v`.

The scaling counter `scalingRunWords` already enumerates the raw phrases
`phrase n j` in numeric order; no extra monic leading bit is appended
(those monic words are exactly the raw rows with `[true]` appended, see
`rawPhraseRows_strip_monic`).  The width is obtained uniformly by
multiplying the two input tallies. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space

/-- Unary multiplication of the two tally inputs (as in `AdaptivePacketSlice`). -/
private def multiplyTally (p : Tally × Tally) : Tally := (p.1.map (fun _ => p.2)).flatten

private theorem multiplyTally_poly : Poly multiplyTally :=
  (Packed.chamber (X := Tally)).compose Easy.flatten.poly

private theorem multiplyTally_eq (a b : ℕ) : multiplyTally (tally a, tally b) = tally (a * b) := by
  induction a with
  | zero => simp [multiplyTally, tally]
  | succ a ih =>
    change ((tally (a + 1)).map (fun _ => tally b)).flatten = _
    rw [tally_succ, List.map_cons, List.flatten_cons]
    change tally b ++ multiplyTally (tally a, tally b) = _
    rw [ih, Nat.succ_mul, Nat.add_comm (a * b)]
    simp only [tally, List.replicate_add]

private theorem multiplyTally_length (p : Tally × Tally) :
    (multiplyTally p).length = p.1.length * p.2.length := by
  simp [multiplyTally, List.length_flatten, List.sum_replicate]

/-- All raw phrases of width `p.1.length * p.2.length`, in fin order. -/
def rawPhraseRows (p : Tally × Tally) : List Word :=
  scalingRunWords (multiplyTally p).length

theorem rawPhraseRows_eq_scaling (p : Tally × Tally) :
    rawPhraseRows p = scalingRunWords (p.1.length * p.2.length) := by
  simp [rawPhraseRows, multiplyTally_length]

private theorem scalingRunWords_ofFn (n : ℕ) :
    scalingRunWords n = List.ofFn (fun j : Fin (2 ^ n) => phrase n j.val) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [scalingRunWords]

/-- The raw rows at `(tally d, tally v)` are exactly all phrases of width
`d * v` in `Fin` order. -/
theorem rawPhraseRows_correct (d v : ℕ) :
    rawPhraseRows (tally d, tally v) =
      List.ofFn (fun i : Fin (2 ^ (d * v)) => phrase (d * v) i.val) := by
  rw [rawPhraseRows_eq_scaling]
  simp only [tally_length]
  exact scalingRunWords_ofFn (d * v)

/-- The monic candidate bank is the raw bank with the extra leading bit
appended; stripping that bit recovers the raw rows. -/
theorem rawPhraseRows_strip_monic (d : ℕ) :
    (binaryModulusTrialCandidates d).map List.dropLast = rawPhraseRows (tally d, tally 1) := by
  rw [binaryModulusTrialCandidates_scaling, rawPhraseRows_eq_scaling]
  simp only [tally_length, Nat.mul_one, List.map_map, Function.comp_def]
  have : (fun x : Word => (x ++ [true]).dropLast) = id := by
    funext x
    simp [List.dropLast_append]
  rw [this, List.map_id]

/-- Uniform task obtained by composing tally multiplication with the
scaling counter.  Its time is polynomial in the input size plus
`12 * binarySearchScale (d * v)`. -/
private theorem rawPhraseRows_task0 :
    ∃ (t : Tally × Tally → ℕ) (e₁ C₁ : ℕ),
      (∀ p, t p ≤ C₁ * (size p + 1) ^ e₁ +
        12 * binarySearchScale (p.1.length * p.2.length)) ∧
      BoundedTask t (fun p => size p + t p)
        (fun p => send p) (fun p => send (rawPhraseRows p)) := by
  obtain ⟨t, ⟨e₁, C₁, ht⟩, mul⟩ := multiplyTally_poly
  have words := scalingRunWords_task.on multiplyTally
  have comp := mul.compose words
  have comp' : Computes
      (fun p : Tally × Tally => t p +
        12 * ((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length)
      rawPhraseRows := by
    refine comp.conform (fun p => rfl) (fun _ => rfl) (fun p => ?_)
    apply congrArg send
    rfl
  refine ⟨fun p => t p + 12 * ((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length,
    e₁, C₁, fun p => ?_, BoundedTask.of_time comp'⟩
  have hlen := multiplyTally_length p
  have hscale : binarySearchScale (p.1.length * p.2.length) =
      ((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length := by
    rw [binarySearchScale, hlen]
  have hb := ht p
  show t p + 12 * ((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length ≤
    C₁ * (size p + 1) ^ e₁ + 12 * binarySearchScale (p.1.length * p.2.length)
  rw [hscale]
  have hassoc : 12 * ((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length =
      12 * (((multiplyTally p).length + 1) * 2 ^ (multiplyTally p).length) := by ring
  rw [hassoc]
  omega

/-- Uniform bounded task on all tally inputs, with budget polynomial in
`size p + binarySearchScale (d * v) + 1`. -/
theorem rawPhraseRows_bounded_all :
    ∃ C e : ℕ,
      BoundedTask
        (fun p : Tally × Tally => C * (size p +
          binarySearchScale (p.1.length * p.2.length) + 1) ^ e)
        (fun p : Tally × Tally => size p + C * (size p +
          binarySearchScale (p.1.length * p.2.length) + 1) ^ e)
        (fun p => send p) (fun p => send (rawPhraseRows p)) := by
  obtain ⟨t, e₁, C₁, ht, bt⟩ := rawPhraseRows_task0
  refine ⟨1, e₁ + 1, bt.bound (C₁ + 14) (C₁ + 14) ?_ ?_⟩
  · intro p
    set B := size p + binarySearchScale (p.1.length * p.2.length) + 1 with hB
    have hBpos : 1 ≤ B := by omega
    have hpow1 : (size p + 1) ^ e₁ ≤ B ^ (e₁ + 1) :=
      (Nat.pow_le_pow_left (by omega) e₁).trans
        (Nat.pow_le_pow_right hBpos (Nat.le_succ e₁))
    have hpow2 : binarySearchScale (p.1.length * p.2.length) ≤ B ^ (e₁ + 1) :=
      (by omega : binarySearchScale (p.1.length * p.2.length) ≤ B).trans
        (Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) B)
    have hmul := Nat.mul_le_mul_left C₁ hpow1
    have h12 := Nat.mul_le_mul_left 12 hpow2
    have h1 : t p + 1 ≤ C₁ * B ^ (e₁ + 1) + 12 * B ^ (e₁ + 1) + 1 := by
      have := ht p
      omega
    have h2 : C₁ * B ^ (e₁ + 1) + 12 * B ^ (e₁ + 1) + 1 ≤ (C₁ + 14) * (B ^ (e₁ + 1) + 1) := by
      have hx : 1 ≤ B ^ (e₁ + 1) := Nat.one_le_pow _ _ hBpos
      rw [Nat.add_mul, Nat.mul_add]
      omega
    refine h1.trans (h2.trans ?_)
    show (C₁ + 14) * (B ^ (e₁ + 1) + 1) ≤ (C₁ + 14) * (1 * B ^ (e₁ + 1) + 1)
    rw [Nat.one_mul]
  · intro p
    set B := size p + binarySearchScale (p.1.length * p.2.length) + 1 with hB
    have hBpos : 1 ≤ B := by omega
    have hpow1 : (size p + 1) ^ e₁ ≤ B ^ (e₁ + 1) :=
      (Nat.pow_le_pow_left (by omega) e₁).trans
        (Nat.pow_le_pow_right hBpos (Nat.le_succ e₁))
    have hpow2 : binarySearchScale (p.1.length * p.2.length) ≤ B ^ (e₁ + 1) :=
      (by omega : binarySearchScale (p.1.length * p.2.length) ≤ B).trans
        (Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) B)
    have hmul := Nat.mul_le_mul_left C₁ hpow1
    have h12 := Nat.mul_le_mul_left 12 hpow2
    have htp := ht p
    have h1 : (size p + t p) + 1 ≤ (C₁ + 14) * (size p + 1 * B ^ (e₁ + 1) + 1) := by
      have hx : (1 : ℕ) ≤ B ^ (e₁ + 1) := Nat.one_le_pow _ _ hBpos
      have hge : B ≤ B ^ (e₁ + 1) := Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) B
      have hpow : size p + 1 ≤ B ^ (e₁ + 1) := (by omega : size p + 1 ≤ B).trans hge
      have hsize' := Nat.mul_le_mul_left (C₁ + 14) hpow
      have htmul : C₁ * (size p + 1) ^ e₁ ≤ C₁ * B ^ (e₁ + 1) := hmul
      have hrep : (C₁ + 14) * (size p + 1 * B ^ (e₁ + 1) + 1) =
          (C₁ + 14) * B ^ (e₁ + 1) + (C₁ + 14) * (size p + 1) := by ring
      have hsplit : (C₁ + 14) * B ^ (e₁ + 1) = C₁ * B ^ (e₁ + 1) + 14 * B ^ (e₁ + 1) := by ring
      rw [hrep, hsplit]
      omega
    refine h1.trans ?_
    show (C₁ + 14) * (size p + 1 * B ^ (e₁ + 1) + 1) ≤
      (C₁ + 14) * (size p + 1 * B ^ (e₁ + 1) + 1)
    exact le_refl _

/-- Uniform bounded task on positive tally inputs: the budget is a fixed
polynomial in `binarySearchScale (d * v) + 1` alone (for `d, v ≥ 1` the
input size is dominated by that scale).  In particular this applies at
`(tally d, tally v)` with `0 < d` and `0 < v`. -/
theorem rawPhraseRows_bounded :
    ∃ C e : ℕ,
      BoundedTask
        (fun p : {p : Tally × Tally // 0 < p.1.length ∧ 0 < p.2.length} =>
          C * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e)
        (fun p : {p : Tally × Tally // 0 < p.1.length ∧ 0 < p.2.length} =>
          size p.val + C * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e)
        (fun p => send p.val) (fun p => send (rawPhraseRows p.val)) := by
  obtain ⟨t, e₁, C₁, ht, bt⟩ := rawPhraseRows_task0
  refine ⟨1, e₁ + 1, (bt.on Subtype.val).bound (C₁ * 3 ^ e₁ + 30) (C₁ * 3 ^ e₁ + 30) ?_ ?_⟩
  · intro p
    obtain ⟨hd, hv⟩ := p.property
    have hdw : p.val.1.length ≤ p.val.1.length * p.val.2.length := Nat.le_mul_of_pos_right _ hv
    have hvw : p.val.2.length ≤ p.val.1.length * p.val.2.length := Nat.le_mul_of_pos_left _ hd
    have hSge : p.val.1.length * p.val.2.length + 1 ≤
        binarySearchScale (p.val.1.length * p.val.2.length) := by
      rw [binarySearchScale]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hsize : size p.val + 1 ≤
        3 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) := by
      have hs : size p.val = 2 * p.val.1.length + 1 + (2 * p.val.2.length + 1) + 1 := by
        simp [size_prod, size_tally]
      rw [hs]
      have hw1 : 1 ≤ p.val.1.length * p.val.2.length := Nat.mul_pos hd hv
      have h2w : p.val.1.length * p.val.2.length + 1 ≤
          2 ^ (p.val.1.length * p.val.2.length) := Nat.lt_two_pow_self
      have hS2 : (p.val.1.length * p.val.2.length + 1) *
            (p.val.1.length * p.val.2.length + 1) ≤
          binarySearchScale (p.val.1.length * p.val.2.length) := by
        rw [binarySearchScale]
        exact Nat.mul_le_mul_left _ h2w
      have hexp : (p.val.1.length * p.val.2.length + 1) *
            (p.val.1.length * p.val.2.length + 1) =
          (p.val.1.length * p.val.2.length) * (p.val.1.length * p.val.2.length) +
            2 * (p.val.1.length * p.val.2.length) + 1 := by ring
      omega
    have hpow1 : (size p.val + 1) ^ e₁ ≤
        3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by
      calc (size p.val + 1) ^ e₁ ≤
            (3 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1)) ^ e₁ :=
          Nat.pow_le_pow_left hsize e₁
        _ = 3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e₁ :=
          Nat.mul_pow _ _ _
        _ ≤ 3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ e₁))
    have hpow2 : binarySearchScale (p.val.1.length * p.val.2.length) ≤
        (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) _)
    have hmul := Nat.mul_le_mul_left C₁ hpow1
    have h12 := Nat.mul_le_mul_left 12 hpow2
    have htp := ht p.val
    have h1 : t p.val + 1 ≤
        C₁ * (3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) +
        12 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1 := by omega
    have h2 : C₁ * (3 ^ e₁ *
          (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) +
        12 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1 ≤
        (C₁ * 3 ^ e₁ + 30) *
          ((binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1) := by
      have hx : 1 ≤ (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
        Nat.one_le_pow _ _ (by omega)
      have hrewrite : C₁ * (3 ^ e₁ *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) =
          (C₁ * 3 ^ e₁) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by ring
      rw [hrewrite, Nat.add_mul, Nat.mul_add]
      omega
    refine h1.trans (h2.trans ?_)
    show (C₁ * 3 ^ e₁ + 30) * (
        (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1) ≤
      (C₁ * 3 ^ e₁ + 30) * (1 *
        (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1)
    rw [Nat.one_mul]
  · intro p
    obtain ⟨hd, hv⟩ := p.property
    have hdw : p.val.1.length ≤ p.val.1.length * p.val.2.length := Nat.le_mul_of_pos_right _ hv
    have hvw : p.val.2.length ≤ p.val.1.length * p.val.2.length := Nat.le_mul_of_pos_left _ hd
    have hSge : p.val.1.length * p.val.2.length + 1 ≤
        binarySearchScale (p.val.1.length * p.val.2.length) := by
      rw [binarySearchScale]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hsize : size p.val + 1 ≤
        3 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) := by
      have hs : size p.val = 2 * p.val.1.length + 1 + (2 * p.val.2.length + 1) + 1 := by
        simp [size_prod, size_tally]
      rw [hs]
      have hw1 : 1 ≤ p.val.1.length * p.val.2.length := Nat.mul_pos hd hv
      have h2w : p.val.1.length * p.val.2.length + 1 ≤
          2 ^ (p.val.1.length * p.val.2.length) := Nat.lt_two_pow_self
      have hS2 : (p.val.1.length * p.val.2.length + 1) *
            (p.val.1.length * p.val.2.length + 1) ≤
          binarySearchScale (p.val.1.length * p.val.2.length) := by
        rw [binarySearchScale]
        exact Nat.mul_le_mul_left _ h2w
      have hexp : (p.val.1.length * p.val.2.length + 1) *
            (p.val.1.length * p.val.2.length + 1) =
          (p.val.1.length * p.val.2.length) * (p.val.1.length * p.val.2.length) +
            2 * (p.val.1.length * p.val.2.length) + 1 := by ring
      omega
    have hpow1 : (size p.val + 1) ^ e₁ ≤
        3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by
      calc (size p.val + 1) ^ e₁ ≤
            (3 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1)) ^ e₁ :=
          Nat.pow_le_pow_left hsize e₁
        _ = 3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ e₁ :=
          Nat.mul_pow _ _ _
        _ ≤ 3 ^ e₁ * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ e₁))
    have hpow2 : binarySearchScale (p.val.1.length * p.val.2.length) ≤
        (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) _)
    have hmul := Nat.mul_le_mul_left C₁ hpow1
    have h12 := Nat.mul_le_mul_left 12 hpow2
    have htp := ht p.val
    have h1 : (size p.val + t p.val) + 1 ≤
        (C₁ * 3 ^ e₁ + 30) * (size p.val +
          1 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1) := by
      have hx : 1 ≤
          (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
        Nat.one_le_pow _ _ (by omega)
      have hrep : (C₁ * 3 ^ e₁ + 30) * (size p.val +
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1) =
          (C₁ * 3 ^ e₁ + 30) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) +
          (C₁ * 3 ^ e₁ + 30) * (size p.val + 1) := by ring
      have hrewrite : C₁ * (3 ^ e₁ *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) =
          (C₁ * 3 ^ e₁) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by ring
      have hge : binarySearchScale (p.val.1.length * p.val.2.length) + 1 ≤
          (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
        Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) _
      have hsplit : (C₁ * 3 ^ e₁ + 30) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) =
          (C₁ * 3 ^ e₁) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) +
          30 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by ring
      have hpow3 : size p.val + 1 ≤ 3 *
          (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by
        have hge2 : (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ≤
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) :=
          Nat.le_self_pow (by omega : e₁ + 1 ≠ 0) _
        have hmul3 := Nat.mul_le_mul_left 3 hge2
        omega
      have hsize3 := Nat.mul_le_mul_left (C₁ * 3 ^ e₁ + 30) hpow3
      have heq3 : (C₁ * 3 ^ e₁ + 30) * (3 *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) =
          3 * ((C₁ * 3 ^ e₁ + 30) *
            (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) := by ring
      rw [heq3] at hsize3
      rw [hsplit] at hsize3
      have hsize4 : (C₁ * 3 ^ e₁ + 30) * (size p.val + 1) ≤
          3 * ((C₁ * 3 ^ e₁) * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) +
            30 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) := hsize3
      rw [show size p.val + 1 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1 = size p.val + (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1 by ring, hrep, hsplit]
      have htake : (C₁ * 3 ^ e₁) * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) ≤
          (C₁ * 3 ^ e₁ + 30) * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) := by
        exact Nat.mul_le_mul_right _ (by omega)
      have h14 : 30 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) ≤
          2 * (30 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1)) := by
        omega
      omega
    refine h1.trans ?_
    show (C₁ * 3 ^ e₁ + 30) * (size p.val +
        1 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1) ≤
      (C₁ * 3 ^ e₁ + 30) * (size p.val +
        1 * (binarySearchScale (p.val.1.length * p.val.2.length) + 1) ^ (e₁ + 1) + 1)
    exact le_refl _

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.rawPhraseRows_correct
#print axioms AdaptiveTape.NativeGood.rawPhraseRows_bounded
#print axioms AdaptiveTape.NativeGood.rawPhraseRows_bounded_all
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
