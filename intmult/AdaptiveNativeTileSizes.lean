/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Serialization budgets for a nested tile bank

Generic size estimates for a bank
`List (List (List (List Word)))`: at most `P` prefixes (tiles), each
with at most `b` digits, each digit with at most `S` records, each
record with at most `k` words, and each word of length at most `w`.
Exact-shape banks (`length = P`, resp. `b`, resp. `S`) are the special
case of these `≤` hypotheses.

For `0 < b` and `0 < S` the serialized bank, its flattenings to records
and to words, and the bank augmented by the distributing pair
`(tally h1, tally h2)` attached **once per prefix** (with `h1, h2 < b`)
all satisfy

`size _ ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2`.

The estimates use the exact list-size identity
`size l = l.length + 1 + ∑ x ∈ l, size x` level by level:
a record costs at most `3(k+w+2)^2`, a digit at most `5S(k+w+2)^2`,
a tile at most `7bS(k+w+2)^2`; the per-prefix distributing pair adds at
most `4b` per tile.
-/

namespace AdaptiveTape.NativeTileSizes

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

/-! ## §1. Exact list-size bound and a sum bound -/

/-- Sharp list bound: `size l ≤ l.length + 1 + l.length * B` when every
element has size at most `B`. -/
theorem size_list_le_length_add {X : Type} [Codec X] (l : List X) {B : ℕ}
    (hB : ∀ x ∈ l, size x ≤ B) :
    size l ≤ l.length + 1 + l.length * B := by
  induction l with
  | nil => simp [size_nil]
  | cons x xs ih =>
    have hx : size x ≤ B := hB x (by simp)
    have hxs : ∀ y ∈ xs, size y ≤ B := fun y hy => hB y (List.mem_cons_of_mem x hy)
    specialize ih hxs
    have hmul : (xs.length + 1) * B = xs.length * B + B := by ring
    simp only [List.length_cons]
    rw [size_cons]
    omega

/-- Sum of a mapped list bounded by `length * B`. -/
theorem sum_map_le_length_mul {α : Type} (l : List α) (f : α → ℕ) {B : ℕ}
    (hB : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : f x ≤ B := hB x (by simp)
    have ih' := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (xs.length + 1) * B = xs.length * B + B := by ring
    omega

/-! ## §2. Shape predicates for the nested bank -/

/-- A record: at most `k` words, each of length at most `w`. -/
def RecordBound (k w : ℕ) (r : List Word) : Prop :=
  r.length ≤ k ∧ ∀ wd ∈ r, wd.length ≤ w

/-- A digit block: at most `S` records. -/
def DigitBound (S k w : ℕ) (d : List (List Word)) : Prop :=
  d.length ≤ S ∧ ∀ r ∈ d, RecordBound k w r

/-- A tile (one prefix): at most `b` digit blocks. -/
def TileBound (b S k w : ℕ) (t : List (List (List Word))) : Prop :=
  t.length ≤ b ∧ ∀ d ∈ t, DigitBound S k w d

/-- The bank: at most `P` tiles. -/
def BankBound (P b S k w : ℕ) (bank : List (List (List (List Word)))) : Prop :=
  bank.length ≤ P ∧ ∀ t ∈ bank, TileBound b S k w t

/-! ## §3. Level-by-level size estimates -/

theorem sq_le_sq_add (k w : ℕ) : (k + w + 2) ≤ (k + w + 2) ^ 2 := by
  calc (k + w + 2) = (k + w + 2) * 1 := (mul_one _).symm
    _ ≤ (k + w + 2) * (k + w + 2) := by gcongr; omega
    _ = (k + w + 2) ^ 2 := by ring

theorem one_le_sq (k w : ℕ) : 1 ≤ (k + w + 2) ^ 2 :=
  (sq_le_sq_add k w).trans' (by omega)

/-- A record costs at most `3(k+w+2)^2`. -/
theorem record_size_le {k w : ℕ} {r : List Word} (hr : RecordBound k w r) :
    size r ≤ 3 * (k + w + 2) ^ 2 := by
  have hword : ∀ wd ∈ r, size wd ≤ 2 * w + 1 := by
    intro wd hwd
    rw [size_word]
    have := hr.2 wd hwd
    omega
  have h1 := size_list_le_length_add r hword
  have hlen : r.length ≤ k := hr.1
  have h2 : size r ≤ k + 1 + k * (2 * w + 1) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hQ := sq_le_sq_add k w
  have hk1 : k + 1 ≤ (k + w + 2) ^ 2 := by
    refine (by omega : k + 1 ≤ k + w + 2).trans hQ
  have hprod : k * (2 * w + 1) ≤ 2 * (k + w + 2) ^ 2 := by
    calc k * (2 * w + 1) ≤ (k + w + 2) * (2 * (k + w + 2)) := by
          apply Nat.mul_le_mul <;> omega
      _ = 2 * (k + w + 2) ^ 2 := by ring
  calc k + 1 + k * (2 * w + 1)
      ≤ (k + w + 2) ^ 2 + 2 * (k + w + 2) ^ 2 := Nat.add_le_add hk1 hprod
    _ = 3 * (k + w + 2) ^ 2 := by ring

/-- A digit block of `S` records costs at most `5S(k+w+2)^2`. -/
theorem digit_size_le {S k w : ℕ} (hS : 0 < S) {d : List (List Word)}
    (hd : DigitBound S k w d) :
    size d ≤ 5 * S * (k + w + 2) ^ 2 := by
  have h1 := size_list_le_length_add d (fun r hr => record_size_le (hd.2 r hr))
  have hlen : d.length ≤ S := hd.1
  have h2 : size d ≤ S + 1 + S * (3 * (k + w + 2) ^ 2) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hQ := one_le_sq k w
  have e1 : S + 1 ≤ 2 * S * (k + w + 2) ^ 2 := by
    calc S + 1 ≤ 2 * S := by omega
      _ = 2 * S * 1 := by ring
      _ ≤ 2 * S * (k + w + 2) ^ 2 := by gcongr
  have e2 : S * (3 * (k + w + 2) ^ 2) = 3 * S * (k + w + 2) ^ 2 := by ring
  calc S + 1 + S * (3 * (k + w + 2) ^ 2)
      ≤ 2 * S * (k + w + 2) ^ 2 + 3 * S * (k + w + 2) ^ 2 := by
        rw [e2]; exact Nat.add_le_add e1 le_rfl
    _ = 5 * S * (k + w + 2) ^ 2 := by ring

/-- A tile of `b` digits costs at most `7bS(k+w+2)^2`. -/
theorem tile_size_le {b S k w : ℕ} (hb : 0 < b) (hS : 0 < S)
    {t : List (List (List Word))} (ht : TileBound b S k w t) :
    size t ≤ 7 * b * S * (k + w + 2) ^ 2 := by
  have h1 := size_list_le_length_add t
    (fun d hd => digit_size_le hS (ht.2 d hd))
  have hlen : t.length ≤ b := ht.1
  have h2 : size t ≤ b + 1 + b * (5 * S * (k + w + 2) ^ 2) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hSQ : 1 ≤ S * (k + w + 2) ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := one_le_sq k w; omega))
  have e1 : b + 1 ≤ 2 * b * S * (k + w + 2) ^ 2 := by
    calc b + 1 ≤ 2 * b := by omega
      _ = 2 * b * 1 := by ring
      _ ≤ 2 * b * (S * (k + w + 2) ^ 2) := by gcongr
      _ = 2 * b * S * (k + w + 2) ^ 2 := by ring
  have e2 : b * (5 * S * (k + w + 2) ^ 2) = 5 * b * S * (k + w + 2) ^ 2 := by ring
  calc b + 1 + b * (5 * S * (k + w + 2) ^ 2)
      ≤ 2 * b * S * (k + w + 2) ^ 2 + 5 * b * S * (k + w + 2) ^ 2 := by
        rw [e2]; exact Nat.add_le_add e1 le_rfl
    _ = 7 * b * S * (k + w + 2) ^ 2 := by ring

/-- Increment term: `P + 1 ≤ (P*b*S + 1) * (k+w+2)^2` for `0 < b`, `0 < S`. -/
theorem prefix_add_one_le {P b S k w : ℕ} (hb : 0 < b) (hS : 0 < S) :
    P + 1 ≤ (P * b * S + 1) * (k + w + 2) ^ 2 := by
  have hPbS : P ≤ P * b * S := by
    calc P = P * 1 := (mul_one _).symm
      _ ≤ P * (b * S) := by
        apply Nat.mul_le_mul_left
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      _ = P * b * S := by ring
  refine (by omega : P + 1 ≤ P * b * S + 1).trans ?_
  calc P * b * S + 1 = (P * b * S + 1) * 1 := (mul_one _).symm
    _ ≤ (P * b * S + 1) * (k + w + 2) ^ 2 := by
      apply Nat.mul_le_mul_left
      exact one_le_sq k w

/-- `(PbS+1) ≤ (PbS+1)*(k+w+2)^2`. -/
theorem prod_add_one_le {P b S k w : ℕ} :
    P * b * S + 1 ≤ (P * b * S + 1) * (k + w + 2) ^ 2 := by
  calc P * b * S + 1 = (P * b * S + 1) * 1 := (mul_one _).symm
    _ ≤ (P * b * S + 1) * (k + w + 2) ^ 2 :=
        Nat.mul_le_mul_left _ (one_le_sq k w)

/-- The bank itself: `size bank ≤ 20(PbS+1)(k+w+2)^2`. -/
theorem bank_size_le {P b S k w : ℕ} (hb : 0 < b) (hS : 0 < S)
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    size bank ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
  have h1 := size_list_le_length_add bank
    (fun t ht => tile_size_le hb hS (hbank.2 t ht))
  have hlen : bank.length ≤ P := hbank.1
  have h2 : size bank ≤ P + 1 + P * (7 * b * S * (k + w + 2) ^ 2) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hpref : P + 1 ≤ (P * b * S + 1) * (k + w + 2) ^ 2 :=
    prefix_add_one_le (P := P) (b := b) (S := S) (k := k) (w := w) hb hS
  have hpref' : P * b * S + 1 ≤ (P * b * S + 1) * (k + w + 2) ^ 2 := prod_add_one_le
  have e1 : P * (7 * b * S * (k + w + 2) ^ 2)
      = 7 * (P * b * S) * (k + w + 2) ^ 2 := by ring
  have e2 : P * (7 * b * S * (k + w + 2) ^ 2)
      ≤ 7 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
    rw [e1]
    calc 7 * (P * b * S) * (k + w + 2) ^ 2
        = (7 * (k + w + 2) ^ 2) * (P * b * S) := by ring
      _ ≤ (7 * (k + w + 2) ^ 2) * (P * b * S + 1) := by
          apply Nat.mul_le_mul_left; omega
      _ = 7 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
  calc P + 1 + P * (7 * b * S * (k + w + 2) ^ 2)
      ≤ (P * b * S + 1) * (k + w + 2) ^ 2
          + 7 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
        Nat.add_le_add hpref e2
    _ = 8 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
    _ ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
        apply Nat.mul_le_mul_right; omega

/-! ## §4. Flattened records and words -/

theorem recordBound_of_mem_flatten_flatten {P b S k w : ℕ}
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank)
    {r : List Word} (hr : r ∈ bank.flatten.flatten) :
    RecordBound k w r := by
  rw [List.mem_flatten] at hr
  obtain ⟨d, hd, hr⟩ := hr
  rw [List.mem_flatten] at hd
  obtain ⟨t, ht, hd⟩ := hd
  exact (hbank.2 t ht).2 d hd |>.2 r hr

theorem flatten_length_le {P b S k w : ℕ}
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    bank.flatten.length ≤ P * b := by
  rw [List.length_flatten]
  refine (sum_map_le_length_mul bank List.length
    (fun t ht => (hbank.2 t ht).1)).trans ?_
  exact Nat.mul_le_mul_right _ hbank.1

theorem flatten_flatten_length_le {P b S k w : ℕ}
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    bank.flatten.flatten.length ≤ P * b * S := by
  rw [List.length_flatten]
  have hdig : ∀ d ∈ bank.flatten, d.length ≤ S := by
    intro d hd
    rw [List.mem_flatten] at hd
    obtain ⟨t, ht, hd⟩ := hd
    exact ((hbank.2 t ht).2 d hd).1
  refine (sum_map_le_length_mul bank.flatten List.length hdig).trans ?_
  calc bank.flatten.length * S ≤ (P * b) * S :=
        Nat.mul_le_mul_right _ (flatten_length_le hbank)
    _ = P * b * S := by ring

theorem flatten_flatten_flatten_length_le {P b S k w : ℕ}
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    bank.flatten.flatten.flatten.length ≤ P * b * S * k := by
  rw [List.length_flatten]
  have hrec : ∀ r ∈ bank.flatten.flatten, r.length ≤ k :=
    fun r hr => (recordBound_of_mem_flatten_flatten hbank hr).1
  refine (sum_map_le_length_mul bank.flatten.flatten List.length hrec).trans ?_
  calc bank.flatten.flatten.length * k ≤ (P * b * S) * k :=
        Nat.mul_le_mul_right _ (flatten_flatten_length_le hbank)
    _ = P * b * S * k := by ring

/-- Flattened records: `size bank.flatten.flatten ≤ 20(PbS+1)(k+w+2)^2`. -/
theorem flat_records_size_le {P b S k w : ℕ} (hb : 0 < b) (hS : 0 < S)
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    size bank.flatten.flatten ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
  have hlen := flatten_flatten_length_le hbank
  have h1 := size_list_le_length_add bank.flatten.flatten
    (fun r hr => record_size_le (recordBound_of_mem_flatten_flatten hbank hr))
  have h2 : size bank.flatten.flatten
      ≤ P * b * S + 1 + (P * b * S) * (3 * (k + w + 2) ^ 2) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hpref := prefix_add_one_le (P := P) (b := b) (S := S) (k := k) (w := w) hb hS
  have e2 : (P * b * S) * (3 * (k + w + 2) ^ 2)
      ≤ 3 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
    calc (P * b * S) * (3 * (k + w + 2) ^ 2)
        = (3 * (k + w + 2) ^ 2) * (P * b * S) := by ring
      _ ≤ (3 * (k + w + 2) ^ 2) * (P * b * S + 1) := by
          apply Nat.mul_le_mul_left; omega
      _ = 3 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
  calc P * b * S + 1 + (P * b * S) * (3 * (k + w + 2) ^ 2)
      ≤ (P * b * S + 1) * (k + w + 2) ^ 2
          + 3 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
        Nat.add_le_add prod_add_one_le e2
    _ = 4 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
    _ ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
        apply Nat.mul_le_mul_right; omega

/-- Flattened words: `size bank.flatten.flatten.flatten ≤ 20(PbS+1)(k+w+2)^2`. -/
theorem flat_words_size_le {P b S k w : ℕ} (hb : 0 < b) (hS : 0 < S)
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    size bank.flatten.flatten.flatten
      ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
  have hlen := flatten_flatten_flatten_length_le hbank
  have hword : ∀ wd ∈ bank.flatten.flatten.flatten, size wd ≤ 2 * w + 1 := by
    intro wd hwd
    rw [List.mem_flatten] at hwd
    obtain ⟨r, hr, hwd⟩ := hwd
    have hrb := recordBound_of_mem_flatten_flatten hbank hr
    rw [size_word]
    have := hrb.2 wd hwd
    omega
  have h1 := size_list_le_length_add bank.flatten.flatten.flatten hword
  have h2 : size bank.flatten.flatten.flatten
      ≤ P * b * S * k + 1 + (P * b * S * k) * (2 * w + 1) := by
    refine h1.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine h2.trans ?_
  have hQ := sq_le_sq_add k w
  have e1 : P * b * S * k + 1 ≤ (P * b * S + 1) * (k + w + 2) ^ 2 := by
    have hkQ : k ≤ (k + w + 2) ^ 2 := (by omega : k ≤ k + w + 2).trans hQ
    have hmul : (P * b * S) * k ≤ (P * b * S) * (k + w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ hkQ
    have e : P * b * S * k = (P * b * S) * k := by ring
    rw [e]
    calc (P * b * S) * k + 1
        ≤ (P * b * S) * (k + w + 2) ^ 2 + (k + w + 2) ^ 2 :=
          Nat.add_le_add hmul (one_le_sq k w)
      _ = (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
  have e2 : (P * b * S * k) * (2 * w + 1)
      ≤ 2 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
    have hk1 : k ≤ k + w + 2 := by omega
    have hw1 : 2 * w + 1 ≤ 2 * (k + w + 2) := by omega
    calc (P * b * S * k) * (2 * w + 1)
        ≤ ((P * b * S) * (k + w + 2)) * (2 * (k + w + 2)) := by
          apply Nat.mul_le_mul _ hw1
          calc P * b * S * k = (P * b * S) * k := by ring
            _ ≤ (P * b * S) * (k + w + 2) := Nat.mul_le_mul_left _ hk1
      _ = 2 * (P * b * S) * (k + w + 2) ^ 2 := by ring
      _ ≤ 2 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          omega
  calc P * b * S * k + 1 + (P * b * S * k) * (2 * w + 1)
      ≤ (P * b * S + 1) * (k + w + 2) ^ 2
          + 2 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
        Nat.add_le_add e1 e2
    _ = 3 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
    _ ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
        apply Nat.mul_le_mul_right; omega

/-! ## §5. The distributing pair, once per prefix -/

/-- The bank with `(tally h1, tally h2)` attached once to each prefix. -/
def withDistributingPair (h1 h2 : ℕ)
    (bank : List (List (List (List Word)))) :
    List ((Tally × Tally) × List (List (List Word))) :=
  bank.map (fun tile => ((tally h1, tally h2), tile))

/-- The distributing pair itself: `size (tally h1, tally h2) = 2h1+2h2+3 ≤ 4b`
for `h1, h2 < b`. -/
theorem distributing_pair_size_le {b h1 h2 : ℕ} (hh1 : h1 < b) (hh2 : h2 < b) :
    size (tally h1, tally h2) ≤ 4 * b := by
  rw [size_prod, size_tally, size_tally, tally_length, tally_length]
  omega

/-- Size of a per-prefix entry: tile size plus the pair, `≤ 11bS(k+w+2)^2`
(pair plus the outer `+1` is `≤ 4b` when `h1, h2 ≤ b-1`). -/
theorem withDistributingPair_entry_size_le {b S k w h1 h2 : ℕ}
    (hb : 0 < b) (hS : 0 < S) (hh1 : h1 < b) (hh2 : h2 < b)
    {t : List (List (List Word))} (ht : TileBound b S k w t) :
    size ((tally h1, tally h2), t) ≤ 11 * b * S * (k + w + 2) ^ 2 := by
  have htile := tile_size_le hb hS ht
  have hpair : size ((tally h1, tally h2), t)
      = size (tally h1, tally h2) + size t + 1 := size_prod _
  have hps : size (tally h1, tally h2) + 1 ≤ 4 * b := by
    rw [size_prod, size_tally, size_tally, tally_length, tally_length]
    omega
  have hSQ : (1 : ℕ) ≤ S * (k + w + 2) ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (by have := one_le_sq k w; omega))
  have h4b : 4 * b ≤ 4 * b * S * (k + w + 2) ^ 2 := by
    calc 4 * b = (4 * b) * 1 := (mul_one _).symm
      _ ≤ (4 * b) * (S * (k + w + 2) ^ 2) := Nat.mul_le_mul_left _ hSQ
      _ = 4 * b * S * (k + w + 2) ^ 2 := by ring
  calc size ((tally h1, tally h2), t)
      = size (tally h1, tally h2) + size t + 1 := hpair
    _ = (size (tally h1, tally h2) + 1) + size t := by ring
    _ ≤ 4 * b + 7 * b * S * (k + w + 2) ^ 2 := Nat.add_le_add hps htile
    _ ≤ 4 * b * S * (k + w + 2) ^ 2 + 7 * b * S * (k + w + 2) ^ 2 :=
        Nat.add_le_add_right h4b _
    _ = 11 * b * S * (k + w + 2) ^ 2 := by ring

/-- The augmented bank, pair charged once per prefix:
`size (withDistributingPair h1 h2 bank) ≤ 20(PbS+1)(k+w+2)^2`. -/
theorem withDistributingPair_size_le {P b S k w h1 h2 : ℕ}
    (hb : 0 < b) (hS : 0 < S) (hh1 : h1 < b) (hh2 : h2 < b)
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    size (withDistributingPair h1 h2 bank)
      ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
  -- Per entry: tile `≤ 7bSQ^2` plus pair `≤ 4b - 1` (as `2h1+2h2+3+1 ≤ 4b`
  -- when `h1,h2 ≤ b-1`), so each entry is `≤ 11bSQ^2`.
  have hentry : ∀ t ∈ bank, size ((tally h1, tally h2), t)
      ≤ 11 * b * S * (k + w + 2) ^ 2 := by
    intro t ht
    have htile := tile_size_le hb hS (hbank.2 t ht)
    have hpair : size ((tally h1, tally h2), t)
        = size (tally h1, tally h2) + size t + 1 := size_prod _
    have hps : size (tally h1, tally h2) + 1 ≤ 4 * b := by
      rw [size_prod, size_tally, size_tally, tally_length, tally_length]
      omega
    have hSQ : (1 : ℕ) ≤ S * (k + w + 2) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
        (by have := one_le_sq k w; omega))
    have h4b : 4 * b ≤ 4 * b * S * (k + w + 2) ^ 2 := by
      calc 4 * b = (4 * b) * 1 := (mul_one _).symm
        _ ≤ (4 * b) * (S * (k + w + 2) ^ 2) := Nat.mul_le_mul_left _ hSQ
        _ = 4 * b * S * (k + w + 2) ^ 2 := by ring
    calc size ((tally h1, tally h2), t)
        = size (tally h1, tally h2) + size t + 1 := hpair
      _ = (size (tally h1, tally h2) + 1) + size t := by ring
      _ ≤ 4 * b + 7 * b * S * (k + w + 2) ^ 2 := Nat.add_le_add hps htile
      _ ≤ 4 * b * S * (k + w + 2) ^ 2 + 7 * b * S * (k + w + 2) ^ 2 :=
          Nat.add_le_add_right h4b _
      _ = 11 * b * S * (k + w + 2) ^ 2 := by ring
  have hmem : ∀ x ∈ withDistributingPair h1 h2 bank,
      size x ≤ 11 * b * S * (k + w + 2) ^ 2 := by
    intro x hx
    simp only [withDistributingPair, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hentry t ht
  have hlen : (withDistributingPair h1 h2 bank).length ≤ P := by
    show (bank.map _).length ≤ P
    rw [List.length_map]
    exact hbank.1
  have hsize := size_list_le_length_add (withDistributingPair h1 h2 bank) hmem
  have hstep : size (withDistributingPair h1 h2 bank)
      ≤ P + 1 + P * (11 * b * S * (k + w + 2) ^ 2) := by
    refine hsize.trans ?_
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hlen le_rfl)
  refine hstep.trans ?_
  have hpref := prefix_add_one_le (P := P) (b := b) (S := S) (k := k) (w := w) hb hS
  have e2 : P * (11 * b * S * (k + w + 2) ^ 2)
      ≤ 11 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
    have e : P * (11 * b * S * (k + w + 2) ^ 2)
        = 11 * (P * b * S) * (k + w + 2) ^ 2 := by ring
    rw [e]
    calc 11 * (P * b * S) * (k + w + 2) ^ 2
        = (11 * (k + w + 2) ^ 2) * (P * b * S) := by ring
      _ ≤ (11 * (k + w + 2) ^ 2) * (P * b * S + 1) := by
          apply Nat.mul_le_mul_left; omega
      _ = 11 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
  calc P + 1 + P * (11 * b * S * (k + w + 2) ^ 2)
      ≤ (P * b * S + 1) * (k + w + 2) ^ 2
          + 11 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
        Nat.add_le_add hpref e2
    _ = 12 * (P * b * S + 1) * (k + w + 2) ^ 2 := by ring
    _ ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 := by
        apply Nat.mul_le_mul_right; omega

/-! ## §6. Combined budget -/

/-- **Combined serialization budget.** For positive `b, S` and a bank of at
most `P` prefixes, at most `b` digits per prefix, at most `S` records per
digit, at most `k` words per record of length at most `w`: the bank, its
flattening to records, its flattening to words, and the bank with the
distributing pair `(tally h1, tally h2)` (for `h1, h2 < b`) attached once
per prefix, each serialize to at most `20(PbS+1)(k+w+2)^2`. -/
theorem tile_bank_serialization_budgets {P b S k w h1 h2 : ℕ}
    (hb : 0 < b) (hS : 0 < S) (hh1 : h1 < b) (hh2 : h2 < b)
    {bank : List (List (List (List Word)))} (hbank : BankBound P b S k w bank) :
    size bank ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 ∧
    size bank.flatten.flatten ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 ∧
    size bank.flatten.flatten.flatten
      ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 ∧
    size (tally h1, tally h2) ≤ 4 * b ∧
    size (withDistributingPair h1 h2 bank)
      ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
  ⟨bank_size_le hb hS hbank,
   flat_records_size_le hb hS hbank,
   flat_words_size_le hb hS hbank,
   distributing_pair_size_le hh1 hh2,
   withDistributingPair_size_le hb hS hh1 hh2 hbank⟩

#print axioms tile_bank_serialization_budgets
#print axioms bank_size_le
#print axioms flat_records_size_le
#print axioms flat_words_size_le
#print axioms withDistributingPair_size_le

end AdaptiveTape.NativeTileSizes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
