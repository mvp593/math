/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartBatch

/-!
# Chapter 03, N1 gate: generic digit-action semantics (no tape in this lane)

Chapter 03 (`intmult-handoff/completion-proof/03-native-predictor-repair.md`,
§"N1 gate") fixes a bank order `(prefix, digit, suffix)` with suffix size `S`,
so a word at `(u, h, r)` sits at flat ordinal

  `u * (b0 * S) + h * S + r = (u * b0 + h) * S + r`.

This file proves the *pure semantics* of that digit action over an arbitrary
field `K`, for arbitrary prefix count `P`, digit radix `b`, and suffix count
`S`:

* an explicit bijection `idxEquiv : (Fin P × Fin b) × Fin S ≃ Fin (P*b*S)`
  (`finProdFinEquiv` twice) realising the ordinal `(p*b + h)*S + r`, with the
  flat accessor identified with the triple accessor along it;
* one paired update: destination digit `h2` accumulates old value plus
  `c * src(p, h1, r)` at the *same* `(p, r)`, reading the source bank as the
  fixed, immutable input; every other destination digit is untouched;
* after an ordered list of enabled pairs `(h1, h2, c)`, the destination at
  `(p, h, r)` is its old value plus the sum, over the pairs in list order
  whose output digit is `h`, of `c * src(p, h1, r)` (prefix/`take` form, the
  zero-scratch form, and the flat form along `idxEquiv` included);
* the clock-advance specialization `h ↦ (h+1) % b`, including the wrap
  `b-1 ↦ 0`, and its iterate returning to the start after `b` advances.

No `BoundedTask`/tape statement is made or needed here: this is the semantic
lemma the N1 digit action must realise. No assumptions are used beyond `K`
being a field (only its ring structure is exercised).
-/

namespace AdaptiveNativeDigitOrdinal

variable {K : Type*} [Field K] {P b S : ℕ}

/-! ## §1 The ordinal bijection `(p, h, r) ↦ (p*b + h)*S + r` -/

/-- The flat ordinal bijection, built from `finProdFinEquiv` twice. -/
def idxEquiv : (Fin P × Fin b) × Fin S ≃ Fin (P * b * S) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin S))).trans finProdFinEquiv

/-- The flat index of the triple `(p, h, r)`. -/
def idx (p : Fin P) (h : Fin b) (r : Fin S) : Fin (P * b * S) :=
  idxEquiv ((p, h), r)

/-- The ordinal of `(p, h, r)` is `(p*b + h)*S + r`, as in chapter 03 N1. -/
theorem idx_val (p : Fin P) (h : Fin b) (r : Fin S) :
    (idx p h r).val = (p.val * b + h.val) * S + r.val := by
  show ((finProdFinEquiv ((finProdFinEquiv (p, h), r))).val) = _
  simp [finProdFinEquiv]
  ring

/-- Every flat index is uniquely a triple `(p, h, r)`. -/
theorem idx_surjective : Function.Surjective (fun q : (Fin P × Fin b) × Fin S =>
    idx q.1.1 q.1.2 q.2) := by
  intro i
  exact ⟨idxEquiv.symm i, by simp [idx]⟩

/-- `idx` is injective on triples. -/
theorem idx_injective : Function.Injective (fun q : (Fin P × Fin b) × Fin S =>
    idx q.1.1 q.1.2 q.2) :=
  fun _ _ h => idxEquiv.injective h

/-- A bank addressed by triples `(prefix, digit, suffix)`. -/
abbrev TBank (P b S : ℕ) (K : Type*) := Fin P → Fin b → Fin S → K

/-- Flatten a triple bank along `idxEquiv`. -/
def toFlat (t : TBank P b S K) : Fin (P * b * S) → K :=
  fun i => t (idxEquiv.symm i).1.1 (idxEquiv.symm i).1.2 (idxEquiv.symm i).2

/-- Unflatten a flat bank along `idxEquiv`. -/
def ofFlat (f : Fin (P * b * S) → K) : TBank P b S K :=
  fun p h r => f (idx p h r)

theorem toFlat_idx (t : TBank P b S K) (p : Fin P) (h : Fin b) (r : Fin S) :
    toFlat t (idx p h r) = t p h r := by
  simp [toFlat, idx]

theorem ofFlat_toFlat (t : TBank P b S K) : ofFlat (toFlat t) = t := by
  funext p h r
  simp [ofFlat, toFlat_idx]

theorem toFlat_ofFlat (f : Fin (P * b * S) → K) : toFlat (ofFlat f) = f := by
  funext i
  obtain ⟨⟨⟨p, h⟩, r⟩, rfl⟩ := idxEquiv.surjective i
  have h1 : idxEquiv.symm (idxEquiv ((p, h), r)) = ((p, h), r) :=
    idxEquiv.symm_apply_apply _
  unfold toFlat ofFlat
  rw [h1]
  rfl

/-! ## §2 One paired digit update -/

/-- One paired update along the digit axis: at the same prefix `p` and suffix
`r`, destination digit `h2` gains `c * src p h1 r`; the source `src` is read
only (immutable input), and every other destination digit is unchanged. -/
def pairedUpdate (src dst : TBank P b S K) (h1 h2 : Fin b) (c : K) :
    TBank P b S K :=
  fun p h r => if h = h2 then dst p h r + c * src p h1 r else dst p h r

theorem pairedUpdate_at (src dst : TBank P b S K) (h1 h2 : Fin b) (c : K)
    (p : Fin P) (r : Fin S) :
    pairedUpdate src dst h1 h2 c p h2 r = dst p h2 r + c * src p h1 r := by
  simp [pairedUpdate]

theorem pairedUpdate_of_ne (src dst : TBank P b S K) (h1 h2 h : Fin b) (c : K)
    (p : Fin P) (r : Fin S) (hne : h ≠ h2) :
    pairedUpdate src dst h1 h2 c p h r = dst p h r := by
  simp [pairedUpdate, hne]

theorem pairedUpdate_apply (src dst : TBank P b S K) (h1 h2 h : Fin b) (c : K)
    (p : Fin P) (r : Fin S) :
    pairedUpdate src dst h1 h2 c p h r =
      dst p h r + (if h = h2 then c * src p h1 r else 0) := by
  by_cases h' : h = h2 <;> simp [pairedUpdate, h']

/-- The paired update read at the flat ordinal `(p*b + h2)*S + r`:
destination old value plus `c` times the source word at the *same* `(p, r)`
and source digit `h1`. -/
theorem pairedUpdate_flat (src dst : TBank P b S K) (h1 h2 : Fin b) (c : K)
    (p : Fin P) (r : Fin S) :
    toFlat (pairedUpdate src dst h1 h2 c) (idx p h2 r) =
      toFlat dst (idx p h2 r) + c * toFlat src (idx p h1 r) := by
  simp [toFlat_idx, pairedUpdate_at]

theorem pairedUpdate_flat_of_ne (src dst : TBank P b S K) (h1 h2 h : Fin b) (c : K)
    (p : Fin P) (r : Fin S) (hne : h ≠ h2) :
    toFlat (pairedUpdate src dst h1 h2 c) (idx p h r) =
      toFlat dst (idx p h r) := by
  simp [toFlat_idx, pairedUpdate_of_ne src dst h1 h2 h c p r hne]

/-! ## §3 An ordered list of enabled pairs -/

/-- An enabled pair: source digit `h1`, output (destination) digit `h2`,
scalar `c`. -/
abbrev Pair (b : ℕ) (K : Type*) := Fin b × Fin b × K

/-- Run an ordered list of enabled pairs, in list order, each one a
`pairedUpdate` reading the fixed source `src`. -/
def runPairs (src dst : TBank P b S K) (pairs : List (Pair b K)) :
    TBank P b S K :=
  pairs.foldl (fun acc e => pairedUpdate src acc e.1 e.2.1 e.2.2) dst

/-- The accumulated contribution at `(p, h, r)` from an ordered pair list:
the sum, in list order, of `c * src p h1 r` over pairs whose output digit
is `h`. -/
def contrib (src : TBank P b S K) (p : Fin P) (h : Fin b) (r : Fin S) :
    List (Pair b K) → K
  | [] => 0
  | (h1, h2, c) :: rest =>
      (if h2 = h then c * src p h1 r else 0) + contrib src p h r rest

/-- Main N1 invariant: after the ordered list of enabled pairs, each
destination equals its old value plus the sum over matching output digit. -/
theorem runPairs_apply (src dst : TBank P b S K) (pairs : List (Pair b K))
    (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src dst pairs p h r = dst p h r + contrib src p h r pairs := by
  induction pairs generalizing dst with
  | nil => simp [runPairs, contrib]
  | cons e rest ih =>
      obtain ⟨h1, h2, c⟩ := e
      simp only [runPairs, List.foldl_cons] at ih ⊢
      rw [ih]
      by_cases hh : h = h2
      · simp [pairedUpdate, contrib, hh, eq_comm]
        ring
      · have hh' : h2 ≠ h := fun hh2 => hh hh2.symm
        simp [pairedUpdate, contrib, hh, hh']

/-- The contribution is the `List.sum` over the filtered matching pairs. -/
theorem contrib_eq_sum (src : TBank P b S K) (p : Fin P) (h : Fin b) (r : Fin S)
    (pairs : List (Pair b K)) :
    contrib src p h r pairs =
      ((pairs.filter (fun e => e.2.1 = h)).map (fun e => e.2.2 * src p e.1 r)).sum := by
  induction pairs with
  | nil => simp [contrib]
  | cons e rest ih =>
      obtain ⟨h1, h2, c⟩ := e
      by_cases hh : h2 = h <;> simp [contrib, ih, hh, List.sum_cons]

/-- Flat form of the main invariant, at ordinal `(p*b + h)*S + r`. -/
theorem runPairs_flat (src dst : TBank P b S K) (pairs : List (Pair b K))
    (p : Fin P) (h : Fin b) (r : Fin S) :
    toFlat (runPairs src dst pairs) (idx p h r) =
      toFlat dst (idx p h r) + contrib src p h r pairs := by
  simp [toFlat_idx, runPairs_apply]

/-- Prefix form: after the first `i` enabled pairs, each destination is its
old value plus the sum over those `i` pairs with matching output digit. -/
theorem runPairs_take_apply (src dst : TBank P b S K) (pairs : List (Pair b K))
    (i : ℕ) (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src dst (pairs.take i) p h r =
      dst p h r + contrib src p h r (pairs.take i) :=
  runPairs_apply src dst _ p h r

/-- Zero-scratch form (chapter 03 N1): starting from a zero destination bank,
after the first `i` enabled pairs each destination is exactly the sum over
those pairs with its output digit. -/
theorem runPairs_zero_take (src : TBank P b S K) (pairs : List (Pair b K))
    (i : ℕ) (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (pairs.take i) p h r =
      contrib src p h r (pairs.take i) := by
  simp [runPairs_take_apply]

/-- A destination digit that no enabled pair outputs is left unchanged. -/
theorem runPairs_apply_of_none (src dst : TBank P b S K) (pairs : List (Pair b K))
    (p : Fin P) (h : Fin b) (r : Fin S)
    (hnone : ∀ e ∈ pairs, e.2.1 ≠ h) :
    runPairs src dst pairs p h r = dst p h r := by
  rw [runPairs_apply]
  have hz : contrib src p h r pairs = 0 := by
    induction pairs with
    | nil => rfl
    | cons e rest ih =>
        obtain ⟨h1, h2, c⟩ := e
        have h1' : h2 ≠ h := hnone _ (List.mem_cons_self)
        have hrest : ∀ e ∈ rest, e.2.1 ≠ h :=
          fun e he => hnone e (List.mem_cons_of_mem _ he)
        simp [contrib, h1', ih hrest]
  simp [hz]

/-- One pair: the destination digit `h2` gains `c * src p h1 r`, all other
digits unchanged. -/
theorem runPairs_singleton (src dst : TBank P b S K) (h1 h2 : Fin b) (c : K)
    (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src dst [(h1, h2, c)] p h r =
      dst p h r + (if h2 = h then c * src p h1 r else 0) := by
  simp [runPairs_apply, contrib]

/-! ## §4 Clock advance and the wrap specialization -/

/-- One clock step `h ↦ (h+1) % b` on a radix-`b` digit. -/
def clockAdvance [NeZero b] (h : Fin b) : Fin b :=
  ⟨(h.val + 1) % b, Nat.mod_lt _ (NeZero.pos b)⟩

theorem clockAdvance_val [NeZero b] (h : Fin b) :
    (clockAdvance h).val = (h.val + 1) % b := rfl

/-- The wrap: the last digit `b-1` advances to digit `0`. -/
theorem clockAdvance_last [NeZero b] (hb : 0 < b) :
    clockAdvance (⟨b - 1, by omega⟩ : Fin b) = 0 := by
  apply Fin.ext
  simp only [clockAdvance_val, Fin.val_zero]
  have : b - 1 + 1 = b := by omega
  rw [this]
  exact Nat.mod_self b

/-- `n` clock advances from `h`, as `(h + n) % b`. -/
def clockAfter [NeZero b] (h : Fin b) (n : ℕ) : Fin b :=
  ⟨(h.val + n) % b, Nat.mod_lt _ (NeZero.pos b)⟩

theorem clockAfter_val [NeZero b] (h : Fin b) (n : ℕ) :
    (clockAfter h n).val = (h.val + n) % b := rfl

theorem clockAfter_zero [NeZero b] (h : Fin b) : clockAfter h 0 = h := by
  apply Fin.ext
  simp [clockAfter_val, Nat.mod_eq_of_lt h.isLt]

theorem clockAfter_succ [NeZero b] (h : Fin b) (n : ℕ) :
    clockAfter h (n + 1) = clockAdvance (clockAfter h n) := by
  apply Fin.ext
  simp only [clockAfter_val, clockAdvance_val]
  have hmod : ((h.val + n) % b + 1) % b = (h.val + n + 1) % b :=
    Nat.mod_add_mod (h.val + n) b 1
  rw [hmod]
  congr 1

/-- A full clock cycle of `b` advances returns every digit to itself
(the wrap is exact, using `q^b = 1`-style periodicity `b ≡ 0`). -/
theorem clockAfter_b [NeZero b] (h : Fin b) : clockAfter h b = h := by
  apply Fin.ext
  simp only [clockAfter_val]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h.isLt]

/-- The clock pair `(h, h+1 mod b, 1)`: one advance step moves the source
digit `h` (coefficient `1`) into destination digit `clockAdvance h`. -/
theorem runPairs_clockAdvance [NeZero b] (src dst : TBank P b S K)
    (h : Fin b) (p : Fin P) (k : Fin b) (r : Fin S) :
    runPairs src dst [(h, clockAdvance h, 1)] p k r =
      dst p k r + (if clockAdvance h = k then src p h r else 0) := by
  simp [runPairs_singleton]

/-- Wrap form stated sharply: the advance of the last digit is `0`, so the
single clock pair `(b-1, clockAdvance (b-1), c)` updates digit `0`. -/
theorem runPairs_clockWrap_apply [NeZero b] (src dst : TBank P b S K)
    (hb : 0 < b) (c : K) (p : Fin P) (r : Fin S) :
    runPairs src dst [(⟨b - 1, by omega⟩, clockAdvance (⟨b - 1, by omega⟩ : Fin b), c)]
        p 0 r =
      dst p 0 r + c * src p ⟨b - 1, by omega⟩ r := by
  rw [clockAdvance_last hb]
  simp [runPairs_singleton]

end AdaptiveNativeDigitOrdinal

#print axioms AdaptiveNativeDigitOrdinal.runPairs_apply
#print axioms AdaptiveNativeDigitOrdinal.runPairs_flat
#print axioms AdaptiveNativeDigitOrdinal.runPairs_clockWrap_apply
#print axioms AdaptiveNativeDigitOrdinal.idx_val
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
