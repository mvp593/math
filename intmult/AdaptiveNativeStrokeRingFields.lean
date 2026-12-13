/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFieldWire

/-!
# Ring-field tally operations in `ZMod n` for arbitrary `NeZero n`

Per chapters 03 (§3: reductions after every scalar operation; the data
ring need not be prime for the tally arithmetic itself) and 04 of
`intmult-handoff/completion-proof`, this file reuses the checked
`Poly` tally wires of `AdaptiveNativeStrokeFieldWire`
(`addFieldT`, `negFieldT`, `subFieldT`, `mulFieldT`, built from
`AdaptiveNativePolyMul` / `AdaptiveTape.NativePrice` leaves) and proves
their exact tally semantics over an arbitrary modulus `n` with
`[NeZero n]` (no primality, no inverse, no hardcoded `m` or `p`):

* `addFieldT (tally n, tally a.val, tally b.val) = tally (a + b).val`
* `negFieldT (tally n, tally a.val) = tally (-a).val`
* `subFieldT (tally n, tally a.val, tally b.val) = tally (a - b).val`
* `mulFieldT (tally n, tally a.val, tally b.val) = tally (a * b).val`

It also builds `Poly` maps `(tally n, b) ↦ tally ((if b then 1 else -1 :
ZMod n).val)` (sign gate coefficient) and
`(tally n, b) ↦ tally ((if b then 1 else 0 : ZMod n).val)` (indicator
gate coefficient), valid also at `n = 1` where every element is `0`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.RingFields38

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.StrokeMinor.FieldWire

variable {n : ℕ} [NeZero n]

/-- If a natural `k` casts to `x : ZMod n`, then `x.val = k % n`
(for arbitrary `NeZero n`, including `n = 1`). -/
theorem val_eq_mod_of_cast_eq {k : ℕ} {x : ZMod n}
    (h : ((k : ℕ) : ZMod n) = x) : x.val = k % n := by
  have hn : 0 < n := NeZero.pos n
  have hlt : k % n < n := Nat.mod_lt _ hn
  have hx : x.val = (((k % n : ℕ)) : ZMod n).val := by
    rw [← h, ZMod.natCast_mod]
  rw [hx, ZMod.val_natCast_of_lt hlt]

/-- Negation value: `(-a).val = (n - a.val) % n` for `a : ZMod n`. -/
theorem neg_val_eq_mod_ring (a : ZMod n) : (-a).val = (n - a.val) % n := by
  apply val_eq_mod_of_cast_eq
  have hle : a.val ≤ n := (ZMod.val_lt a).le
  rw [Nat.cast_sub hle]
  simp [ZMod.natCast_zmod_val]

/-- Subtraction value: `(a - b).val = (a.val + n - b.val) % n` for
`a b : ZMod n`. -/
theorem sub_val_eq_mod_ring (a b : ZMod n) :
    (a - b).val = (a.val + n - b.val) % n := by
  apply val_eq_mod_of_cast_eq
  have hle : b.val ≤ a.val + n := by
    have hb := ZMod.val_lt b
    omega
  rw [Nat.cast_sub hle]
  simp [ZMod.natCast_zmod_val]

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod n`,
`addFieldT` returns `tally (a + b).val`. -/
theorem addFieldT_tally_val_ring (a b : ZMod n) :
    addFieldT (tally n, tally a.val, tally b.val) = tally (a + b).val := by
  rw [addFieldT_tally]
  congr 1
  symm
  apply val_eq_mod_of_cast_eq
  push_cast
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]

/-- The output length is `(a + b).val`, hence `< n`. -/
theorem addFieldT_tally_val_length_lt_ring (a b : ZMod n) :
    (addFieldT (tally n, tally a.val, tally b.val)).length = (a + b).val ∧
      (addFieldT (tally n, tally a.val, tally b.val)).length < n := by
  rw [addFieldT_tally_val_ring, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- **Pointwise semantics**: on the least-residue tally of `a : ZMod n`,
`negFieldT` returns `tally (-a).val`. -/
theorem negFieldT_tally_val_ring (a : ZMod n) :
    negFieldT (tally n, tally a.val) = tally (-a).val := by
  rw [negFieldT_tally, neg_val_eq_mod_ring]

/-- The output length is `(-a).val`, hence `< n`. -/
theorem negFieldT_tally_val_length_lt_ring (a : ZMod n) :
    (negFieldT (tally n, tally a.val)).length = (-a).val ∧
      (negFieldT (tally n, tally a.val)).length < n := by
  rw [negFieldT_tally_val_ring, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod n`,
`subFieldT` returns `tally (a - b).val`. -/
theorem subFieldT_tally_val_ring (a b : ZMod n) :
    subFieldT (tally n, tally a.val, tally b.val) = tally (a - b).val := by
  rw [subFieldT_tally, sub_val_eq_mod_ring]

/-- The output length is `(a - b).val`, hence `< n`. -/
theorem subFieldT_tally_val_length_lt_ring (a b : ZMod n) :
    (subFieldT (tally n, tally a.val, tally b.val)).length = (a - b).val ∧
      (subFieldT (tally n, tally a.val, tally b.val)).length < n := by
  rw [subFieldT_tally_val_ring, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod n`,
`mulFieldT` returns `tally (a * b).val`. -/
theorem mulFieldT_tally_val_ring (a b : ZMod n) :
    mulFieldT (tally n, tally a.val, tally b.val) = tally (a * b).val := by
  rw [mulFieldT_tally]
  congr 1
  symm
  apply val_eq_mod_of_cast_eq
  push_cast
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]

/-- The output length is `(a * b).val`, hence `< n`. -/
theorem mulFieldT_tally_val_length_lt_ring (a b : ZMod n) :
    (mulFieldT (tally n, tally a.val, tally b.val)).length = (a * b).val ∧
      (mulFieldT (tally n, tally a.val, tally b.val)).length < n := by
  rw [mulFieldT_tally_val_ring, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- Cast-back readback: the `addFieldT` output length casts to `a + b`. -/
theorem addFieldT_cast_back_ring (a b : ZMod n) :
    (((addFieldT (tally n, tally a.val, tally b.val)).length : ℕ) : ZMod n) =
      a + b := by
  rw [addFieldT_tally_val_length_lt_ring a b |>.1]
  exact ZMod.natCast_zmod_val _

/-- Cast-back readback: the `negFieldT` output length casts to `-a`. -/
theorem negFieldT_cast_back_ring (a : ZMod n) :
    (((negFieldT (tally n, tally a.val)).length : ℕ) : ZMod n) = -a := by
  rw [negFieldT_tally_val_length_lt_ring a |>.1]
  exact ZMod.natCast_zmod_val _

/-- Cast-back readback: the `subFieldT` output length casts to `a - b`. -/
theorem subFieldT_cast_back_ring (a b : ZMod n) :
    (((subFieldT (tally n, tally a.val, tally b.val)).length : ℕ) : ZMod n) =
      a - b := by
  rw [subFieldT_tally_val_length_lt_ring a b |>.1]
  exact ZMod.natCast_zmod_val _

/-- Cast-back readback: the `mulFieldT` output length casts to `a * b`. -/
theorem mulFieldT_cast_back_ring (a b : ZMod n) :
    (((mulFieldT (tally n, tally a.val, tally b.val)).length : ℕ) : ZMod n) =
      a * b := by
  rw [mulFieldT_tally_val_length_lt_ring a b |>.1]
  exact ZMod.natCast_zmod_val _

/-! ## Sign and indicator gate coefficients from a `Bool` -/

/-- `(1 : ZMod n).val = 1 % n` for arbitrary `NeZero n` (at `n = 1` this
is `0`). -/
theorem one_val_eq_mod_ring : ((1 : ZMod n).val) = 1 % n := by
  apply val_eq_mod_of_cast_eq
  simp

/-- `(-1 : ZMod n).val = (n - 1) % n` for arbitrary `NeZero n`
(at `n = 1` this is `0`). -/
theorem neg_one_val_eq_mod_ring : ((-1 : ZMod n).val) = (n - 1) % n := by
  have hn : 0 < n := NeZero.pos n
  apply val_eq_mod_of_cast_eq
  rw [Nat.cast_sub hn]
  simp

/-- Sign gate coefficient on tallies: `(tally n, b) ↦ tally ((if b then
1 else -1 : ZMod n).val)`.  The `b = true` branch is `1 % n` computed by
`modTally` (so `n = 1` gives `[]`); the `b = false` branch is
`negFieldT (tally n, tally 1)`. -/
def signGateT (q : Tally × Bool) : Tally :=
  bif q.2 then modTally (([()] : Tally), q.1) else negFieldT (q.1, [()])

theorem signGateT_poly : Poly signGateT := by
  unfold signGateT
  exact Poly.choose (by fun_prop) (by fun_prop) (by fun_prop)

/-- Exact sign gate value on `(tally n, b)`, for `[NeZero n]` including
`n = 1`. -/
theorem signGateT_tally (b : Bool) :
    signGateT (tally n, b) =
      tally ((if b then 1 else -1 : ZMod n).val) := by
  have h1 : ([()] : Tally) = tally 1 := rfl
  cases b with
  | false =>
    have e : ((if false then (1 : ZMod n) else -1).val) = (n - 1) % n := by
      rw [if_neg (by simp)]; exact neg_one_val_eq_mod_ring
    simp only [signGateT, Bool.cond_false]
    rw [e, h1, negFieldT_tally]
  | true =>
    show modTally (([()] : Tally), tally n) = tally ((1 : ZMod n).val)
    rw [h1, modTally_tally, one_val_eq_mod_ring]

/-- The sign gate output length is `((if b then 1 else -1 : ZMod n).val)`,
hence `< n`. -/
theorem signGateT_tally_length_lt (b : Bool) :
    (signGateT (tally n, b)).length =
      ((if b then 1 else -1 : ZMod n).val) ∧
      (signGateT (tally n, b)).length < n := by
  rw [signGateT_tally, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- Indicator gate coefficient on tallies: `(tally n, b) ↦ tally
((if b then 1 else 0 : ZMod n).val)`.  The `b = true` branch is `1 % n`
computed by `modTally` (so `n = 1` gives `[]`); the `b = false` branch
is `[] = tally 0`. -/
def indGateT (q : Tally × Bool) : Tally :=
  bif q.2 then modTally (([()] : Tally), q.1) else []

theorem indGateT_poly : Poly indGateT := by
  unfold indGateT
  exact Poly.choose (by fun_prop) (by fun_prop) (by fun_prop)

/-- Exact indicator gate value on `(tally n, b)`, for `[NeZero n]`
including `n = 1`. -/
theorem indGateT_tally (b : Bool) :
    indGateT (tally n, b) =
      tally ((if b then 1 else 0 : ZMod n).val) := by
  have h1 : ([()] : Tally) = tally 1 := rfl
  cases b with
  | false =>
    have e : ((if false then (1 : ZMod n) else 0).val) = 0 := by
      rw [if_neg (by simp)]; simp
    simp only [indGateT, Bool.cond_false]
    rw [e]; rfl
  | true =>
    show modTally (([()] : Tally), tally n) = tally ((1 : ZMod n).val)
    rw [h1, modTally_tally, one_val_eq_mod_ring]

/-- The indicator gate output length is
`((if b then 1 else 0 : ZMod n).val)`, hence `< n`. -/
theorem indGateT_tally_length_lt (b : Bool) :
    (indGateT (tally n, b)).length =
      ((if b then 1 else 0 : ZMod n).val) ∧
      (indGateT (tally n, b)).length < n := by
  rw [indGateT_tally, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

#print axioms addFieldT_tally_val_ring
#print axioms negFieldT_tally_val_ring
#print axioms subFieldT_tally_val_ring
#print axioms mulFieldT_tally_val_ring
#print axioms signGateT_poly
#print axioms indGateT_poly
#print axioms signGateT_tally
#print axioms indGateT_tally
#print axioms signGateT_tally_length_lt
#print axioms indGateT_tally_length_lt

end AdaptiveTape.StrokeMinor.RingFields38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
