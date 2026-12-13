/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeSiteWord

/-!
# Row word from tally phase coefficients

After the computing phase has produced, for every index, a tally
`tally z` with `z : ℕ` (chapter 03 §3: "reductions mod p after every
scalar operation", so a computed coefficient is the tally of a natural;
chapter 04 §3: the internal field-word width
`Nat.clog 2 p + 1`), this file emits the binary word
`phrase (Nat.clog 2 p + 1) z` as a `Poly` function of the pair of tallies
`(tally p, tally z)`, and links it to `AdaptiveTape.NativeSite.zmodWord`
(from `AdaptiveNativeSiteWord`) when `z < p`.

Construction (all leaves already realized in the imported closure):

* `widthTally (tally p) = tally (Nat.clog 2 p + 1)`: the `Poly` leaf
  `Carry.light` sends a word to `tally (Nat.clog 2 (value ·))`, and
  `value (born n) = n`, so `light (born p) = tally (Nat.clog 2 p)`;
  appending one unit gives the width tally.  Here `born` applied to a
  tally length is `Carry.easy_chart` (`Easy`).
* `rowWord (tally p, tally z) = phrase (Nat.clog 2 p + 1) z`: the pair
  `(widthTally (tally p), born z)` is fed to `Bits.resize`, which pads
  or truncates to exactly the width tally's length, preserving the
  value modulo `2^width`.  Since `z < 2^(Nat.clog 2 p + 1)` whenever
  `z < p` (as `p ≤ 2^(Nat.clog 2 p)`), no truncation loses information:
  `value (rowWord (tally p, tally z)) = z % 2^(Nat.clog 2 p + 1) = z`,
  and a word of that length with that value is necessarily
  `phrase (Nat.clog 2 p + 1) z` (`Bits.word_inject` against
  `Bits.value_phrase`).

No downstream or WalshVisit imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry

variable {p : ℕ} [Fact p.Prime]

/-! ## Width tally: `tally p ↦ tally (Nat.clog 2 p + 1)` -/

/-- Width tally for a modulus tally: one more unit than
`light (born ·)`, i.e. `tally (p.length)` ↦ `tally (Nat.clog 2 p.length + 1)`
because `value (born n) = n` and `light x = tally (Nat.clog 2 (value x))`. -/
def widthTally (t : Tally) : Tally :=
  () :: light (born t.length)

/-- **`widthTally` is `Poly`**: `born` of a tally length is
`Carry.easy_chart` (`Easy`), `light` is `Carry.lightPoly` (`Poly`), and
consing one unit is `Easy`. -/
@[fun_prop]
theorem widthTally_poly : Poly widthTally := by
  have hborn : Easy (fun t : Tally => born t.length) := easy_chart
  have hlight : Poly (fun t : Tally => light (born t.length)) :=
    hborn.poly.compose lightPoly
  have hpair : Poly (fun t : Tally => ((() : Unit), light (born t.length))) :=
    Poly.pair (Easy.const ()).poly hlight
  unfold widthTally
  exact hpair.compose Poly.cons

/-- Exact value: `widthTally (tally p) = tally (Nat.clog 2 p + 1)`. -/
theorem widthTally_tally (p : ℕ) :
    widthTally (tally p) = tally (Nat.clog 2 p + 1) := by
  unfold widthTally
  rw [tally_length, light_v, birthValue]
  rfl

/-! ## Row word: `(tally p, tally z) ↦ phrase (Nat.clog 2 p + 1) z` -/

/-- The row-word emitter: resize the minimal binary spelling of the
second tally's length to the width tally computed from the first. -/
def rowWord (q : Tally × Tally) : Word :=
  resize (widthTally q.1, born q.2.length)

/-- **`rowWord` is `Poly`** on tally pairs: `widthTally` is `Poly`,
`born` of a tally length is `Easy` (`Carry.easy_chart`), and `resize`
is `Easy`. -/
@[fun_prop]
theorem rowWord_poly : Poly rowWord := by
  have hborn : Easy (fun t : Tally => born t.length) := easy_chart
  have hwidth : Poly (fun q : Tally × Tally => widthTally q.1) :=
    (Easy.fst (X := Tally) (Y := Tally)).poly.compose widthTally_poly
  have hborn2 : Poly (fun q : Tally × Tally => born q.2.length) :=
    (Easy.snd (X := Tally) (Y := Tally)).poly.compose hborn.poly
  have hpair : Poly (fun q : Tally × Tally =>
      (widthTally q.1, born q.2.length)) := Poly.pair hwidth hborn2
  have hresize : Poly resize := (easy_resize Easy.identity).poly
  exact hpair.compose hresize

theorem rowWord_eq_sized (p z : ℕ) :
    rowWord (tally p, tally z) = sized (Nat.clog 2 p + 1) (born z) := by
  simp [rowWord, widthTally_tally, sized]

/-- Its length is exactly the width `Nat.clog 2 p + 1`, for every `z`. -/
theorem rowWord_length (p z : ℕ) :
    (rowWord (tally p, tally z)).length = Nat.clog 2 p + 1 := by
  rw [rowWord_eq_sized, sized_length]

/-- Its decoded value is `z` truncated modulo `2^(Nat.clog 2 p + 1)`. -/
theorem rowWord_value (p z : ℕ) :
    value (rowWord (tally p, tally z)) = z % 2 ^ (Nat.clog 2 p + 1) := by
  rw [rowWord_eq_sized, sized_low, birthValue]

/-- **The row word is the canonical phrase**: for `z < p`,
`rowWord (tally p, tally z) = phrase (Nat.clog 2 p + 1) z`.  The bound
`z < 2^(Nat.clog 2 p + 1)` follows from `z < p ≤ 2^(Nat.clog 2 p)`, so
the truncation in `rowWord_value` is vacuous, and two words of the same
length with the same value coincide (`Bits.word_inject`). -/
theorem rowWord_eq_phrase (p z : ℕ) (hz : z < p) :
    rowWord (tally p, tally z) = phrase (Nat.clog 2 p + 1) z := by
  have hlt : z < 2 ^ (Nat.clog 2 p + 1) := by
    have h1 : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide : 1 < 2) p
    have h2 : (2 : ℕ) ^ Nat.clog 2 p ≤ 2 ^ (Nat.clog 2 p + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  apply word_inject
  · rw [rowWord_length, phrase_length]
  · rw [rowWord_value, Nat.mod_eq_of_lt hlt, value_phrase hlt]

/-! ## Link to `NativeSite.zmodWord` -/

/-- **Link to `zmodWord`**: for `z < p` (prime `p`, so `(z : ZMod p).val = z`),
`rowWord (tally p, tally z) = AdaptiveTape.NativeSite.zmodWord (z : ZMod p)`,
since `zmodWord w = phrase (Nat.clog 2 p + 1) w.val`. -/
theorem rowWord_eq_zmodWord (p z : ℕ) [Fact p.Prime] (hz : z < p) :
    rowWord (tally p, tally z) =
      AdaptiveTape.NativeSite.zmodWord (z : ZMod p) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  rw [rowWord_eq_phrase p z hz]
  unfold AdaptiveTape.NativeSite.zmodWord
  rw [ZMod.val_natCast_of_lt hz]

/-- Package: for `z < p`, the emitted row word has length
`Nat.clog 2 p + 1`, value `z`, and equals `zmodWord (z : ZMod p)`
(in particular its `wordValZ` readback is `(z : ZMod p)`). -/
theorem rowWord_spec (p z : ℕ) [Fact p.Prime] (hz : z < p) :
    (rowWord (tally p, tally z)).length = Nat.clog 2 p + 1 ∧
    value (rowWord (tally p, tally z)) = z ∧
    rowWord (tally p, tally z) =
      AdaptiveTape.NativeSite.zmodWord (z : ZMod p) := by
  have hlt : z < 2 ^ (Nat.clog 2 p + 1) := by
    have h1 : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide : 1 < 2) p
    have h2 : (2 : ℕ) ^ Nat.clog 2 p ≤ 2 ^ (Nat.clog 2 p + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  refine ⟨rowWord_length p z, ?_, rowWord_eq_zmodWord p z hz⟩
  rw [rowWord_value, Nat.mod_eq_of_lt hlt]

#print axioms widthTally_poly
#print axioms widthTally_tally
#print axioms rowWord_poly
#print axioms rowWord_eq_sized
#print axioms rowWord_length
#print axioms rowWord_value
#print axioms rowWord_eq_phrase
#print axioms rowWord_eq_zmodWord
#print axioms rowWord_spec

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
