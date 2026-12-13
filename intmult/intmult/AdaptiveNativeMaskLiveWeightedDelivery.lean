/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStarAddress
import OAI.Computability.IntegerMultiplication.Carry.Accum
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# A bounded weighted delivery seam for one star batch

`AdaptiveNativeMaskLiveStarAddress` isolated the *shape* the actual star batch needs of the
destination: a per-row weighted two-term read at the **identical** column address
(`starRowAdds_form`: `N (inl i) j + cornerRatio N i * N (inr ()) j`), and refuted every attempt to
get that weight out of an address move (`star_coefficients_not_catalogShift`).  This module builds
the missing *consumer*: a genuine bounded tape task that materialises the weighted second term from

* the **emitted coefficient words** — the `ChartUnits.chartFractionResidue` of the emitted chart
  cell, i.e. the same `(sign, numerator word, denominator word)` triple the catalog serialises
  (`chartFractionResidue_spec`), and
* the **live rows**: the target row and the *shared* source row of the reached matrix,

read limb-wise at the same column address.

## 1. The weighted limb and why the production packet cannot carry it

`weightedLimb c t s` is the arithmetic operation the star batch needs at the resolution `2 ^ W` at
which the emitted cell encodes its coefficient (`W = c.length`, the chart's read width): `t + c * s`
truncated to `W` bits, computed with a real carry chain (`Bits.add`) and a real multiplier
(`Carry.times0`).  Its exact value is `Bits.value (Bits.short W (value t + value c * value s))`
(`weightedLimb_spec`).

The production destination (`AdaptiveInterchangePivotHeader`: `destChartUndo` then the entrywise
`zeroQueryAdd`) adds the second term bitwise, i.e. with **XOR**, at the packet's one-bit payload
width.  Two exact statements pin down what that means:

* `weightedLimb_one_eq_xor` — at width one, XOR *is* the weighted delivery with weight `1`.  So the
  existing consumer is not wrong; it is exactly the weight-`1` case (which is why it commutes for
  the unit and nothing else).
* `xor_ne_weighted` — from width two on, XOR and `+ mod 2 ^ W` differ: XOR of `[1,1]` and `[1,0]` is
  `2`, while the weighted delivery with weight `2` of the same pair is `1`.  The missing piece is
  therefore *payload width and a carry chain*, not a different schedule: `weightedLimb` supplies
  both, and it is a `Poly`-bounded (`starDelivery_bounded`) function of the residual words.

## 2. Signs, zeroes and the shared read

For an emitted cell `(negative, a, b)` with `value b` odd, the residue `c` satisfies
`value b * value c ≡ ± value a (mod 2 ^ W)` (`chartFractionResidue_spec`).  Multiplying the
delivered limb's value by `value b` — a unit of `ℤ / 2 ^ W` — recovers the *unreduced* Schur row
term, division-free and in both signs (`weightedLimb_pos_modEq`, `weightedLimb_neg_modEq`), with the
zero case as `weightedLimb_zero`.  Both rows read the **same column address** of the source row
(`weightedRow_getElem?`, from `List.getElem?_zipWith`), and the source row is stored once per batch
(`StarDelivery`), not once per target row.

## 3. What this is, and what is still missing

What is proved here: `starDelivery` is a genuine `BoundedTask` (`starDelivery_bounded`) over the
*compact* descriptor `(shared source row, [(emitted weight word, target row)])`, it reduces to the
existing XOR consumer exactly at weight `1` (`weightedLimb_one_eq_xor`), and its arithmetic action
is the emitted coefficient's, in both signs and at the same column address
(`weightedRow_pos_modEq`, `weightedRow_neg_modEq`, `weightedRow_zero`).

What is *not* claimed: that this seam is the production packet.  The production payload is one bit
wide per entry (`ChartRow`/`DestChartFiber` over `Tally`), and `xor_ne_weighted` shows that no
bitwise payload operation can carry a weight `≠ 1` at width `≥ 2` — the packet needs the width and
the carry chain, which is exactly the extra typed block `weightedLimb` provides.  Composing it into
`DestChartSpec.delivery_eq` therefore requires extending the destination record's payload type (one
`Word` per entry at the chart's read width) and reading the per-row weight from the emitted cell;
neither the schedule nor the witness-reachability of any particular batch is asserted here.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveWeightedDelivery

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativeMaskLiveStarAddress

/-! ## 1. The weighted limb -/

/-- The unary width of a word. -/
theorem ruler_eq_tally (c : Word) : Code.ruler c = Code.tally c.length := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [List.length_cons, Code.tally_succ]
    simp only [Code.ruler, List.map_cons] at ih ⊢
    rw [ih]

/-- **The weighted limb.**  Target limb `t` plus the emitted weight word `c` times the source limb
`s` at the *same* column address, truncated to the weight's own width `c.length`. -/
def weightedLimb (c t s : Word) : Word :=
  Bits.resize (Code.ruler c, Bits.add (t, Carry.times0 (c, s)))

theorem weightedLimb_length (c t s : Word) : (weightedLimb c t s).length = c.length := by
  unfold weightedLimb
  rw [ruler_eq_tally]
  show (Bits.sized c.length (Bits.add (t, Carry.times0 (c, s)))).length = c.length
  exact Bits.sized_length _ _

theorem weightedLimb_value (c t s : Word) :
    Bits.value (weightedLimb c t s)
      = (Bits.value t + Bits.value c * Bits.value s) % 2 ^ c.length := by
  unfold weightedLimb
  rw [ruler_eq_tally]
  show Bits.value (Bits.sized c.length (Bits.add (t, Carry.times0 (c, s)))) = _
  rw [Bits.sized_low, Bits.add_val, Carry.tm_value]

/-- The **exact** specification of a delivered limb: the `W`-bit truncation of `t + c * s`. -/
theorem weightedLimb_spec (c t s : Word) :
    Bits.value (weightedLimb c t s)
      = Bits.value (Bits.short c.length (Bits.value t + Bits.value c * Bits.value s)) := by
  rw [weightedLimb_value, Bits.value_short]

/-- **The truncation class.**  The stored limb is congruent to the unreduced two-term form modulo
the emitted modulus. -/
theorem weightedLimb_modEq (c t s : Word) :
    Bits.value (weightedLimb c t s)
      ≡ Bits.value t + Bits.value c * Bits.value s [MOD 2 ^ c.length] := by
  rw [weightedLimb_value]
  exact Nat.mod_modEq _ _

/-- **Zero case.**  A zero emitted coefficient delivers the target limb unchanged (up to the
reading modulus). -/
theorem weightedLimb_zero (c t s : Word) (h : Bits.value c = 0) :
    Bits.value (weightedLimb c t s) = Bits.value t % 2 ^ c.length := by
  rw [weightedLimb_value, h, Nat.zero_mul, Nat.add_zero]

/-- At the emitted cell's width the weight acts at that width only. -/
theorem weightedLimb_one_value (c t s : Word) (hc : c.length = 1) :
    Bits.value (weightedLimb c t s) = (Bits.value t + Bits.value c * Bits.value s) % 2 := by
  rw [weightedLimb_value, hc, pow_one]

/-- **The unit case commutes.**  At width one the weighted delivery with weight `1` *is* the bitwise
XOR the production destination (`zeroQueryAdd`) performs. -/
theorem weightedLimb_one_eq_xor (b s : Bool) :
    Bits.value (weightedLimb [true] [b] [s]) = Bits.value [Bool.xor b s] := by
  rw [weightedLimb_one_value _ _ _ (rfl : ([true] : Word).length = 1)]
  cases b <;> cases s <;> decide

/-- **XOR is not the weighted delivery from width two on.**  The same aligned pair, read with XOR
and read with the arithmetic weight `2`, differ. -/
theorem xor_ne_weighted :
    Bits.value (weightedLimb [false, true] [true, true] [true, false]) = 1 ∧
      Bits.value ([Bool.xor true true, Bool.xor true false] : Word) = 2 := by
  constructor
  · rw [weightedLimb_value]
    decide
  · decide

/-! ## 2. The emitted cell's residue delivers the Schur row term, in both signs -/

/-- **Positive emission.**  Multiplying the delivered limb by the emitted denominator produces the
unreduced Schur row term `b * t + a * s` modulo the chart modulus. -/
theorem weightedLimb_pos_modEq (w : Tally) (a b t s : Word) (odd : Bits.value b % 2 = 1) :
    Bits.value b * Bits.value (weightedLimb (chartFractionResidue (w, false, a, b)) t s)
      ≡ Bits.value b * Bits.value t + Bits.value a * Bits.value s [MOD 2 ^ w.length] := by
  have hlen := (chartFractionResidue_spec w false a b odd).1
  have hspec : Bits.value b * Bits.value (chartFractionResidue (w, false, a, b)) % 2 ^ w.length
      = Bits.value a % 2 ^ w.length := by
    simpa using (chartFractionResidue_spec w false a b odd).2
  have htrunc : Bits.value b
        * Bits.value (weightedLimb (chartFractionResidue (w, false, a, b)) t s)
      ≡ Bits.value b
        * (Bits.value t + Bits.value (chartFractionResidue (w, false, a, b)) * Bits.value s)
        [MOD 2 ^ w.length] := by
    have h := (Nat.mod_modEq (Bits.value t
        + Bits.value (chartFractionResidue (w, false, a, b)) * Bits.value s)
          (2 ^ w.length)).mul_left (Bits.value b)
    rw [weightedLimb_value, hlen]
    exact h
  have hexp : Bits.value b
        * (Bits.value t + Bits.value (chartFractionResidue (w, false, a, b)) * Bits.value s)
      = Bits.value b * Bits.value t
        + (Bits.value b * Bits.value (chartFractionResidue (w, false, a, b))) * Bits.value s := by
    ring
  have h3 : (Bits.value b * Bits.value (chartFractionResidue (w, false, a, b)))
        * Bits.value s
      ≡ Bits.value a * Bits.value s [MOD 2 ^ w.length] := by
    have hm : (Bits.value b * Bits.value (chartFractionResidue (w, false, a, b)))
        ≡ Bits.value a [MOD 2 ^ w.length] := hspec
    exact hm.mul_right (Bits.value s)
  refine htrunc.trans ?_
  rw [hexp]
  exact (Nat.ModEq.refl (Bits.value b * Bits.value t)).add h3

/-- **Negative emission.**  In the negative sign the same statement holds with the second term on
the other side of the congruence, so no subtraction is ever taken. -/
theorem weightedLimb_neg_modEq (w : Tally) (a b t s : Word) (odd : Bits.value b % 2 = 1) :
    Bits.value b * Bits.value (weightedLimb (chartFractionResidue (w, true, a, b)) t s)
        + Bits.value a * Bits.value s
      ≡ Bits.value b * Bits.value t [MOD 2 ^ w.length] := by
  have hlen := (chartFractionResidue_spec w true a b odd).1
  have hspec : (Bits.value b * Bits.value (chartFractionResidue (w, true, a, b)) + Bits.value a)
      % 2 ^ w.length = 0 := by
    simpa using (chartFractionResidue_spec w true a b odd).2
  have htrunc : Bits.value b
        * Bits.value (weightedLimb (chartFractionResidue (w, true, a, b)) t s)
      ≡ Bits.value b
        * (Bits.value t + Bits.value (chartFractionResidue (w, true, a, b)) * Bits.value s)
        [MOD 2 ^ w.length] := by
    have h := (Nat.mod_modEq (Bits.value t
        + Bits.value (chartFractionResidue (w, true, a, b)) * Bits.value s)
          (2 ^ w.length)).mul_left (Bits.value b)
    rw [weightedLimb_value, hlen]
    exact h
  have hexp : Bits.value b
        * (Bits.value t + Bits.value (chartFractionResidue (w, true, a, b)) * Bits.value s)
        + Bits.value a * Bits.value s
      = Bits.value b * Bits.value t
        + ((Bits.value b * Bits.value (chartFractionResidue (w, true, a, b))) * Bits.value s
          + Bits.value a * Bits.value s) := by
    ring
  have h3 : ((Bits.value b * Bits.value (chartFractionResidue (w, true, a, b)))
        * Bits.value s + Bits.value a * Bits.value s)
      ≡ 0 [MOD 2 ^ w.length] := by
    have hm : (Bits.value b * Bits.value (chartFractionResidue (w, true, a, b)) + Bits.value a)
        ≡ 0 [MOD 2 ^ w.length] := hspec
    have h := hm.mul_right (Bits.value s)
    rw [Nat.add_mul, Nat.zero_mul] at h
    exact h
  have h4 := htrunc.add (Nat.ModEq.refl (Bits.value a * Bits.value s))
  rw [hexp] at h4
  refine h4.trans ?_
  simpa using (Nat.ModEq.refl (Bits.value b * Bits.value t)).add h3

/-! ## 3. The same-column read -/

/-- Padding does not affect the aligned prefix of a `zip`. -/
theorem take_zip_pad {X : Type} (A B : List X) : ∀ (t s : List X), t.length ≤ s.length →
    (((t ++ A).zip (s ++ B)).take t.length) = t.zip s
  | [], _, _ => by simp
  | _ :: t, [], h => by simp at h
  | x :: t, y :: s, h => by
    have h' : t.length ≤ s.length := by simpa using h
    simp only [List.cons_append, List.length_cons, List.zip_cons_cons, List.take_succ_cons]
    rw [take_zip_pad A B t s h']

/-- `zipFair` truncates to the first list, so with a long enough second list it is the plain
same-index pairing `List.zip`. -/
theorem zipFair_eq_zip {X : Type} (d : X) {t s : List X} (h : t.length ≤ s.length) :
    zipFair d d (t, s) = t.zip s := by
  have unfold_fair : zipFair d d (t, s)
      = ((t ++ List.replicate s.length d).zip (s ++ List.replicate t.length d)).take t.length := by
    simp [zipFair, zipSafe, cutLists]
  rw [unfold_fair, take_zip_pad _ _ t s h]

/-- The weighted delivery of one row of a star batch: the emitted weight word `c` applied limb-wise
to the target row and the source row, at the same column address. -/
def weightedRow (c : Word) (t s : List Word) : List Word :=
  (zipFair ([] : Word) ([] : Word) (t, s)).map (fun q => weightedLimb c q.1 q.2)

theorem weightedRow_eq {c : Word} {t s : List Word} (h : t.length ≤ s.length) :
    weightedRow c t s = (t.zip s).map (fun q => weightedLimb c q.1 q.2) := by
  unfold weightedRow
  rw [zipFair_eq_zip ([] : Word) h]

/-- **Exact same-column read.**  The `j`-th delivered limb of a row is the weight applied to the
`j`-th target limb and the `j`-th source limb — the address of the two reads is identical, exactly
as `RowAdd` requires. -/
theorem weightedRow_getElem? {c : Word} {t s : List Word} (h : t.length ≤ s.length) (j : ℕ) :
    (weightedRow c t s)[j]?
      = match t[j]?, s[j]? with
        | some x, some y => some (weightedLimb c x y)
        | _, _ => none := by
  rw [weightedRow_eq h, List.getElem?_map, List.zip_eq_zipWith, List.getElem?_zipWith]
  cases t[j]? <;> cases s[j]? <;> rfl

/-- Every delivered limb has the weight's width (the chart's read modulus width). -/
theorem weightedRow_limb_length {c : Word} {t s : List Word} {z : Word}
    (hz : z ∈ weightedRow c t s) : z.length = c.length := by
  unfold weightedRow at hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact weightedLimb_length _ _ _

/-- The delivered length is linear in the row, not in the rows beyond it. -/
theorem weightedRow_length {c : Word} {t s : List Word} (h : t.length ≤ s.length) :
    (weightedRow c t s).length = t.length := by
  rw [weightedRow_eq h, List.length_map, List.length_zip, Nat.min_eq_left h]

/-- **The delivered limb is the Schur row term**, up to the emitted denominator (a unit). -/
theorem weightedRow_getElem?_value {c : Word} {t s : List Word} (h : t.length ≤ s.length)
    (j : ℕ) (x y z : Word) (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow c t s)[j]? = some z) :
    Bits.value z ≡ Bits.value x + Bits.value c * Bits.value y [MOD 2 ^ c.length] := by
  rw [weightedRow_getElem? h, ht, hs] at hz
  simp only [Option.some.injEq] at hz
  subst hz
  exact weightedLimb_modEq _ _ _

/-- **The seam delivers the emitted Schur row term, positive sign.**  With the weight word read
from the emitted chart cell, multiplying the delivered limb by the emitted denominator `b` gives
the unreduced row term `b * t + a * s`, at the same column address `j` on both rows. -/
theorem weightedRow_pos_modEq (w : Tally) (a b : Word) (odd : Bits.value b % 2 = 1)
    {t s : List Word} (hlen : t.length ≤ s.length) (j : ℕ) (x y z : Word)
    (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow (chartFractionResidue (w, false, a, b)) t s)[j]? = some z) :
    Bits.value b * Bits.value z
      ≡ Bits.value b * Bits.value x + Bits.value a * Bits.value y [MOD 2 ^ w.length] := by
  rw [weightedRow_getElem? hlen, ht, hs] at hz
  simp only [Option.some.injEq] at hz
  subst hz
  exact weightedLimb_pos_modEq w a b x y odd

/-- **The seam delivers the emitted Schur row term, negative sign.**  No subtraction is taken: the
second term simply moves to the other side of the congruence. -/
theorem weightedRow_neg_modEq (w : Tally) (a b : Word) (odd : Bits.value b % 2 = 1)
    {t s : List Word} (hlen : t.length ≤ s.length) (j : ℕ) (x y z : Word)
    (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow (chartFractionResidue (w, true, a, b)) t s)[j]? = some z) :
    Bits.value b * Bits.value z + Bits.value a * Bits.value y
      ≡ Bits.value b * Bits.value x [MOD 2 ^ w.length] := by
  rw [weightedRow_getElem? hlen, ht, hs] at hz
  simp only [Option.some.injEq] at hz
  subst hz
  exact weightedLimb_neg_modEq w a b x y odd

/-- **Zero case at the seam.**  A zero weight word (a zero emitted cell) leaves the target limb
untouched. -/
theorem weightedRow_zero (c : Word) (t s : List Word) (h : Bits.value c = 0) (hlen : t.length ≤ s.length)
    (j : ℕ) (x y z : Word) (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow c t s)[j]? = some z) :
    Bits.value z = Bits.value x % 2 ^ c.length := by
  rw [weightedRow_getElem? hlen, ht, hs] at hz
  simp only [Option.some.injEq] at hz
  subst hz
  exact weightedLimb_zero c x y h

/-! ## 4. The batch seam: one shared source row, one weight per target row -/

/-- **One star batch as a delivery bank.**  The source row `p.1` is stored **once** for the whole
batch (it is the common `inr ()` row of `starRowAdds`); `p.2` holds one `(emitted weight word,
target row)` pair per interior row (`inl i`). -/
abbrev StarDelivery := List Word × List (Word × List Word)

/-- **The weighted delivery seam.**  Row `i` of the result is the live target row `p.2[i].2`
updated by the emitted weight `p.2[i].1` applied to the shared source row `p.1`, limb-wise. -/
def starDelivery (p : StarDelivery) : List (List Word) :=
  p.2.map (fun q => weightedRow q.1 q.2 p.1)

theorem starDelivery_getElem? (p : StarDelivery) (i : ℕ) :
    (starDelivery p)[i]? = (p.2[i]?).map (fun q => weightedRow q.1 q.2 p.1) := by
  unfold starDelivery
  rw [List.getElem?_map]

/-- **Sharing is preserved**: every delivered row reads the *same* source row `p.1`, at its own
column address. -/
theorem starDelivery_row (p : StarDelivery) (i : ℕ) (q : Word × List Word)
    (hq : p.2[i]? = some q) :
    (starDelivery p)[i]? = some (weightedRow q.1 q.2 p.1) := by
  rw [starDelivery_getElem?, hq]
  rfl

/-- The delivered row has exactly the target row's length. -/
theorem starDelivery_row_length (p : StarDelivery) (i : ℕ) (q : Word × List Word)
    (hq : p.2[i]? = some q) (hlen : q.2.length ≤ p.1.length) :
    ((starDelivery p)[i]?).map List.length = some q.2.length := by
  rw [starDelivery_row p i q hq]
  simp [weightedRow_length hlen]

/-! ## 5. The seam is a genuine bounded tape task -/

theorem weightedLimb_poly :
    Poly (fun p : Word × (Word × Word) => weightedLimb p.1 p.2.1 p.2.2) := by
  have hruler : Poly (fun c : Word => Code.ruler c) := (Easy.ruler Easy.identity).poly
  have hargs : Poly (fun p : Word × (Word × Word) =>
      (Code.ruler p.1, Bits.add (p.2.1, Carry.times0 (p.1, p.2.2)))) := by
    have h1 : Poly (fun p : Word × (Word × Word) => Code.ruler p.1) :=
      (by fun_prop : Poly (fun p : Word × (Word × Word) => p.1)).compose hruler
    have h2 : Poly (fun p : Word × (Word × Word) =>
        Bits.add (p.2.1, Carry.times0 (p.1, p.2.2))) := by fun_prop
    exact h1.pair h2
  exact hargs.compose (easy_resize (X := Tally × Word) Easy.identity).poly

/-- The per-row delivery is polynomial time in the row (compact setup, linear extent per limb). -/
theorem weightedRow_poly :
    Poly (fun p : Word × (List Word × List Word) => weightedRow p.1 p.2.1 p.2.2) := by
  have hzip : Poly (fun p : Word × (List Word × List Word) =>
      zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)) :=
    (by fun_prop : Poly (fun p : Word × (List Word × List Word) => (p.2.1, p.2.2))).compose
      (easy_zip ([] : Word) ([] : Word)).poly
  have hdata : Poly (fun p : Word × (List Word × List Word) =>
      (p.1, zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2))) :=
    (by fun_prop : Poly (fun p : Word × (List Word × List Word) => p.1)).pair hzip
  exact hdata.compose (Poly.push ([] : Word) (([] : Word), ([] : Word)) weightedLimb_poly)

/-- **The bank seam** is a polynomial-time map of the compact descriptor. -/
theorem starDelivery_poly : Poly starDelivery := by
  have hrow : Poly (fun q : List Word × (Word × List Word) => weightedRow q.2.1 q.2.2 q.1) :=
    (by fun_prop : Poly (fun q : List Word × (Word × List Word) =>
      (q.2.1, (q.2.2, q.1)))).compose weightedRow_poly
  exact Poly.push (A := List Word) (S := Word × List Word)
    (f := fun q : List Word × (Word × List Word) => weightedRow q.2.1 q.2.2 q.1)
    ([] : List Word) (([] : Word), ([] : List Word)) hrow

/-- **A genuine `BoundedTask`**: the weighted delivery seam is one bounded tape task whose budget is
polynomial in the compact descriptor (the source row stored once, the emitted residues, the target
rows). -/
theorem starDelivery_bounded :
    ∃ C e : ℕ,
      let budget (p : StarDelivery) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (starDelivery p)) :=
  poly_bounded (f := starDelivery) starDelivery_poly

#print axioms ruler_eq_tally
#print axioms weightedLimb_value
#print axioms weightedLimb_spec
#print axioms weightedLimb_zero
#print axioms weightedLimb_one_eq_xor
#print axioms xor_ne_weighted
#print axioms weightedLimb_pos_modEq
#print axioms weightedLimb_neg_modEq
#print axioms weightedRow_getElem?
#print axioms weightedRow_getElem?_value
#print axioms weightedRow_pos_modEq
#print axioms weightedRow_neg_modEq
#print axioms weightedRow_zero
#print axioms weightedRow_length
#print axioms take_zip_pad
#print axioms starDelivery_row
#print axioms starDelivery_poly
#print axioms starDelivery_bounded

end InterchangeNativeMaskLiveWeightedDelivery
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
