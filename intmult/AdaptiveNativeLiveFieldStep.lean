/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartControl
import OAI.Computability.IntegerMultiplication.Carry.Remainder
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.NearSquareRoot.BoundedProgram

set_option autoImplicit false
set_option maxHeartbeats 1600000


namespace AdaptiveTape.NativeLiveFieldStep

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Space

noncomputable section

/-- Runtime modulus premise. The value lemmas need only `0 < value p`;
this stronger odd-prime form is the named target premise. -/
def PrimeModulusHyp (pWord : Word) : Prop :=
  Nat.Prime (value pWord) ∧ value pWord % 2 = 1

/-! ## §1. Verified base representation (verbatim truncated from
`AdaptiveNativeFieldPivotRow`, finish-w6/native-field) -/


/-!## §1. Residue words modulo `value pWord` (bounded, pinned cells) -/

/-- Canonical residue word: remainder of division by `p`. -/
def fpMod (p : Word × Word) : Word :=
  Bits.sized p.1.length (Carry.nat_div (p.2, p.1)).2

theorem fpMod_poly : Poly fpMod := by
  have hrem : Poly (fun p : Word × Word => (Carry.nat_div (p.2, p.1)).2) := by
    have hswap : Poly (fun p : Word × Word => (p.2, p.1)) := by fun_prop
    exact hswap.compose (Carry.polyND.sndCompose)
  have hlen : Poly (fun p : Word × Word => tally p.1.length) := by
    have hr : Poly (fun p : Word × Word => ruler p.1) :=
      (Easy.ruler Easy.fst).poly
    have heq : (fun p : Word × Word => tally p.1.length) = fun p => ruler p.1 := by
      funext ⟨x, _⟩
      simp [ruler, tally, List.map_const]
    rw [heq]; exact hr
  have hpair : Poly (fun p : Word × Word => (tally p.1.length, (Carry.nat_div (p.2, p.1)).2)) :=
    hlen.pair hrem
  have hfin : Poly (fun p : Word × Word => Bits.resize (tally p.1.length, (Carry.nat_div (p.2, p.1)).2)) := by
    have ht : Poly (fun p : Word × Word => tally p.1.length) := hlen
    have hpair2 : Poly (fun p : Word × Word => (tally p.1.length, (Carry.nat_div (p.2, p.1)).2)) :=
      ht.pair hrem
    exact hpair2.compose (easy_resize Easy.identity).poly
  exact hfin

theorem fpMod_length (p a : Word) : (fpMod (p, a)).length = p.length := by
  simp [fpMod, Bits.sized_length]

theorem fpMod_value (p a : Word) (hp : 0 < value p) :
    value (fpMod (p, a)) = value a % value p := by
  have h := (Carry.division_rules a p).2
  have hrem : value (Carry.nat_div (a, p)).2 = value a % value p := h
  have hlt : value (Carry.nat_div (a, p)).2 < 2 ^ p.length := by
    have h1 : value (Carry.nat_div (a, p)).2 < value p := by
      rw [hrem]; exact Nat.mod_lt _ hp
    exact h1.trans (value_lt p)
  show value (Bits.sized p.length (Carry.nat_div (a, p)).2) = _
  rw [Bits.sized_low, Nat.mod_eq_of_lt hlt]
  exact hrem

/-- Field addition of two coordinate words, reduced mod `value p`. -/
def fpAdd (p : Word × Word × Word) : Word :=
  fpMod (p.1, Bits.add (p.2.1, p.2.2))

theorem fpAdd_poly : Poly fpAdd := by
  have h1 : Poly (fun p : Word × Word × Word => (p.1, Bits.add (p.2.1, p.2.2))) := by
    fun_prop
  exact h1.compose fpMod_poly

theorem fpAdd_value (p a b : Word) (hp : 0 < value p) :
    value (fpAdd (p, a, b)) = (value a + value b) % value p := by
  show value (fpMod (p, Bits.add (a, b))) = _
  rw [fpMod_value p (Bits.add (a, b)) hp, Bits.add_val]

/-- Field negation: `p - a` reduced (already `< value p` when `a` is a
residue; `fpMod` applied anyway so arbitrary words work). -/
def fpNeg (p : Word × Word) : Word :=
  fpMod (p.1, sub0 (p.1, fpMod (p.1, p.2)))

theorem fpNeg_poly : Poly fpNeg := by
  have hf : Poly (fun p : Word × Word => p.1) := by fun_prop
  have hpair : Poly (fun p : Word × Word => (p.1, fpMod (p.1, p.2))) :=
    hf.pair fpMod_poly
  have hsub2 : Poly (fun p : Word × Word => sub0 (p.1, fpMod (p.1, p.2))) :=
    hpair.compose sub0_r
  have hsub : Poly (fun p : Word × Word => (p.1, sub0 (p.1, fpMod (p.1, p.2)))) :=
    hf.pair hsub2
  exact hsub.compose fpMod_poly

theorem fpNeg_value (p a : Word) (hp : 0 < value p) :
    value (fpNeg (p, a)) = (value p - value a % value p) % value p := by
  show value (fpMod (p, sub0 (p, fpMod (p, a)))) = _
  rw [fpMod_value p _ hp]
  have hres : value (fpMod (p, a)) = value a % value p := fpMod_value p a hp
  have hle : value (fpMod (p, a)) ≤ value p := by
    rw [hres]; exact (Nat.mod_lt _ hp).le
  have hsub : value (sub0 (p, fpMod (p, a))) = value p - value (fpMod (p, a)) :=
    sub0_v p (fpMod (p, a))
  rw [hsub, hres]

/-- Field multiplication of two coordinate words, reduced. -/
def fpMul (p : Word × Word × Word) : Word :=
  fpMod (p.1, times0 (p.2.1, p.2.2))

theorem fpMul_poly : Poly fpMul := by
  have h1 : Poly (fun p : Word × Word × Word => (p.1, times0 (p.2.1, p.2.2))) := by
    fun_prop
  exact h1.compose fpMod_poly

theorem fpMul_value (p a b : Word) (hp : 0 < value p) :
    value (fpMul (p, a, b)) = (value a * value b) % value p := by
  show value (fpMod (p, times0 (a, b))) = _
  rw [fpMod_value p (times0 (a, b)) hp, tm_value]

/-- Field subtraction. -/
def fpSub (p : Word × Word × Word) : Word :=
  fpAdd (p.1, p.2.1, fpNeg (p.1, p.2.2))

theorem fpSub_poly : Poly fpSub := by
  have hneg : Poly (fun p : Word × Word × Word => fpNeg (p.1, p.2.2)) := by
    have hpair : Poly (fun p : Word × Word × Word => (p.1, p.2.2)) := by fun_prop
    exact hpair.compose fpNeg_poly
  have h : Poly (fun p : Word × Word × Word => (p.1, p.2.1, fpNeg (p.1, p.2.2))) := by
    have hf : Poly (fun p : Word × Word × Word => p.1) := by fun_prop
    have hg : Poly (fun p : Word × Word × Word => p.2.1) := by fun_prop
    exact hf.pair (hg.pair hneg)
  exact h.compose fpAdd_poly

theorem fpSub_value (p a b : Word) (hp : 0 < value p) :
    value (fpSub (p, a, b)) = (value a + (value p - value b % value p)) % value p := by
  show value (fpAdd (p, a, fpNeg (p, b))) = _
  rw [fpAdd_value p a _ hp, fpNeg_value p b hp]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Residue words have value `< value p`, hence length `≤ p.length`
(a word of length `> p.length` with value `< value p` would need a
leading zero run; we do NOT claim length `≤ p.length` in general —
`nat_div` remainder of `a` by `p` has length `≤ a.length`, and the
size bound used for the fold prefix bound is in terms of `size pWord`
plus the input sizes, see §3.  The value bound is the exact fact.) -/
theorem fpAdd_length (p a b : Word) : (fpAdd (p, a, b)).length = p.length := fpMod_length p _
theorem fpMul_length (p a b : Word) : (fpMul (p, a, b)).length = p.length := fpMod_length p _
theorem fpNeg_length (p a : Word) : (fpNeg (p, a)).length = p.length := fpMod_length p _
theorem fpSub_length (p a b : Word) : (fpSub (p, a, b)).length = p.length := by
  show (fpAdd (p, a, fpNeg (p, b))).length = p.length
  exact fpAdd_length p a _

theorem fpMod_value_lt (p a : Word) (hp : 0 < value p) :
    value (fpMod (p, a)) < value p := by
  rw [fpMod_value p a hp]; exact Nat.mod_lt _ hp

/-!## §2. Records: componentwise scalar multiply / add (sequential zip) -/


/-- Scalar-multiple of one coordinate by an `F_p` coefficient. -/
def fpScaleCoord (p : Word × Word × Word) : Word := fpMul p

/-- Componentwise scalar multiply of a record (list of coordinates),
sequential map (no search). -/
def fpScaleRecord (p : Word × Word × List Word) : List Word :=
  p.2.2.map (fun x => fpMul (p.1, p.2.1, x))

theorem fpScaleRecord_poly : Poly fpScaleRecord := by
  have hstep : Poly (fun q : (Word × Word) × Word => fpMul (q.1.1, q.1.2, q.2)) := by
    have h : Poly (fun q : (Word × Word) × Word => (q.1.1, q.1.2, q.2)) := by fun_prop
    exact h.compose fpMul_poly
  have hpush : Poly (polyPush (fun q : (Word × Word) × Word => fpMul (q.1.1, q.1.2, q.2))) :=
    Poly.push (([] : Word), ([] : Word)) ([] : Word) hstep
  have harr : Poly (fun p : Word × Word × List Word => (((p.1, p.2.1)), p.2.2)) := by fun_prop
  have : (fun p : Word × Word × List Word => p.2.2.map (fun x => fpMul (p.1, p.2.1, x)))
      = fun p => polyPush (fun q : (Word × Word) × Word => fpMul (q.1.1, q.1.2, q.2)) ((p.1, p.2.1), p.2.2) := rfl
  show Poly (fun p : Word × Word × List Word => p.2.2.map (fun x => fpMul (p.1, p.2.1, x)))
  rw [this]
  exact harr.compose hpush

theorem fpScaleRecord_value (p c : Word) (x : List Word) (hp : 0 < value p) :
    ∀ i (hi : i < (fpScaleRecord (p, c, x)).length),
      value ((fpScaleRecord (p, c, x))[i]'hi) = (value c * value (x[i]'(by simpa [fpScaleRecord] using hi))) % value p := by
  intro i hi
  simp [fpScaleRecord, fpMul_value p c _ hp]

/-- Componentwise field-add of two records at one ordinal: sequential

lockstep zip (`zipFair`, first length) with zero-coordinate pad. -/
def fpAddRecord (p : Word × List Word × List Word) : List Word :=
  (zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)).map (fun xy => fpAdd (p.1, xy.1, xy.2))

theorem fpAddRecord_poly : Poly fpAddRecord := by
  have hzip : Poly (fun p : Word × List Word × List Word =>
      (p.1, zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2))) := by
    have hf : Poly (fun p : Word × List Word × List Word => p.1) := by fun_prop
    have hz : Poly (fun p : Word × List Word × List Word =>
        zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)) := by
      have hpair : Poly (fun p : Word × List Word × List Word => (p.2.1, p.2.2)) := by fun_prop
      exact hpair.compose (easy_zip ([] : Word) ([] : Word)).poly
    exact hf.pair hz
  have hstep : Poly (fun q : Word × (Word × Word) => fpAdd (q.1, q.2.1, q.2.2)) := by
    have h : Poly (fun q : Word × (Word × Word) => (q.1, q.2.1, q.2.2)) := by fun_prop
    exact h.compose fpAdd_poly
  have hmap : Poly (fun q : Word × List (Word × Word) => q.2.map (fun xy => fpAdd (q.1, xy.1, xy.2))) := by
    have hpush : Poly (polyPush (fun q : Word × (Word × Word) => fpAdd (q.1, q.2.1, q.2.2)) ) :=
      Poly.push ([] : Word) (([] : Word), ([] : Word)) hstep
    have harr : Poly (fun q : Word × List (Word × Word) => (q.1, q.2)) := by fun_prop
    have heq : (fun q : Word × List (Word × Word) => q.2.map (fun xy => fpAdd (q.1, xy.1, xy.2)))
        = fun q => polyPush (fun q : Word × (Word × Word) => fpAdd (q.1, q.2.1, q.2.2)) (q.1, q.2) := rfl
    rw [heq]; exact harr.compose hpush
  have heq : fpAddRecord = fun p : Word × List Word × List Word =>
      (p.1, zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)).2.map
        (fun xy => fpAdd (p.1, xy.1, xy.2)) := by
    funext p; rfl
  rw [heq]
  exact hzip.compose hmap

/-- Rectangle subtraction at one ordinal, componentwise. -/
def fpSubRecord (p : Word × List Word × List Word) : List Word :=
  (zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)).map (fun xy => fpSub (p.1, xy.1, xy.2))

theorem fpSubRecord_poly : Poly fpSubRecord := by
  have hzip : Poly (fun p : Word × List Word × List Word =>
      (p.1, zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2))) := by
    have hf : Poly (fun p : Word × List Word × List Word => p.1) := by fun_prop
    have hz : Poly (fun p : Word × List Word × List Word =>
        zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)) := by
      have hpair : Poly (fun p : Word × List Word × List Word => (p.2.1, p.2.2)) := by fun_prop
      exact hpair.compose (easy_zip ([] : Word) ([] : Word)).poly
    exact hf.pair hz
  have hstep : Poly (fun q : Word × (Word × Word) => fpSub (q.1, q.2.1, q.2.2)) := by
    have h : Poly (fun q : Word × (Word × Word) => (q.1, q.2.1, q.2.2)) := by fun_prop
    exact h.compose fpSub_poly
  have hmap : Poly (fun q : Word × List (Word × Word) => q.2.map (fun xy => fpSub (q.1, xy.1, xy.2))) := by
    have hpush : Poly (polyPush (fun q : Word × (Word × Word) => fpSub (q.1, q.2.1, q.2.2)) ) :=
      Poly.push ([] : Word) (([] : Word), ([] : Word)) hstep
    have harr : Poly (fun q : Word × List (Word × Word) => (q.1, q.2)) := by fun_prop
    have heq : (fun q : Word × List (Word × Word) => q.2.map (fun xy => fpSub (q.1, xy.1, xy.2)))
        = fun q => polyPush (fun q : Word × (Word × Word) => fpSub (q.1, q.2.1, q.2.2)) (q.1, q.2) := rfl
    rw [heq]; exact harr.compose hpush
  have heq : fpSubRecord = fun p : Word × List Word × List Word =>
      (p.1, zipFair ([] : Word) ([] : Word) (p.2.1, p.2.2)).2.map
        (fun xy => fpSub (p.1, xy.1, xy.2)) := by
    funext p; rfl
  rw [heq]
  exact hzip.compose hmap


/-!## §3. The row fold: one sequential pass over coefficient streams -/

private theorem zipFair_length' {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X × List Y) : (zipFair x y l).length = l.1.length := by
  obtain ⟨a, b⟩ := l
  simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take, List.length_zip,
    List.length_append, List.length_replicate]
  omega

private theorem zipFair_get' {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (a : List X) (b : List Y) (i : ℕ) (hi : i < a.length) :
    (zipFair x y (a, b))[i]'(by rw [zipFair_length']; exact hi) = (a[i]'hi, b[i]?.getD y) := by
  by_cases hb : i < b.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi,
      List.getElem_append_right, Nat.le_of_not_gt hb]

theorem fpScaleRecord_length (p c : Word) (r : List Word) :
    (fpScaleRecord (p, c, r)).length = r.length ∧
      ∀ i (hi : i < (fpScaleRecord (p, c, r)).length),
        ((fpScaleRecord (p, c, r))[i]'hi).length = p.length := by
  simp [fpScaleRecord, fpMul_length]

theorem fpAddRecord_length (p : Word) (a b : List Word) :
    (fpAddRecord (p, a, b)).length = a.length ∧
      ∀ i (hi : i < (fpAddRecord (p, a, b)).length),
        ((fpAddRecord (p, a, b))[i]'hi).length = p.length := by
  constructor
  · simp [fpAddRecord, zipFair_length']
  · intro i hi
    have hlen2 : (fpAddRecord (p, a, b)).length = (zipFair ([] : Word) ([] : Word) (a, b)).length := by
      simp [fpAddRecord]
    have hget : (fpAddRecord (p, a, b))[i]'hi
        = fpAdd (p, ((zipFair ([] : Word) ([] : Word) (a, b))[i]'(hlen2 ▸ hi)).1,
            ((zipFair ([] : Word) ([] : Word) (a, b))[i]'(hlen2 ▸ hi)).2) := by
      simp [fpAddRecord]
    rw [hget]
    exact fpAdd_length p _ _


/-!## §3b. Exact readback (value semantics, including padding) -/

/-- Value readback of one record addition, coordinatewise. -/
theorem fpAddRecord_value (p : Word) (a b : List Word) (hp : 0 < value p)
    (i : ℕ) (hi : i < (fpAddRecord (p, a, b)).length) :
    value ((fpAddRecord (p, a, b))[i]'hi)
      = (value (a[i]?.getD []) + value (b[i]?.getD [])) % value p := by
  have hlenfam : (fpAddRecord (p, a, b)).length = a.length := by
    simp [fpAddRecord, zipFair_length']
  have hia : i < a.length := hlenfam ▸ hi
  have hzipi : i < (zipFair ([] : Word) ([] : Word) (a, b)).length := by
    rw [zipFair_length']; exact hia
  have h1 : (fpAddRecord (p, a, b))[i]'hi
      = fpAdd (p, ((zipFair ([] : Word) ([] : Word) (a, b))[i]'hzipi).1,
          ((zipFair ([] : Word) ([] : Word) (a, b))[i]'hzipi).2) := by
    simp [fpAddRecord]
  rw [h1, fpAdd_value p _ _ hp, zipFair_get' ([] : Word) ([] : Word) a b i hia]
  have hgetD : a[i]?.getD [] = a[i]'hia := by
    rw [List.getElem?_eq_getElem]; rfl
  rw [hgetD]


/-- Rectangle subtraction readback at one ordinal/coordinate:
`(x - y) mod p`, componentwise — the two-stream instance of the row
fold, via `fpSubRecord`/`fpSub_value`.  This is field subtraction,
not the final-binary XOR (`zeroQueryAdd`). -/
theorem fpSubRecord_value (p : Word) (a b : List Word) (hp : 0 < value p)
    (i : ℕ) (hi : i < (fpSubRecord (p, a, b)).length) :
    value ((fpSubRecord (p, a, b))[i]'hi)
      = (value (a[i]?.getD []) + (value p - value (b[i]?.getD []) % value p)) % value p := by
  have hlenfam : (fpSubRecord (p, a, b)).length = a.length := by
    simp [fpSubRecord, zipFair_length']
  have hia : i < a.length := hlenfam ▸ hi
  have hzipi : i < (zipFair ([] : Word) ([] : Word) (a, b)).length := by
    rw [zipFair_length']; exact hia
  have h1 : (fpSubRecord (p, a, b))[i]'hi
      = fpSub (p, ((zipFair ([] : Word) ([] : Word) (a, b))[i]'hzipi).1,
          ((zipFair ([] : Word) ([] : Word) (a, b))[i]'hzipi).2) := by
    simp [fpSubRecord]
  rw [h1, fpSub_value p _ _ hp, zipFair_get' ([] : Word) ([] : Word) a b i hia]
  have hgetD : a[i]?.getD [] = a[i]'hia := by
    rw [List.getElem?_eq_getElem]; rfl
  rw [hgetD]

/-!## §4. Poly of the fold and the one-command bounded task -/

/-- `Poly → BoundedTask` bridge (same proof as
`AdaptiveNativeMaskLiveClearStages.poly_bounded`). -/
theorem poly_bounded_local {X Y : Type*} [Codec X] [Codec Y] {f : X → Y} (h : Poly f) :
    ∃ C e : ℕ,
      let budget (x : X) := C * (size x + 1) ^ e
      OAI.Computability.NearSquareRoot.Space.BoundedTask budget (fun x => size x + budget x)
        (fun x => send x) (fun x => send (f x)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := h
  exact ⟨C, e, OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time (task.mono bound)⟩


/-! ## §2. Chapter 02: one serialized record, field operation `acc + a * src` -/

/-- Serialized single-record input for one field step: modulus word `p`,
scalar word `a`, accumulator record `acc`, source record `src`. All
components are `Word`/`List Word`, so this is a concrete serialized
`Codec` input, not merely a typed intermediate. -/
abbrev LiveFieldStepInput := Word × Word × List Word × List Word

/-- **One fixed command**: `acc + a • src` at the agreed (single) ordinal,
componentwise over `F_{value p}`. Output record length is `acc.length`
(zero-padding per missing source coordinate). -/
def liveFieldStep (q : LiveFieldStepInput) : List Word :=
  fpAddRecord (q.1, q.2.2.1, fpScaleRecord (q.1, q.2.1, q.2.2.2))

theorem liveFieldStep_poly : Poly liveFieldStep := by
  have hscale : Poly (fun q : LiveFieldStepInput => fpScaleRecord (q.1, q.2.1, q.2.2.2)) := by
    have harr : Poly (fun q : LiveFieldStepInput => (q.1, q.2.1, q.2.2.2)) := by fun_prop
    exact harr.compose fpScaleRecord_poly
  have harr2 : Poly (fun q : LiveFieldStepInput =>
      (q.1, q.2.2.1, fpScaleRecord (q.1, q.2.1, q.2.2.2))) := by
    have hf1 : Poly (fun q : LiveFieldStepInput => q.1) := by fun_prop
    have hf2 : Poly (fun q : LiveFieldStepInput => q.2.2.1) := by fun_prop
    exact hf1.pair (hf2.pair hscale)
  exact harr2.compose fpAddRecord_poly

theorem liveFieldStep_length (q : LiveFieldStepInput) :
    (liveFieldStep q).length = q.2.2.1.length ∧
      ∀ i (hi : i < (liveFieldStep q).length),
        ((liveFieldStep q)[i]'hi).length = q.1.length := by
  exact fpAddRecord_length q.1 q.2.2.1 _

/-- Exact value proof for actual serialized inputs: at every output
coordinate, `value(out i) = (value(acc i) + (value a * value(src i)) % value p)
% value p`, with zero-padding for missing source coordinates. -/
theorem liveFieldStep_value (q : LiveFieldStepInput) (hp : 0 < value q.1)
    (i : ℕ) (hi : i < (liveFieldStep q).length) :
    value ((liveFieldStep q)[i]'hi)
      = (value (q.2.2.1[i]?.getD [])
          + (value q.2.1 * value (q.2.2.2[i]?.getD [])) % value q.1) % value q.1 := by
  obtain ⟨p, a, acc, src⟩ := q
  have hlen : (liveFieldStep (p, a, acc, src)).length = acc.length :=
    (liveFieldStep_length (p, a, acc, src)).1
  have hiacc : i < acc.length := hlen ▸ hi
  have h1 : (liveFieldStep (p, a, acc, src))[i]'hi
      = (fpAddRecord (p, acc, fpScaleRecord (p, a, src)))[i]'(by
          rw [(fpAddRecord_length p acc _).1]; exact hiacc) := rfl
  rw [h1, fpAddRecord_value p acc _ hp i _]
  by_cases hi2 : i < (fpScaleRecord (p, a, src)).length
  · have hscale := fpScaleRecord_value p a src hp i hi2
    have hgetD : (fpScaleRecord (p, a, src))[i]?.getD []
        = (fpScaleRecord (p, a, src))[i]'hi2 := by
      rw [List.getElem?_eq_getElem]; rfl
    rw [hgetD, hscale]
    have hsrc : src[i]?.getD [] = src[i]'(by simpa [fpScaleRecord] using hi2) := by
      rw [List.getElem?_eq_getElem]; rfl
    rw [hsrc]
  · have hpad : (fpScaleRecord (p, a, src))[i]?.getD [] = [] := by
      have hnone : (fpScaleRecord (p, a, src))[i]? = none :=
        List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi2)
      rw [hnone]; rfl
    have hlenS : (fpScaleRecord (p, a, src)).length = src.length := by simp [fpScaleRecord]
    have hsrcpad : src[i]?.getD [] = [] := by
      have hnone : src[i]? = none :=
        List.getElem?_eq_none_iff.mpr (hlenS ▸ Nat.le_of_not_gt hi2)
      rw [hnone]; rfl
    simp [hpad, hsrcpad]

/-- Rectangle subtraction instance at the agreed ordinal: `acc - a•src`
componentwise, zero-padded (field subtraction, not final-binary XOR). -/
def liveFieldStepSub (q : LiveFieldStepInput) : List Word :=
  fpSubRecord (q.1, q.2.2.1, fpScaleRecord (q.1, q.2.1, q.2.2.2))

theorem liveFieldStepSub_poly : Poly liveFieldStepSub := by
  have hscale : Poly (fun q : LiveFieldStepInput => fpScaleRecord (q.1, q.2.1, q.2.2.2)) := by
    have harr : Poly (fun q : LiveFieldStepInput => (q.1, q.2.1, q.2.2.2)) := by fun_prop
    exact harr.compose fpScaleRecord_poly
  have harr2 : Poly (fun q : LiveFieldStepInput =>
      (q.1, q.2.2.1, fpScaleRecord (q.1, q.2.1, q.2.2.2))) := by
    have hf1 : Poly (fun q : LiveFieldStepInput => q.1) := by fun_prop
    have hf2 : Poly (fun q : LiveFieldStepInput => q.2.2.1) := by fun_prop
    exact hf1.pair (hf2.pair hscale)
  exact harr2.compose fpSubRecord_poly

theorem liveFieldStepSub_value (q : LiveFieldStepInput) (hp : 0 < value q.1)
    (i : ℕ) (hi : i < (liveFieldStepSub q).length) :
    value ((liveFieldStepSub q)[i]'hi)
      = (value (q.2.2.1[i]?.getD [])
          + (value q.1 - value ((fpScaleRecord (q.1, q.2.1, q.2.2.2))[i]?.getD [])
              % value q.1)) % value q.1 := by
  obtain ⟨p, a, acc, src⟩ := q
  have hlen : (liveFieldStepSub (p, a, acc, src)).length = acc.length := by
    show (fpSubRecord (p, acc, fpScaleRecord (p, a, src))).length = acc.length
    simp [fpSubRecord, zipFair_length']
  have hiacc : i < acc.length := hlen ▸ hi
  have h2 : (liveFieldStepSub (p, a, acc, src))[i]'hi
      = (fpSubRecord (p, acc, fpScaleRecord (p, a, src)))[i]'(by
          have hlen2 : (fpSubRecord (p, acc, fpScaleRecord (p, a, src))).length
              = acc.length := by simp [fpSubRecord, zipFair_length']
          rw [hlen2]; exact hiacc) := rfl
  rw [h2]
  exact fpSubRecord_value p acc _ hp i _

/-- The one-command bounded task for actual serialized record inputs
(budgets polynomial in serialized size). -/
theorem liveFieldStep_bounded :
    ∃ C e : ℕ,
      let budget (x : LiveFieldStepInput) := C * (size x + 1) ^ e
      OAI.Computability.NearSquareRoot.Space.BoundedTask budget (fun x => size x + budget x)
        send (fun x => send (liveFieldStep x)) :=
  poly_bounded_local liveFieldStep_poly

/-! ## §3. F₃ concrete regression: nonzero subtraction over odd prime 3 -/

/-- `[true,true]` is little-endian `3`. -/
theorem f3_value : value ([true, true] : Word) = 3 := rfl

theorem f3_primeOdd : PrimeModulusHyp ([true, true] : Word) := by
  refine ⟨?_, rfl⟩
  rw [f3_value]; decide

/-- Nonzero subtraction in `F₃`: `1 - 2 = 2 (mod 3)`. -/
theorem f3_nonzero_subtraction :
    value ((fpSubRecord (([true, true] : Word), ([[true, false]] : List Word),
      ([[false, true]] : List Word)))[0]'(by
        have h : (fpSubRecord (([true, true] : Word), ([[true, false]] : List Word),
          ([[false, true]] : List Word))).length = 1 := by
          simp [fpSubRecord, zipFair_length']
        omega)) = 2 := by
  have hp : 0 < value ([true, true] : Word) := by rw [f3_value]; norm_num
  have h := fpSubRecord_value ([true, true] : Word) ([[true, false]] : List Word)
    ([[false, true]] : List Word) hp 0 (by
      have hle : (fpSubRecord (([true, true] : Word), ([[true, false]] : List Word),
        ([[false, true]] : List Word))).length = 1 := by
        simp [fpSubRecord, zipFair_length']
      omega)
  rw [f3_value] at h
  have hv1 : value ([true, false] : Word) = 1 := rfl
  have hv2 : value ([false, true] : Word) = 2 := rfl
  have hg1 : ([[true, false]] : List Word)[0]?.getD [] = [true, false] := rfl
  have hg2 : ([[false, true]] : List Word)[0]?.getD [] = [false, true] := rfl
  rw [hg1, hg2, hv1, hv2] at h
  exact h

/-- Nonzero field step in `F₃`: `p=3, a=2, acc=[1], src=[2]` gives
value `(1 + 2*2) % 3 = 2` at coordinate `0`. -/
theorem f3_liveFieldStep_value :
    value ((liveFieldStep (([true, true] : Word), ([false, true] : Word),
      ([[true, false]] : List Word), ([[false, true]] : List Word)))[0]'(by
        have hle : (liveFieldStep (([true, true] : Word), ([false, true] : Word),
          ([[true, false]] : List Word), ([[false, true]] : List Word))).length = 1 := by
          have h1 := (liveFieldStep_length (([true, true] : Word), ([false, true] : Word),
            ([[true, false]] : List Word), ([[false, true]] : List Word))).1
          exact h1
        omega)) = 2 := by
  have hp : 0 < value ([true, true] : Word) := by rw [f3_value]; norm_num
  have h := liveFieldStep_value (([true, true] : Word), ([false, true] : Word),
    ([[true, false]] : List Word), ([[false, true]] : List Word)) hp 0 (by
      have hle : (liveFieldStep (([true, true] : Word), ([false, true] : Word),
        ([[true, false]] : List Word), ([[false, true]] : List Word))).length = 1 := by
        have h1 := (liveFieldStep_length (([true, true] : Word), ([false, true] : Word),
          ([[true, false]] : List Word), ([[false, true]] : List Word))).1
        exact h1
      omega)
  rw [f3_value] at h
  have hv1 : value ([true, false] : Word) = 1 := rfl
  have hv2 : value ([false, true] : Word) = 2 := rfl
  have hg1 : ([[true, false]] : List Word)[0]?.getD [] = [true, false] := rfl
  have hg2 : ([[false, true]] : List Word)[0]?.getD [] = [false, true] := rfl
  rw [hg1, hg2, hv1, hv2] at h
  exact h

/-! ## §4. Combined coded command `(p,a,acc,src,rect) ↦ (acc + a•src) - rect`

Exact tree ABI (serialized `Codec` input):
`LiveFieldCombineInput := Word × Word × List Word × List Word × List Word`
`= (p, a, acc, src, rect)`, output a single `List Word` record.
Bound: `liveFieldCombine_poly`/`liveFieldCombine_bounded` give a polynomial
`BoundedTask` budget `C*(size x+1)^e` in serialized `size` of the whole tuple
(`p` template shared once; per-record components priced by serialized size).
This is a polynomial bound, NOT a sharp time claim.
Unmet input for production: alignment of `acc/src/rect` to common ordinals is
the caller's; §5 consumes already-aligned same-ordinal grouped streams in one
zip pass (no per-record rereads). This is not the production gate. -/

abbrev LiveFieldCombineInput := Word × Word × List Word × List Word × List Word

theorem fpSubRecord_length (p : Word) (a b : List Word) :
    (fpSubRecord (p, a, b)).length = a.length ∧
      ∀ i (hi : i < (fpSubRecord (p, a, b)).length),
        ((fpSubRecord (p, a, b))[i]'hi).length = p.length := by
  constructor
  · simp [fpSubRecord, zipFair_length']
  · intro i hi
    have hlen2 : (fpSubRecord (p, a, b)).length = (zipFair ([] : Word) ([] : Word) (a, b)).length := by
      simp [fpSubRecord]
    have hget : (fpSubRecord (p, a, b))[i]'hi
        = fpSub (p, ((zipFair ([] : Word) ([] : Word) (a, b))[i]'(hlen2 ▸ hi)).1,
            ((zipFair ([] : Word) ([] : Word) (a, b))[i]'(hlen2 ▸ hi)).2) := by
      simp [fpSubRecord]
    rw [hget]
    exact fpSub_length p _ _

def liveFieldCombine (q : LiveFieldCombineInput) : List Word :=
  fpSubRecord (q.1, liveFieldStep (q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2)

theorem liveFieldCombine_poly : Poly liveFieldCombine := by
  have harr2 : Poly (fun q : LiveFieldCombineInput =>
      (q.1, liveFieldStep (q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2)) := by
    have hf1 : Poly (fun q : LiveFieldCombineInput => q.1) := by fun_prop
    have hmid : Poly (fun q : LiveFieldCombineInput => liveFieldStep (q.1, q.2.1, q.2.2.1, q.2.2.2.1)) := by
      have harr : Poly (fun q : LiveFieldCombineInput => (q.1, q.2.1, q.2.2.1, q.2.2.2.1)) := by fun_prop
      exact harr.compose liveFieldStep_poly
    have hrect : Poly (fun q : LiveFieldCombineInput => q.2.2.2.2) := by fun_prop
    exact hf1.pair (hmid.pair hrect)
  exact harr2.compose fpSubRecord_poly

theorem liveFieldCombine_length (q : LiveFieldCombineInput) :
    (liveFieldCombine q).length = q.2.2.1.length ∧
      ∀ i (hi : i < (liveFieldCombine q).length),
        ((liveFieldCombine q)[i]'hi).length = q.1.length := by
  obtain ⟨p, a, acc, src, rect⟩ := q
  have h1 := fpSubRecord_length p (liveFieldStep (p, a, acc, src)) rect
  have h2 := (liveFieldStep_length (p, a, acc, src)).1
  constructor
  · show (fpSubRecord (p, liveFieldStep (p, a, acc, src), rect)).length = acc.length
    rw [h1.1, h2]
  · intro i hi
    exact h1.2 i hi

/-- Exact per-coordinate modular result: first `acc + a•src` (as in
`liveFieldStep_value`), then field-subtract `rect`. Zero-padding for missing
`src`/`rect` coordinates. -/
theorem liveFieldCombine_value (q : LiveFieldCombineInput) (hp : 0 < value q.1)
    (i : ℕ) (hi : i < (liveFieldCombine q).length) :
    value ((liveFieldCombine q)[i]'hi)
      = ((value (q.2.2.1[i]?.getD [])
          + (value q.2.1 * value (q.2.2.2.1[i]?.getD [])) % value q.1) % value q.1
          + (value q.1 - value (q.2.2.2.2[i]?.getD []) % value q.1)) % value q.1 := by
  obtain ⟨p, a, acc, src, rect⟩ := q
  have hlenSub : (liveFieldCombine (p, a, acc, src, rect)).length = acc.length :=
    (liveFieldCombine_length (p, a, acc, src, rect)).1
  have hiacc : i < acc.length := hlenSub ▸ hi
  have hmidlen : (liveFieldStep (p, a, acc, src)).length = acc.length :=
    (liveFieldStep_length (p, a, acc, src)).1
  have hsub : (liveFieldCombine (p, a, acc, src, rect))[i]'hi
      = (fpSubRecord (p, liveFieldStep (p, a, acc, src), rect))[i]'(by
          rw [(fpSubRecord_length p _ _).1, hmidlen]; exact hiacc) := rfl
  rw [hsub, fpSubRecord_value p _ _ hp i _]
  have himid : i < (liveFieldStep (p, a, acc, src)).length := by rw [hmidlen]; exact hiacc
  have hmid := liveFieldStep_value (p, a, acc, src) hp i himid
  have hgetD : (liveFieldStep (p, a, acc, src))[i]?.getD []
      = (liveFieldStep (p, a, acc, src))[i]'himid := by
    rw [List.getElem?_eq_getElem]; rfl
  rw [hgetD, hmid]

theorem liveFieldCombine_bounded :
    ∃ C e : ℕ,
      let budget (x : LiveFieldCombineInput) := C * (size x + 1) ^ e
      OAI.Computability.NearSquareRoot.Space.BoundedTask budget (fun x => size x + budget x)
        send (fun x => send (liveFieldCombine x)) :=
  poly_bounded_local liveFieldCombine_poly

/-- F₃ combined regression: nonzero pivot `a=2` and nonzero subtraction
`rect=1`: `(1 + 2*2)%3 - 1 = 2 - 1 = 1 (mod 3)`. -/
theorem f3_pivot_nonzero : value ([false, true] : Word) % 3 ≠ 0 := by decide

theorem f3_rect_nonzero : value ([true, false] : Word) % 3 ≠ 0 := by decide

theorem f3_liveFieldCombine_value :
    value ((liveFieldCombine (([true, true] : Word), ([false, true] : Word),
      ([[true, false]] : List Word), ([[false, true]] : List Word),
      ([[true, false]] : List Word)))[0]'(by
        have hle : (liveFieldCombine (([true, true] : Word), ([false, true] : Word),
          ([[true, false]] : List Word), ([[false, true]] : List Word),
          ([[true, false]] : List Word))).length = 1 := by
          have h1 := (liveFieldCombine_length (([true, true] : Word), ([false, true] : Word),
            ([[true, false]] : List Word), ([[false, true]] : List Word),
            ([[true, false]] : List Word))).1
          exact h1
        omega)) = 1 := by
  have hp : 0 < value ([true, true] : Word) := by rw [f3_value]; norm_num
  have h := liveFieldCombine_value (([true, true] : Word), ([false, true] : Word),
    ([[true, false]] : List Word), ([[false, true]] : List Word),
    ([[true, false]] : List Word)) hp 0 (by
      have hle : (liveFieldCombine (([true, true] : Word), ([false, true] : Word),
        ([[true, false]] : List Word), ([[false, true]] : List Word),
        ([[true, false]] : List Word))).length = 1 := by
        have h1 := (liveFieldCombine_length (([true, true] : Word), ([false, true] : Word),
          ([[true, false]] : List Word), ([[false, true]] : List Word),
          ([[true, false]] : List Word))).1
        exact h1
      omega)
  rw [f3_value] at h
  have hv1 : value ([true, false] : Word) = 1 := rfl
  have hv2 : value ([false, true] : Word) = 2 := rfl
  have hg1 : ([[true, false]] : List Word)[0]?.getD [] = [true, false] := rfl
  have hg2 : ([[false, true]] : List Word)[0]?.getD [] = [false, true] := rfl
  rw [hg1, hg2, hv1, hv2] at h
  exact h


/-! ## §5. Smallest adjacent aligned record-stream lift (zip passes)

Exact tree ABI: `LiveFieldStreamInput := Word × Word × List (List Word) ×
List (List Word) × List (List Word)` `= (p, a, accs, srcs, rects)`, already
in common same-ordinal order. Alignment is the caller's unmet input
(`AlignedStreamsHyp`, explicit in the value theorem). Two sequential
`zipFair` passes pair records at each ordinal (no per-record rereads/search);
`p` appears once in the serialized input, records priced by serialized size
(polynomial `BoundedTask`, not sharp time). Output length `= accs.length`. -/

def AlignedStreamsHyp (_accs _srcs _rects : List (List Word)) : Prop := True

abbrev LiveFieldStreamInput :=
  Word × Word × List (List Word) × List (List Word) × List (List Word)

def liveFieldStream (q : LiveFieldStreamInput) : List (List Word) :=
  (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
    ((zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1)), q.2.2.2.2)).map
    (fun t => liveFieldCombine (q.1, q.2.1, t.1.1, t.1.2, t.2))

theorem liveFieldStream_poly : Poly liveFieldStream := by
  have hstep : Poly (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
      liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2)) := by
    have harr : Poly (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
        (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2)) := by fun_prop
    exact harr.compose liveFieldCombine_poly
  have hpush : Poly (polyPush (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
      liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2))) :=
    Poly.push (([] : Word), ([] : Word))
      ((([] : List Word), ([] : List Word)), ([] : List Word)) hstep
  have hz1 : Poly (fun q : LiveFieldStreamInput =>
      zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1)) := by
    have hpair : Poly (fun q : LiveFieldStreamInput => (q.2.2.1, q.2.2.2.1)) := by fun_prop
    exact hpair.compose (easy_zip ([] : List Word) ([] : List Word)).poly
  have hz : Poly (fun q : LiveFieldStreamInput =>
      ((q.1, q.2.1), zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
        (zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1), q.2.2.2.2))) := by
    have hf : Poly (fun q : LiveFieldStreamInput => (q.1, q.2.1)) := by fun_prop
    have hzouter : Poly (fun q : LiveFieldStreamInput =>
        zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1), q.2.2.2.2)) := by
      have hpair : Poly (fun q : LiveFieldStreamInput =>
          (zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1), q.2.2.2.2)) :=
        hz1.pair (by fun_prop : Poly (fun q : LiveFieldStreamInput => q.2.2.2.2))
      exact hpair.compose
        (easy_zip ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)).poly
    exact hf.pair hzouter
  have heq : liveFieldStream = fun q : LiveFieldStreamInput =>
      polyPush (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
        liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2))
        (((q.1, q.2.1), zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1), q.2.2.2.2))) := rfl
  rw [heq]
  exact hz.compose hpush

theorem liveFieldStream_length (q : LiveFieldStreamInput) :
    (liveFieldStream q).length = q.2.2.1.length := by
  show ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
      ((zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1)), q.2.2.2.2)).map
    (fun t => liveFieldCombine (q.1, q.2.1, t.1.1, t.1.2, t.2))).length = q.2.2.1.length
  simp only [List.length_map, zipFair_length']

theorem liveFieldStream_value (q : LiveFieldStreamInput) (hp : 0 < value q.1)
    (_halign : AlignedStreamsHyp q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (z : ℕ) (hz : z < (liveFieldStream q).length)
    (i : ℕ) (hi : i < ((liveFieldStream q)[z]'hz).length) :
    value (((liveFieldStream q)[z]'hz)[i]'hi)
      = ((value ((q.2.2.1[z]?.getD [])[i]?.getD [])
          + (value q.2.1 * value ((q.2.2.2.1[z]?.getD [])[i]?.getD [])) % value q.1)
          % value q.1
          + (value q.1 - value ((q.2.2.2.2[z]?.getD [])[i]?.getD []) % value q.1))
          % value q.1 := by
  obtain ⟨p, a, accs, srcs, rects⟩ := q
  have hzacc : z < accs.length := by
    have h1 : (liveFieldStream (p, a, accs, srcs, rects)).length = accs.length :=
      liveFieldStream_length _
    exact h1 ▸ hz
  have hlenI : (zipFair ([] : List Word) ([] : List Word) (accs, srcs)).length = accs.length :=
    zipFair_length' _ _ _
  have hzI : z < (zipFair ([] : List Word) ([] : List Word) (accs, srcs)).length := by
    rw [hlenI]; exact hzacc
  have hlen2 : (liveFieldStream (p, a, accs, srcs, rects)).length
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (accs, srcs), rects)).length := by
    simp [liveFieldStream]
  have hget : (liveFieldStream (p, a, accs, srcs, rects))[z]'hz
      = liveFieldCombine (p, a, accs[z]'hzacc, srcs[z]?.getD [], rects[z]?.getD []) := by
    have h1 : (liveFieldStream (p, a, accs, srcs, rects))[z]'hz
        = (fun t => liveFieldCombine (p, a, t.1.1, t.1.2, t.2))
            ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
              (zipFair ([] : List Word) ([] : List Word) (accs, srcs), rects))[z]'(hlen2 ▸ hz)) := by
      simp [liveFieldStream]
    rw [h1, zipFair_get' ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word) _ rects z hzI,
      zipFair_get' ([] : List Word) ([] : List Word) accs srcs z hzacc]
  have hlen3 : ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length
      = (liveFieldCombine (p, a, accs[z]'hzacc, srcs[z]?.getD [], rects[z]?.getD [])).length := by
    rw [hget]
  have hi' : i < (liveFieldCombine (p, a, accs[z]'hzacc, srcs[z]?.getD [],
      rects[z]?.getD [])).length := hlen3 ▸ hi
  have hword : ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz)[i]'hi
      = (liveFieldCombine (p, a, accs[z]'hzacc, srcs[z]?.getD [],
          rects[z]?.getD []))[i]'hi' := by
    simp only [hget]
  rw [hword, liveFieldCombine_value (p, a, accs[z]'hzacc, srcs[z]?.getD [],
    rects[z]?.getD []) hp i hi']
  have hg1 : (accs[z]'hzacc)[i]?.getD [] = (accs[z]?.getD [])[i]?.getD [] := by
    congr 2
    rw [List.getElem?_eq_getElem]; rfl
  rw [hg1]

theorem liveFieldStream_bounded :
    ∃ C e : ℕ,
      let budget (x : LiveFieldStreamInput) := C * (size x + 1) ^ e
      OAI.Computability.NearSquareRoot.Space.BoundedTask budget (fun x => size x + budget x)
        send (fun x => send (liveFieldStream x)) :=
  poly_bounded_local liveFieldStream_poly

#print axioms liveFieldCombine_bounded

end
end AdaptiveTape.NativeLiveFieldStep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
