/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMicro
import AdaptiveNativePolyAt

/-!
# Raw tally code for `StrokeMicro.Scan` (per chapters 03–04)

The raw code of a micro scan `StrokeMicro.Scan p k f m` is the tuple

`(opcode tally, side Bool, source tally, axis tally, coefficient tally)`

with raw opcodes `sign = 0`, `feed = 1` (side = `isPair` of the source
slot), `pull = 2`, `post = 3`; unused fields are `tally 0`.  The axis
tally is `tally (axisIndex p k a).val`, the source tally is the axis
index for a left slot and the pair index for a right slot / `Fin m`
index, and the coefficient tally is `tally c.val`.

For every basic `Gate` constructor this file proves the *exact* raw
list obtained after `StrokeMicro.scans`, and a uniform `Poly` map
`gateRaw` from the gate code
`(opcode tally, first index tally, second index tally, coeff.val tally)`
with gate opcodes `signL = 0`, `signR = 1`, `across = 2`, `pair = 3`,
`feed = 4`, `feedPair = 5` to those lists.  All parameters
`p k f m` vary; nothing is specialised.  Tally primitives are those of
`AdaptiveNativePolyMul` / `AdaptiveNativePolyAt` / `AdaptiveNativePriceStep`
(`tally`, `Code.Poly`, `Codec`), per chapters 03–04.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.ScanRaw

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint.StrokeMicro

noncomputable section

variable {p k f m : ℕ}

/-- The raw code tuple: `(opcode, side, source, axis, coefficient)`. -/
abbrev Raw := Tally × Bool × Tally × Tally × Tally

/-- The gate-code tuple: `(opcode, first index, second index, coeff)`. -/
abbrev GateCode := Tally × Tally × Tally × Tally

/-- Tally of an axis index. -/
def axisT (a : Axis p k) : Tally := tally (axisIndex p k a).val

/-- Source-slot tally: axis index on the left, pair index on the right. -/
def slotT : Slot p k m → Tally
  | .inl a => axisT a
  | .inr j => tally j.val

/-- Whether a source slot is a pair (right) slot. -/
def isPair : Slot p k m → Bool
  | .inl _ => false
  | .inr _ => true

/-- **Raw code of a micro scan**: opcode tally `0/1/2/3` for
`sign`/`feed`/`pull`/`post`, the side bool (for `feed`, `isPair` of the
source), the source tally (unused `tally 0` for `sign`, `Fin m` index
for `pull`/`post`), the axis tally, and the coefficient tally
(unused `tally 0` for `sign`). -/
def rawScan : Scan p k f m → Raw
  | .sign b a => (tally 0, b, tally 0, axisT a, tally 0)
  | .feed src a c => (tally 1, isPair src, slotT src, axisT a, tally c.val)
  | .pull b j a c => (tally 2, b, tally j.val, axisT a, tally c.val)
  | .post b j a c => (tally 3, b, tally j.val, axisT a, tally c.val)

/-- Raw code list after scanning a gate with `StrokeMicro.scans`. -/
def rawScans (g : Gate p k (2 ^ f) m) : List Raw :=
  (scans g).map rawScan

/-! ## Exact raw codes of individual scans -/

theorem rawScan_sign (b : Bool) (a : Axis p k) :
    rawScan (.sign b a : Scan p k f m) = (tally 0, b, tally 0, axisT a, tally 0) :=
  rfl

theorem rawScan_feed_inl (a b : Axis p k) (c : ZMod (2 ^ f)) :
    rawScan (.feed (.inl a) b c : Scan p k f m) =
      (tally 1, false, axisT a, axisT b, tally c.val) :=
  rfl

theorem rawScan_feed_inr (j : Fin m) (b : Axis p k) (c : ZMod (2 ^ f)) :
    rawScan (.feed (.inr j) b c : Scan p k f m) =
      (tally 1, true, tally j.val, axisT b, tally c.val) :=
  rfl

theorem rawScan_pull (b : Bool) (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    rawScan (.pull b j a c : Scan p k f m) =
      (tally 2, b, tally j.val, axisT a, tally c.val) :=
  rfl

theorem rawScan_post (b : Bool) (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    rawScan (.post b j a c : Scan p k f m) =
      (tally 3, b, tally j.val, axisT a, tally c.val) :=
  rfl

/-! ## Exact raw code lists after scans of the basic gates -/

theorem rawScans_signL (a : Axis p k) :
    rawScans (.signL a : Gate p k (2 ^ f) m) =
      [(tally 0, false, tally 0, axisT a, tally 0)] :=
  rfl

theorem rawScans_signR (a : Axis p k) :
    rawScans (.signR a : Gate p k (2 ^ f) m) =
      [(tally 0, true, tally 0, axisT a, tally 0)] :=
  rfl

theorem rawScans_across (a : Axis p k) :
    rawScans (.across a : Gate p k (2 ^ f) m) = [] :=
  rfl

theorem rawScans_pair (j : Fin m) :
    rawScans (.pair j : Gate p k (2 ^ f) m) = [] :=
  rfl

theorem rawScans_feed (a b : Axis p k) (c : ZMod (2 ^ f)) :
    rawScans (.feed a b c : Gate p k (2 ^ f) m) =
      [(tally 1, false, axisT a, axisT b, tally c.val)] :=
  rfl

theorem rawScans_feedPair (j : Fin m) (b : Axis p k) (c : ZMod (2 ^ f)) :
    rawScans (.feedPair j b c : Gate p k (2 ^ f) m) =
      [(tally 1, true, tally j.val, axisT b, tally c.val)] :=
  rfl

/-! ## Uniform `Poly` map from gate code to raw code lists -/

/-- **Uniform gate-code map**: `(opcode, first, second, coeff)` with
`signL = 0`, `signR = 1`, `across = 2`, `pair = 3`, `feed = 4`,
`feedPair = 5`, mapped to the exact raw list after the scan. -/
def gateRaw (q : GateCode) : List Raw :=
  cond (decide (q.1.length = 0)) [(tally 0, false, tally 0, q.2.1, tally 0)]
    (cond (decide (q.1.length = 1)) [(tally 0, true, tally 0, q.2.1, tally 0)]
      (cond (decide (q.1.length = 2)) []
        (cond (decide (q.1.length = 3)) []
          (cond (decide (q.1.length = 4))
            [(tally 1, false, q.2.1, q.2.2.1, q.2.2.2)]
            [(tally 1, true, q.2.1, q.2.2.1, q.2.2.2)]))))

theorem gateRaw_signL (x y z : Tally) :
    gateRaw (tally 0, x, y, z) = [(tally 0, false, tally 0, x, tally 0)] := by
  simp [gateRaw]

theorem gateRaw_signR (x y z : Tally) :
    gateRaw (tally 1, x, y, z) = [(tally 0, true, tally 0, x, tally 0)] := by
  simp [gateRaw]

theorem gateRaw_across (x y z : Tally) :
    gateRaw (tally 2, x, y, z) = [] := by
  simp [gateRaw]

theorem gateRaw_pair (x y z : Tally) :
    gateRaw (tally 3, x, y, z) = [] := by
  simp [gateRaw]

theorem gateRaw_feed (x y z : Tally) :
    gateRaw (tally 4, x, y, z) = [(tally 1, false, x, y, z)] := by
  simp [gateRaw]

theorem gateRaw_feedPair (x y z : Tally) :
    gateRaw (tally 5, x, y, z) = [(tally 1, true, x, y, z)] := by
  simp [gateRaw]

/-- The uniform gate-code map at tally codes of basic gates equals the
raw list after `StrokeMicro.scans`, for each of the six constructors. -/
theorem gateRaw_eq_rawScans_signL (a : Axis p k) :
    gateRaw (tally 0, axisT a, tally 0, tally 0) =
      rawScans (.signL a : Gate p k (2 ^ f) m) := by
  rw [gateRaw_signL, rawScans_signL]

theorem gateRaw_eq_rawScans_signR (a : Axis p k) :
    gateRaw (tally 1, axisT a, tally 0, tally 0) =
      rawScans (.signR a : Gate p k (2 ^ f) m) := by
  rw [gateRaw_signR, rawScans_signR]

theorem gateRaw_eq_rawScans_across (a : Axis p k) :
    gateRaw (tally 2, axisT a, tally 0, tally 0) =
      rawScans (.across a : Gate p k (2 ^ f) m) := by
  rw [gateRaw_across, rawScans_across]

theorem gateRaw_eq_rawScans_pair (j : Fin m) :
    gateRaw (tally 3, tally j.val, tally 0, tally 0) =
      rawScans (.pair j : Gate p k (2 ^ f) m) := by
  rw [gateRaw_pair, rawScans_pair]

theorem gateRaw_eq_rawScans_feed (a b : Axis p k) (c : ZMod (2 ^ f)) :
    gateRaw (tally 4, axisT a, axisT b, tally c.val) =
      rawScans (.feed a b c : Gate p k (2 ^ f) m) := by
  rw [gateRaw_feed, rawScans_feed]

theorem gateRaw_eq_rawScans_feedPair (j : Fin m) (b : Axis p k) (c : ZMod (2 ^ f)) :
    gateRaw (tally 5, tally j.val, axisT b, tally c.val) =
      rawScans (.feedPair j b c : Gate p k (2 ^ f) m) := by
  rw [gateRaw_feedPair, rawScans_feedPair]

/-- Opcode-length test on a gate code is `Poly`, via
`Code.Iter.linked` (length equality of tallies) after pairing with
the constant tally `tally n`. -/
theorem lenEq_poly (n : ℕ) :
    Poly (fun q : GateCode => decide (q.1.length = n)) := by
  have hpair : Easy (fun q : GateCode => (q.1, tally n) : GateCode → Tally × Tally) := by
    fun_prop
  have hlink : Easy (fun p : Tally × Tally => decide (p.1.length = p.2.length)) :=
    OAI.Computability.IntegerMultiplication.Code.Iter.linked
  have hpoly := (hpair.compose hlink).poly
  simpa using hpoly

/-- **`gateRaw` is `Poly`**: a uniform nested `Poly.choose` on the
opcode-length tests, with `Poly` singleton/empty branches, uniformly
in all of the gate-code fields. -/
theorem gateRaw_poly : Poly gateRaw := by
  unfold gateRaw
  refine Poly.choose (lenEq_poly 0) (by fun_prop) ?_
  refine Poly.choose (lenEq_poly 1) (by fun_prop) ?_
  refine Poly.choose (lenEq_poly 2) (by fun_prop) ?_
  refine Poly.choose (lenEq_poly 3) (by fun_prop) ?_
  exact Poly.choose (lenEq_poly 4) (by fun_prop) (by fun_prop)

#print axioms rawScan_sign
#print axioms rawScan_feed_inl
#print axioms rawScan_feed_inr
#print axioms rawScan_pull
#print axioms rawScan_post
#print axioms rawScans_signL
#print axioms rawScans_signR
#print axioms rawScans_across
#print axioms rawScans_pair
#print axioms rawScans_feed
#print axioms rawScans_feedPair
#print axioms gateRaw_signL
#print axioms gateRaw_signR
#print axioms gateRaw_across
#print axioms gateRaw_pair
#print axioms gateRaw_feed
#print axioms gateRaw_feedPair
#print axioms gateRaw_eq_rawScans_feed
#print axioms gateRaw_eq_rawScans_feedPair
#print axioms lenEq_poly
#print axioms gateRaw_poly

end
end AdaptiveTape.StrokeMinor.ScanRaw
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
