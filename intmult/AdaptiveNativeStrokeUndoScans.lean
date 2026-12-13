/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScanRaw
import AdaptiveNativeStrokeRingFields
import AdaptiveNativeStrokeFanWire

/-!
# Negating raw-scan coefficients `= rawScans (Gate.undo g)` (chapters 03–04)

For all parameters `p k f m` (no hardcoded `m`/`p`), with `n = 2^f`
and `[NeZero n]`, this file defines on `(tally n, List ScanRaw.Raw)` a
`Poly` map `undoScans42` that **negates only the coefficient tally**
(the fifth component) of every raw entry, in the **same order** (no
axis reversal), using `RingFields38.negFieldT` (from
`AdaptiveNativeStrokeRingFields`, itself `AdaptiveNativePolyMul` /
`NativePrice` tally leaves).  It proves, for **every** gate `g`,
including `pull j g` and `post j g` whose `Gate.undo` negates the
homomorphism `g`:

`undoScans42 (tally (2^f), ScanRaw.rawScans g) = ScanRaw.rawScans g.undo`

i.e. negating the coefficient of every raw scan of `g` (order
preserved) gives exactly the raw scans of `Gate.undo g`.  No other
gates are treated; sign/across/pair/feed/feedPair are included as
`Gate.undo` cases.  Gate opcodes follow
`StrokeFanWireSlim40.gateCode` only in the documentation of the
imported convention (unused fields `tally 0` stay fixed).

No downstream/WalshVisit imports. Namespace
`AdaptiveTape.StrokeMinor.StrokeUndoScans42` (file-specific suffix
`42`). No `sorry`/`admit`/extra axioms; axioms printed below.
-/

namespace AdaptiveTape.StrokeMinor.StrokeUndoScans42

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint.StrokeMicro
open AdaptiveTape.StrokeMinor.ScanRaw
open AdaptiveTape.StrokeMinor.RingFields38
open AdaptiveTape.StrokeMinor.FieldWire

noncomputable section
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [NeZero (2 ^ f)]

/-- Negate only the coefficient (fifth) tally of one raw scan, at the
modulus tally carried alongside: `(tally n, r) ↦ r with coeff negated
in `ZMod n`` via `RingFields38.negFieldT`. -/
def negRawCoeff (q : Tally × Raw) : Raw :=
  (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, negFieldT (q.1, q.2.2.2.2.2))

/-- **`negRawCoeff` is `Poly`**: projections + `negFieldT_poly`
(`RingFields38`, built on `FieldWire`/`NativePrice` tally leaves). -/
@[fun_prop]
theorem negRawCoeff_poly : Poly negRawCoeff := by
  unfold negRawCoeff
  fun_prop

/-- **`undoScans42`: negate the coefficient of every raw scan, order
preserved** (a `polyPush` map, no reversal, no flattening change). -/
def undoScans42 (q : Tally × List Raw) : List Raw :=
  polyPush negRawCoeff q

/-- **`undoScans42` is `Poly` on `(tally n, List Raw)`**, uniformly in
all parameters: `Poly.push` of `negRawCoeff_poly` (the same priced
gate-control expansion pattern as `BackCode40.backCode_poly`, minus
the list reversal, since a single gate's scans keep their order). -/
theorem undoScans42_poly : Poly undoScans42 :=
  Poly.push default default negRawCoeff_poly

theorem undoScans42_tally (n : ℕ) (rs : List Raw) :
    undoScans42 (tally n, rs) = rs.map (fun r => negRawCoeff (tally n, r)) := rfl

/-! ## Pointwise coefficient negation on actual raw scans -/

theorem negRawCoeff_sign (b : Bool) (a : Axis p k) :
    negRawCoeff (tally (2 ^ f), rawScan (.sign b a : Scan p k f m)) =
      rawScan (.sign b a : Scan p k f m) := by
  have hz : negFieldT (tally (2 ^ f), tally 0) = tally 0 := by
    simpa using negFieldT_tally_val_ring (0 : ZMod (2 ^ f))
  simp [negRawCoeff, rawScan_sign, hz]

theorem negRawCoeff_feed_inl (a b : Axis p k) (c : ZMod (2 ^ f)) :
    negRawCoeff (tally (2 ^ f), rawScan (.feed (.inl a) b c : Scan p k f m)) =
      rawScan (.feed (.inl a) b (-c) : Scan p k f m) := by
  simp [negRawCoeff, rawScan_feed_inl, negFieldT_tally_val_ring]

theorem negRawCoeff_feed_inr (j : Fin m) (b : Axis p k) (c : ZMod (2 ^ f)) :
    negRawCoeff (tally (2 ^ f), rawScan (.feed (.inr j) b c : Scan p k f m)) =
      rawScan (.feed (.inr j) b (-c) : Scan p k f m) := by
  simp [negRawCoeff, rawScan_feed_inr, negFieldT_tally_val_ring]

theorem negRawCoeff_pull (b : Bool) (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    negRawCoeff (tally (2 ^ f), rawScan (.pull b j a c : Scan p k f m)) =
      rawScan (.pull b j a (-c) : Scan p k f m) := by
  simp [negRawCoeff, rawScan_pull, negFieldT_tally_val_ring]

theorem negRawCoeff_post (b : Bool) (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    negRawCoeff (tally (2 ^ f), rawScan (.post b j a c : Scan p k f m)) =
      rawScan (.post b j a (-c) : Scan p k f m) := by
  simp [negRawCoeff, rawScan_post, negFieldT_tally_val_ring]

/-! ## Homomorphism negation at the `spike` values used by pull/post scans -/

theorem neg_hom_pull_fst (g : Reserve p k (2 ^ f) →+ Pair (2 ^ f)) (a : Axis p k) :
    ((-g) (spike a)).1 = -((g (spike a)).1) := rfl

theorem neg_hom_pull_snd (g : Reserve p k (2 ^ f) →+ Pair (2 ^ f)) (a : Axis p k) :
    ((-g) (spike a)).2 = -((g (spike a)).2) := rfl

theorem neg_hom_post_fst (g : Pair (2 ^ f) →+ Reserve p k (2 ^ f)) (a : Axis p k) :
    (-g) (1, 0) a = -(g (1, 0) a) := rfl

theorem neg_hom_post_snd (g : Pair (2 ^ f) →+ Reserve p k (2 ^ f)) (a : Axis p k) :
    (-g) (0, 1) a = -(g (0, 1) a) := rfl

/-! ## Main theorem: for every gate, coefficient negation of its raw scans
(in actual scan order, no reversal) is exactly `rawScans (Gate.undo g)`. -/

theorem undoScans42_rawScans_undo (g : Gate p k (2 ^ f) m) :
    undoScans42 (tally (2 ^ f), rawScans g) = rawScans g.undo := by
  cases g with
  | across a =>
    simp [undoScans42_tally, rawScans_across, Gate.undo]
  | pair j =>
    simp [undoScans42_tally, rawScans_pair, Gate.undo]
  | signL a =>
    have hz : negFieldT (tally (2 ^ f), tally 0) = tally 0 := by
      simpa using negFieldT_tally_val_ring (0 : ZMod (2 ^ f))
    simp [undoScans42_tally, rawScans_signL, Gate.undo, negRawCoeff, hz]
  | signR a =>
    have hz : negFieldT (tally (2 ^ f), tally 0) = tally 0 := by
      simpa using negFieldT_tally_val_ring (0 : ZMod (2 ^ f))
    simp [undoScans42_tally, rawScans_signR, Gate.undo, negRawCoeff, hz]
  | feed a b c =>
    simp [undoScans42_tally, rawScans_feed, Gate.undo, negRawCoeff,
      negFieldT_tally_val_ring]
  | feedPair j b c =>
    simp [undoScans42_tally, rawScans_feedPair, Gate.undo, negRawCoeff,
      negFieldT_tally_val_ring]
  | pull j g =>
    have hmap : (rawScans (.pull j g : Gate p k (2 ^ f) m)).map
        (fun r => negRawCoeff (tally (2 ^ f), r)) =
        rawScans (.pull j (-g) : Gate p k (2 ^ f) m) := by
      simp only [rawScans, scans, List.map_flatMap, List.map_map, Function.comp_def]
      apply List.flatMap_congr
      intro a _
      simp only [pulls, List.map_cons, List.map_nil, negRawCoeff_pull,
        negRawCoeff_pull, neg_hom_pull_fst, neg_hom_pull_snd]
    have hundo : Gate.undo (.pull j g : Gate p k (2 ^ f) m) = .pull j (-g) := rfl
    rw [hundo, undoScans42_tally, hmap]
  | post j g =>
    have hmap : (rawScans (.post j g : Gate p k (2 ^ f) m)).map
        (fun r => negRawCoeff (tally (2 ^ f), r)) =
        rawScans (.post j (-g) : Gate p k (2 ^ f) m) := by
      simp only [rawScans, scans, List.map_flatMap, List.map_map, Function.comp_def]
      apply List.flatMap_congr
      intro a _
      simp only [posts, List.map_cons, List.map_nil, negRawCoeff_post,
        negRawCoeff_post, neg_hom_post_fst, neg_hom_post_snd]
    have hundo : Gate.undo (.post j g : Gate p k (2 ^ f) m) = .post j (-g) := rfl
    rw [hundo, undoScans42_tally, hmap]

/-- List form: `undoScans42` pushed over the raw lists of a gate list is
the list of `rawScans (Gate.undo g)`, in the **actual gate order**
(no reversal of gates or of axes). -/
theorem undoScans42_list (gs : List (Gate p k (2 ^ f) m)) :
    gs.map (fun g => undoScans42 (tally (2 ^ f), rawScans g)) =
      gs.map (fun g => rawScans g.undo) :=
  List.map_congr_left fun g _ => undoScans42_rawScans_undo g

#print axioms negRawCoeff_poly
#print axioms undoScans42_poly
#print axioms negRawCoeff_sign
#print axioms negRawCoeff_feed_inl
#print axioms negRawCoeff_feed_inr
#print axioms negRawCoeff_pull
#print axioms negRawCoeff_post
#print axioms undoScans42_rawScans_undo
#print axioms undoScans42_list

end
end AdaptiveTape.StrokeMinor.StrokeUndoScans42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
