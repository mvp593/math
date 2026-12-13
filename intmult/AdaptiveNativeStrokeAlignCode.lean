/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEmit
import AdaptiveNativeStrokeMicro
import AdaptiveNativeStrokeAnchor

/-! # Exact basic-gate expansion of compiled `align` / `unalign`

For every varying `p k m f`, prime `p > 2`, slot `j` and endpoint `e`:

* `(StrokeScript.compile hp f (.align j e)).code` is exactly the two
  shear gates `[.post j postHom, .pull j pullHom]` at the relative equiv
  of the *selected pinned point*: the reference point is the `ref` field
  of the deterministic `StrokeAnchor.pick` pin at the endpoint's key, and
  the moved point is the actual `point e`, whose public fields are
  `side = b` and `lab = e.1` for `e : Endpt k _ b`.  No `Pin` internals
  (mask/project/read) occur below: only `ref.side`, `ref.lab`,
  `(point e).side`, `(point e).lab`, `weight`, `mark`, and `spike`.
* `.unalign` is exactly their backed undo
  `[.pull j (-pullHom), .post j (-postHom)]`.
* Applying `StrokeMicro.scans` to those two gates gives exact scan lists
  (only `.post false/true` and `.pull false/true`, in `StrokeScript.axes`
  resp. `axesRank` order, with the closed-form coefficients below);
  no `.feed`, `.feedPair`, `.signL/R`, `.across` or `.pair` gate occurs.
  `StrokeMicro.forward`/`backward` on each gate compose to the exact
  run / backward-run equalities against `Pin.route`.

Closed coefficients (writing `i = point e`, `r = selected ref`,
`c = (p : ZMod (2^f))⁻¹`, `tsgn b = if b then 1 else -1`):

* post, axis `a`, reading `(1,0)`: `-tsgn i.side * hit i.lab a
  - (-tsgn r.side) * hit r.lab a`, where `hit v a = if a.2 = v a.1 then 1
  else 0`; reading `(0,1)` negates each `tsgn`.
* pull, axis `a`: `(tsgn i.side * d, -tsgn i.side * d)` with
  `d = c * (weight r.lab (spike a) - weight i.lab (spike a))`.

All parameters vary; nothing is specialised.  Chapters 03/04 are the
native predictor / frame-rate setting for these routes. -/
namespace AdaptiveTape.StrokeMinor.Align36
open AdaptiveTape.AstraPivot AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokeMicro
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k m f : ℕ} [Fact p.Prime]

/-- The scalar `c` of the pinned diagram at modulus `2^f`. -/
def cval : ZMod (2 ^ f) := (p : ZMod (2 ^ f))⁻¹

/-- The deterministic selected pin at the endpoint's key. -/
def selPin {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) : Pin e.2.1 :=
  (StrokeAnchor.pick e.2.1).get
    (Option.isSome_iff_exists.mpr
      ((StrokeAnchor.pick_some_iff e.2.1).mpr ⟨point e⟩))

/-- The selected reference point: public `side`/`lab` fields only. -/
def selRef {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) : Pt e.2.1 :=
  (selPin e).ref

/-- The relative chart equiv at the selected point. -/
def relOf {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) :
    (Reserve p k (2 ^ f) × Pair (2 ^ f)) ≃+ (Reserve p k (2 ^ f) × Pair (2 ^ f)) :=
  Pt.relative (cval (p := p) (f := f)) (selRef e) (point e)

/-- `StrokeShear.relAt` is exactly the relative chart at the selected ref. -/
theorem relAt_eq (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    StrokeShear.relAt (f := f) hp e = relOf e := by
  have hne : Nonempty (Pt e.2.1) := ⟨point e⟩
  unfold StrokeShear.relAt Pin.diagram relOf selRef selPin
  rw [dif_pos hne]
  rfl

/-- Turn sign: `turn b (1,0)` has difference `tsgn b`, `turn b (0,1)` `-tsgn b`. -/
def tsgn (b : Bool) : ZMod (2 ^ f) := if b then 1 else -1

/-- Label-hit indicator at an axis. -/
def hit (v : Lbl p k) (a : Axis p k) : ZMod (2 ^ f) :=
  if a.2 = v a.1 then 1 else 0

/-- Post coefficient reading the pair's first coordinate. -/
def postL {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    ZMod (2 ^ f) :=
  (-tsgn (point e).side) * hit (point e).lab a
    - (-tsgn (selRef e).side) * hit (selRef e).lab a

/-- Post coefficient reading the pair's second coordinate. -/
def postR {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    ZMod (2 ^ f) :=
  tsgn (point e).side * hit (point e).lab a
    - tsgn (selRef e).side * hit (selRef e).lab a

/-- Pull weight difference at one axis spike. -/
def dval {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    ZMod (2 ^ f) :=
  (cval (p := p) (f := f)) * (weight (selRef e).lab (spike a) - weight (point e).lab (spike a))

/-- Pull coefficient on the pair's first coordinate. -/
def pullL {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    ZMod (2 ^ f) :=
  tsgn (point e).side * dval e a

/-- Pull coefficient on the pair's second coordinate. -/
def pullR {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    ZMod (2 ^ f) :=
  -pullL (f := f) e a

theorem inject_apply (v : Lbl p k) (u : Pair (2 ^ f)) (a : Axis p k) :
    inject v u a = (u.1 - u.2) * hit v a := by
  by_cases h : a.2 = v a.1 <;> simp [inject, AstraPivot.mark, hit, smul_eq_mul, h]

theorem postHom_L (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    StrokeShear.postHom (relOf (f := f) e) (1, 0) a = postL (f := f) e a := by
  have hc : (cval (p := p) (f := f)) * (p : ZMod (2 ^ f)) = 1 := prime_unit hp f
  have h := Pt.pair_fst (R := ZMod (2 ^ f)) (cval (p := p) (f := f)) hc (selRef e) (point e) (1, 0)
  change (StrokeShear.postHom (relOf (f := f) e) (1, 0)) a = _
  show (relOf (f := f) e (0, (1, 0))).1 a = _
  show ((Pt.relative (cval (p := p) (f := f)) (selRef e) (point e)) (0, (1, 0))).1 a = _
  rw [h]
  cases hi : (point e).side <;> cases hr : (selRef e).side <;>
    simp [Pi.sub_apply, inject_apply, turn, tsgn, postL, hit, hi, hr] <;> ring

theorem postHom_R (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    StrokeShear.postHom (relOf (f := f) e) (0, 1) a = postR (f := f) e a := by
  have hc : (cval (p := p) (f := f)) * (p : ZMod (2 ^ f)) = 1 := prime_unit hp f
  have h := Pt.pair_fst (R := ZMod (2 ^ f)) (cval (p := p) (f := f)) hc (selRef e) (point e) (0, 1)
  change (StrokeShear.postHom (relOf (f := f) e) (0, 1)) a = _
  show (relOf (f := f) e (0, (0, 1))).1 a = _
  show ((Pt.relative (cval (p := p) (f := f)) (selRef e) (point e)) (0, (0, 1))).1 a = _
  rw [h]
  cases hi : (point e).side <;> cases hr : (selRef e).side <;>
    simp [Pi.sub_apply, inject_apply, turn, tsgn, postR, hit, hi, hr] <;> ring

theorem pullHom_spike (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    StrokeShear.pullHom (relOf (f := f) e) (spike a) = (pullL (f := f) e a, pullR (f := f) e a) := by
  set i := point e with hi
  set r := selRef e with hr
  have hsymm : (relOf (f := f) e).symm (spike a, 0) =
      (chart (hp := (Fact.out : p.Prime).pos) (cval (p := p) (f := f)) i.side i.lab).symm
        (chart (hp := (Fact.out : p.Prime).pos) (cval (p := p) (f := f)) r.side r.lab (spike a, 0)) := rfl
  change -((relOf (f := f) e).symm (spike a, 0)).2 = _
  rw [hsymm]
  -- chart at r on (spike,0), then out of chart i
  have hA : chart (hp := (Fact.out : p.Prime).pos) (cval (p := p) (f := f)) r.side r.lab (spike a, 0) =
      (spike a, readOut (cval (p := p) (f := f)) r.lab (spike a)) := by
    simp [chart, into, turn]
  rw [hA]
  have hm : (readOut (cval (p := p) (f := f)) r.lab (spike a) : Pair (2 ^ f)) -
        readOut (cval (p := p) (f := f)) i.lab (spike a) = (dval e a, -dval e a) := by
    simp [readOut, dval, hi, hr, sub_eq_add_neg]
    constructor <;> ring
  show -((chart (hp := (Fact.out : p.Prime).pos) (cval (p := p) (f := f)) i.side i.lab).symm
      (spike a, readOut (cval (p := p) (f := f)) r.lab (spike a))).2 = _
  change -(turn i.side (readOut (cval (p := p) (f := f)) r.lab (spike a) -
      readOut (cval (p := p) (f := f)) i.lab (spike a))) = _
  rw [hm]
  cases his : i.side <;> cases hrs : r.side <;>
    simp only [turn, tsgn, Prod.fst, Prod.snd, ← hi, pullL, pullR, his, hrs] <;>
    simp [Prod.ext_iff, ← hi, his, hrs, tsgn, pullL, pullR]

/-- The two shear gates of `align`, at the selected relative equiv. -/
def alignPostGate (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) : Gate p k (2 ^ f) m :=
  .post j (StrokeShear.postHom (relOf (f := f) e))

def alignPullGate (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) : Gate p k (2 ^ f) m :=
  .pull j (StrokeShear.pullHom (relOf (f := f) e))

/-- **Compiled align code, exactly.** -/
theorem align_code (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    (StrokeScript.compile hp f (.align j e)).code =
      [alignPostGate j e, alignPullGate j e] := by
  have h0 : (StrokeScript.compile hp f (.align j e)).code =
      [Gate.post j (StrokeShear.postHom (StrokeShear.relAt (f := f) hp e)),
       Gate.pull j (StrokeShear.pullHom (StrokeShear.relAt (f := f) hp e))] := rfl
  rw [h0, relAt_eq hp e]
  rfl

/-- **Compiled unalign code, exactly** (backed undo, pull first). -/
theorem unalign_code (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    (StrokeScript.compile hp f (.unalign j e)).code =
      [Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e)),
       Gate.post j (-StrokeShear.postHom (relOf (f := f) e))] := by
  have h0 : (StrokeScript.compile hp f (.unalign j e)).code =
      [Gate.pull j (-StrokeShear.pullHom (StrokeShear.relAt (f := f) hp e)),
       Gate.post j (-StrokeShear.postHom (StrokeShear.relAt (f := f) hp e))] := rfl
  rw [h0, relAt_eq hp e]

/-- Exact scan list for the post gate, with closed coefficients. -/
def postScans (j : Fin m) {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) :
    List (StrokeMicro.Scan p k f m) :=
  (StrokeScript.axes p k).flatMap fun a =>
    [.post false j a (postL (f := f) e a), .post true j a (postR (f := f) e a)]

/-- Exact scan list for the pull gate, with closed coefficients. -/
def pullScans (j : Fin m) {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) :
    List (StrokeMicro.Scan p k f m) :=
  (StrokeGatherFold.axesRank p k).flatMap fun a =>
    [.pull false j a (pullL (f := f) e a), .pull true j a (pullR (f := f) e a)]

theorem postScans_eq (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    postScans (f := f) j e = StrokeMicro.scans (alignPostGate (f := f) j e) := by
  simp only [postScans, alignPostGate, StrokeMicro.scans, StrokeMicro.posts]
  apply List.flatMap_congr
  intro a _
  simp only [StrokeMicro.posts]
  rw [postHom_L hp e a, postHom_R hp e a]

theorem pullScans_eq (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    pullScans (f := f) j e = StrokeMicro.scans (alignPullGate (f := f) j e) := by
  simp only [pullScans, alignPullGate, StrokeMicro.scans, StrokeMicro.pulls]
  apply List.flatMap_congr
  intro a _
  simp only [StrokeMicro.pulls]
  rw [pullHom_spike hp e a]

/-- **Align scans: exact flattened basic scan list** (post block, then pull). -/
def alignScans (j : Fin m) {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) :
    List (StrokeMicro.Scan p k f m) :=
  postScans j e ++ pullScans j e

/-- **Unalign scans: exact flattened basic scan list** (negated pull, then post). -/
def unalignScans (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    List (StrokeMicro.Scan p k f m) :=
  StrokeMicro.scans (Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e))) ++
    StrokeMicro.scans (Gate.post j (-StrokeShear.postHom (relOf (f := f) e)))

theorem alignScans_eq_scans (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    alignScans (f := f) j e =
      StrokeMicro.scans (alignPostGate (f := f) j e) ++ StrokeMicro.scans (alignPullGate (f := f) j e) := by
  rw [alignScans, postScans_eq hp j e, pullScans_eq hp j e]

theorem unalignScans_eq (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    unalignScans (f := f) j e =
      ((StrokeGatherFold.axesRank p k).flatMap (fun a =>
        [.pull false j a (-pullL (f := f) e a), .pull true j a (-pullR (f := f) e a)]) ++
      (StrokeScript.axes p k).flatMap (fun a =>
        [.post false j a (-postL (f := f) e a), .post true j a (-postR (f := f) e a)])) := by
  simp only [unalignScans, StrokeMicro.scans, StrokeMicro.pulls, StrokeMicro.posts]
  congr 1
  · apply List.flatMap_congr
    intro a _
    show [StrokeMicro.Scan.pull false j a (-(StrokeShear.pullHom (relOf (f := f) e) (spike a)).1), StrokeMicro.Scan.pull true j a (-(StrokeShear.pullHom (relOf (f := f) e) (spike a)).2)] = _
    rw [pullHom_spike hp e a]
  · apply List.flatMap_congr
    intro a _
    show [StrokeMicro.Scan.post false j a (-(StrokeShear.postHom (relOf (f := f) e) (1, 0) a)), StrokeMicro.Scan.post true j a (-(StrokeShear.postHom (relOf (f := f) e) (0, 1) a))] = _
    rw [postHom_L hp e a, postHom_R hp e a]

theorem postGate_free (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    ((alignPostGate (f := f) j e).calls) = [] := rfl

theorem pullGate_free (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    ((alignPullGate (f := f) j e).calls) = [] := rfl

/-- Run of the align scan atoms is exactly the compiled align route. -/
theorem align_atoms_run (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    Gate.run (((alignScans (f := f) j e).map (StrokeMicro.atom (f := f)))) =
      ⇑(Pin.route hp k m f (.align j e)) := by
  funext x
  rw [alignScans_eq_scans hp j e, List.map_append, Gate.run_append]
  have hpost : Gate.run ((StrokeMicro.scans (alignPostGate (f := f) j e)).map (StrokeMicro.atom (f := f))) =
      (alignPostGate (f := f) j e).step :=
    StrokeMicro.forward _ (postGate_free (f := f) j e)
  have hpull : Gate.run ((StrokeMicro.scans (alignPullGate (f := f) j e)).map (StrokeMicro.atom (f := f))) =
      (alignPullGate (f := f) j e).step :=
    StrokeMicro.forward _ (pullGate_free (f := f) j e)
  rw [congrFun hpost x, congrFun hpull ((alignPostGate (f := f) j e).step x)]
  have h := StrokeShear.alignGates_run_fun (f := f) hp j e
  simp only [StrokeShear.alignGates, relAt_eq hp e] at h
  have := congrFun h x
  simpa [StrokeShear.shearGates, alignPostGate, alignPullGate, Gate.run] using this

/-- Run of the unalign scan atoms is exactly the compiled unalign route. -/
theorem unalign_atoms_run (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    Gate.run (((unalignScans (f := f) j e).map (StrokeMicro.atom (f := f)))) =
      ⇑(Pin.route hp k m f (.unalign j e)) := by
  funext x
  rw [unalignScans, List.map_append, Gate.run_append]
  have h1 : Gate.run ((StrokeMicro.scans
        (Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e)))).map (StrokeMicro.atom (f := f))) =
      (Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e))).step :=
    StrokeMicro.forward _ rfl
  have h2 : Gate.run ((StrokeMicro.scans
        (Gate.post j (-StrokeShear.postHom (relOf (f := f) e)))).map (StrokeMicro.atom (f := f))) =
      (Gate.post j (-StrokeShear.postHom (relOf (f := f) e))).step :=
    StrokeMicro.forward _ rfl
  rw [congrFun h1 x, congrFun h2 ((Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e))).step x)]
  have h := StrokeShear.unalignGates_run_fun (f := f) hp j e
  simp only [StrokeShear.unalignGates, relAt_eq hp e] at h
  have := congrFun h x
  simpa [Gate.back, Gate.run, Gate.undo, StrokeShear.shearGates] using this

theorem backward_of_run {s : List (Gate p k (2 ^ f) m)}
    {e : Equiv.Perm (Addr p k (2 ^ f) m)} (h : Gate.run s = ⇑e)
    (y : Addr p k (2 ^ f) m) :
    Gate.run (Gate.back s) y = e.symm y := by
  have hb := Gate.run_back s (e.symm y)
  rw [h] at hb
  simpa using hb

/-- Backward run of align atoms is the route inverse (exact, via `back`). -/
theorem align_atoms_back_run (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false)
    (y : Addr p k (2 ^ f) m) :
    Gate.run (Gate.back (((alignScans (f := f) j e).map (StrokeMicro.atom (f := f))))) y =
      (Pin.route hp k m f (.align j e)).symm y :=
  backward_of_run (align_atoms_run hp j e) y

theorem unalign_atoms_back_run (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true)
    (y : Addr p k (2 ^ f) m) :
    Gate.run (Gate.back (((unalignScans (f := f) j e).map (StrokeMicro.atom (f := f))))) y =
      (Pin.route hp k m f (.unalign j e)).symm y :=
  backward_of_run (unalign_atoms_run hp j e) y

/-- Every align basic atom is uncharged. -/
theorem align_atoms_trace (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    Gate.trace (((alignScans (f := f) j e).map (StrokeMicro.atom (f := f)))) = [] := by
  have hfree : ∀ u : StrokeMicro.Scan p k f m, (StrokeMicro.atom u).calls = [] :=
    StrokeMicro.free
  simp [Gate.trace, hfree]

theorem unalign_atoms_trace (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    Gate.trace (((unalignScans (f := f) j e).map (StrokeMicro.atom (f := f)))) = [] := by
  have hfree : ∀ u : StrokeMicro.Scan p k f m, (StrokeMicro.atom u).calls = [] :=
    StrokeMicro.free
  simp [Gate.trace, unalignScans, hfree]

/-- Scan-count bound for align, from `StrokeMicro.length` on both gates. -/
theorem alignScans_length_le (hp : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    ((alignScans (f := f) j e).length) ≤ 4 * StrokeScript.width p k + 2 := by
  rw [alignScans_eq_scans hp j e, List.length_append]
  have h1 := StrokeMicro.length (p := p) (k := k) (f := f) (m := m) (alignPostGate j e)
  have h2 := StrokeMicro.length (p := p) (k := k) (f := f) (m := m) (alignPullGate j e)
  omega

theorem unalignScans_length_le (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    ((unalignScans (f := f) j e).length) ≤ 4 * StrokeScript.width p k + 2 := by
  rw [unalignScans, List.length_append]
  have h1 := StrokeMicro.length (p := p) (k := k) (f := f) (m := m)
    (Gate.pull j (-StrokeShear.pullHom (relOf (f := f) e)))
  have h2 := StrokeMicro.length (p := p) (k := k) (f := f) (m := m)
    (Gate.post j (-StrokeShear.postHom (relOf (f := f) e)))
  omega

#print axioms align_code
#print axioms unalign_code
#print axioms postHom_L
#print axioms postHom_R
#print axioms pullHom_spike
#print axioms align_atoms_run
#print axioms unalign_atoms_run
#print axioms align_atoms_back_run
#print axioms unalign_atoms_back_run
#print axioms alignScans_length_le
end
end AdaptiveTape.StrokeMinor.Align36
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
