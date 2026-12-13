/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockRectPackedStage
import AdaptiveSignedClockLiveWeights
import AdaptiveSignedClockStreamBudget
import AdaptiveSignedClockLiveLoop
import AdaptiveSignedClockCompactReadback
import AdaptiveSignedClockFlatEntry
import AdaptiveSignedClockNativeCodec
import AdaptiveNativeClockBank

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

set_option maxHeartbeats 800000

/-! # Rectangular stream-level signed clock

Parallel rectangular replicas of the square stream chain
(`serialize`, `wire`/`atCell`, `liveTick`, `liveCycle`, `loopStep`,
compact cycle, flat entry/`FlatSource`) for
`PackedSignedClock.Rect.Geometry` with separate radices `shifts`/`clocks`.
Everything geometry-generic is reused verbatim (`tick`, `cells`,
`predecessor`, `leftPass`/`rightPass`, `loopStep`, `repackSlabs`,
`compactExpand`, `cutUniform`, `cutSlabs`, `paddedStrips`, `flatEntry`,
`trimFlat`, the whole weights/budget machinery); only the
geometry-bound definitions and lemmas are replicated.  The cycle grade
is `g.shifts` throughout, matching
`PackedSignedClock.Rect.produce_full_cycle_read`. -/

section RectStream

open PackedSignedClock.Rect

variable (g : PackedSignedClock.Rect.Geometry) [NeZero g.shifts] [NeZero g.clocks]

/-- Rectangular slab index: `(prefix, batch, label)`. -/
private def rectN (g : PackedSignedClock.Rect.Geometry) : ℕ :=
  g.prefixes * g.batches * g.labels

private def rectCoord (g : PackedSignedClock.Rect.Geometry)
    (u : Fin (rectN g)) (i : ZMod g.shifts) (j : ZMod g.clocks) (t : Fin g.suffix) :
    PackedSignedClock.Rect.Coord g :=
  let (v, label) := finProdFinEquiv.symm u
  let (pre, batch) := finProdFinEquiv.symm v
  ⟨pre, batch, label, i, j, t⟩

/-- Rectangular serialization of a packed bank: slabs over
`(prefix, batch, label)`, rows over `ZMod shifts`, then `ZMod clocks`,
then suffix. -/
def rectSerialize (f : PackedSignedClock.Rect.Coord g → Signed) : Slabs Signed :=
  List.ofFn fun u : Fin (rectN g) => List.ofFn fun i : Fin g.shifts =>
    List.ofFn fun j : Fin g.clocks => List.ofFn fun t =>
      f (rectCoord g u i.val j.val t)

private theorem rect_pred_val {n : ℕ} [NeZero n] (i : ZMod n) :
    (i - 1).val = (i.val + (n - 1)) % n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_one]; rfl

private theorem rect_predecessor_fn {B : Type*} {n : ℕ} [NeZero n] (f : ZMod n → B) :
    predecessor (List.ofFn fun i : Fin n => f (i.val : ZMod n)) =
      List.ofFn (fun i : Fin n => f ((i.val : ZMod n) - 1)) := by
  rw [predecessor_eq_rotate]
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
    congr 1
    rw [← ZMod.natCast_zmod_val ((k : ZMod n) - 1), rect_pred_val, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show k < n by simpa using hk')]

theorem rect_left_serialize (f : PackedSignedClock.Rect.Coord g → Signed) :
    leftPass (rectSerialize g f) =
      rectSerialize g (fun x => f {x with i := x.i - 1}) := by
  simp only [leftPass, rectSerialize, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext u
  exact rect_predecessor_fn (fun i => List.ofFn fun j : Fin g.clocks =>
    List.ofFn fun t => f (rectCoord g u i j.val t))

theorem rect_right_serialize (f : PackedSignedClock.Rect.Coord g → Signed) :
    rightPass (rectSerialize g f) =
      rectSerialize g (fun x => f {x with j := x.j - 1}) := by
  simp only [rightPass, rectSerialize, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext u
  apply congrArg List.ofFn
  funext i
  exact rect_predecessor_fn (fun j => List.ofFn fun t => f (rectCoord g u i.val j t))

private theorem rectProduct {m n : ℕ} {B : Type*} (F : Fin (m * n) → B) :
    (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => F (finProdFinEquiv (i, j))))).flatten =
      List.ofFn F := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg F
  apply Fin.ext
  change j.val + n * i.val = _
  ring

theorem rect_flat_serialize (f : PackedSignedClock.Rect.Coord g → Signed) :
    (rectSerialize g f).flatten.flatten.flatten =
      List.ofFn (fun k => f (PackedSignedClock.Rect.decode g k)) := by
  have dims : g.cells = ((rectN g * g.shifts) * g.clocks) * g.suffix := by
    unfold PackedSignedClock.Rect.Geometry.cells PackedSignedClock.Rect.Geometry.paddedWidth
      rectN PackedSignedClock.Rect.Geometry.stride
    ring
  let d (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      PackedSignedClock.Rect.Coord g :=
    let (w, t) := finProdFinEquiv.symm k
    let (v, j) := finProdFinEquiv.symm w
    let (u, i) := finProdFinEquiv.symm v
    rectCoord g u i.val j.val t
  have eq (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      (d k).addr g = k.cast dims.symm := by
    let e := finProdFinEquiv (m := (rectN g * g.shifts) * g.clocks) (n := g.suffix)
    obtain ⟨⟨w, t⟩, rfl⟩ := e.surjective k
    obtain ⟨⟨v, j⟩, rfl⟩ := (finProdFinEquiv (m := rectN g * g.shifts) (n := g.clocks)).surjective w
    obtain ⟨⟨u, i⟩, rfl⟩ := (finProdFinEquiv (m := rectN g) (n := g.shifts)).surjective v
    obtain ⟨⟨z, label⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes * g.batches) (n := g.labels)).surjective u
    obtain ⟨⟨pre, batch⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes) (n := g.batches)).surjective z
    apply Fin.ext
    simp only [d, e, Equiv.symm_apply_apply, rectCoord, PackedSignedClock.Rect.Coord.addr,
      Fin.val_cast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    change _ = t.val + g.suffix * (j.val + g.clocks * (i.val + g.shifts *
      (label.val + g.labels * (batch.val + g.batches * pre.val))))
    unfold fragmentAddress PackedSignedClock.Rect.Geometry.paddedWidth
      PackedSignedClock.Rect.Geometry.stride
    ring
  have dec (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      d k = PackedSignedClock.Rect.decode g (k.cast dims.symm) := by
    rw [← eq, PackedSignedClock.Rect.decode_addr]
  have flat : (rectSerialize g f).flatten.flatten.flatten = List.ofFn (fun k => f (d k)) := by
    rw [← rectProduct (fun k => f (d k))]
    unfold rectSerialize
    congr 1
    rw [← rectProduct (fun w : Fin ((rectN g * g.shifts) * g.clocks) =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (w, t)))))]
    congr 1
    rw [← rectProduct (fun v : Fin (rectN g * g.shifts) => List.ofFn (fun j : Fin g.clocks =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (finProdFinEquiv (v, j), t))))))]
    simp only [d, Equiv.symm_apply_apply]
  rw [flat]
  apply List.ext_getElem
  · simp [dims]
  · intro k hk hk'
    simp only [List.getElem_ofFn, dec]
    rfl

/-- The rectangular packed tape wire: per-cell headers in packed
address order, plus the rectangular serialization. -/
def rectWire (input : PackedSignedClock.Rect.Bank g Signed)
    (header : PackedSignedClock.Rect.Coord g → Header) : Wire :=
  (List.ofFn (fun k => header (PackedSignedClock.Rect.decode g k)),
    rectSerialize g (fun x => input.read g (x.addr g)))

/-- The rectangular cell at a coordinate: header plus the two routed
predecessor records. -/
def rectAtCell (input : PackedSignedClock.Rect.Bank g Signed)
    (header : PackedSignedClock.Rect.Coord g → Header)
    (x : PackedSignedClock.Rect.Coord g) : Cell :=
  (header x, input.read g (({x with i := x.i - 1} : PackedSignedClock.Rect.Coord g).addr g),
    input.read g (({x with j := x.j - 1} : PackedSignedClock.Rect.Coord g).addr g))

theorem rect_cells_wire (input : PackedSignedClock.Rect.Bank g Signed)
    (header : PackedSignedClock.Rect.Coord g → Header) :
    cells (rectWire g input header) =
      List.ofFn (fun k => rectAtCell g input header (PackedSignedClock.Rect.decode g k)) := by
  simp only [cells, rectWire, lands, falls, rect_left_serialize, rect_right_serialize,
    rect_flat_serialize]
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [rectAtCell]

/-- The canonical rectangular wire is aligned by geometry. -/
def rectClockWire (input : PackedSignedClock.Rect.Bank g Signed)
    (header : PackedSignedClock.Rect.Coord g → Header) : Aligned := by
  refine ⟨rectWire g input header, ?_⟩
  have h₁ : (lands (rectWire g input header).2).length = g.cells := by
    simp only [rectWire, lands, rect_left_serialize, rect_flat_serialize, List.length_ofFn]
  have h₂ : (falls (rectWire g input header).2).length = g.cells := by
    simp only [rectWire, falls, rect_right_serialize, rect_flat_serialize, List.length_ofFn]
  constructor
  · exact h₁.trans h₂.symm
  · simp only [List.length_zip, h₁, h₂, min_self]
    exact List.length_ofFn

/-- One rectangular live tick on tape: generate per-cell headers from
raw controls, then run the generic packed tick. -/
def rectLiveTick (p : LiveWire) := tick (generatedWire p)

/-- Rectangular raw clock wire from a bank and raw controls. -/
def rectRawClockWire (input : PackedSignedClock.Rect.Bank g Signed)
    (controls : PackedSignedClock.Rect.Coord g → RawHeader) : LiveWire :=
  (List.ofFn (fun k => controls (PackedSignedClock.Rect.decode g k)),
    rectSerialize g (fun x => input.read g (x.addr g)))

theorem rect_generated_rawClockWire (input : PackedSignedClock.Rect.Bank g Signed)
    (controls : PackedSignedClock.Rect.Coord g → RawHeader) :
    generatedWire (rectRawClockWire g input controls) =
      rectWire g input (generate ∘ controls) := by
  simp only [generatedWire, rectRawClockWire, rectWire, List.map_ofFn, Function.comp_def]

/-- The rectangular aligned live wire. -/
def rectLiveClockWire (input : PackedSignedClock.Rect.Bank g Signed)
    (controls : PackedSignedClock.Rect.Coord g → RawHeader) : LiveAligned :=
  ⟨rectRawClockWire g input controls,
    ⟨rectClockWire g input (generate ∘ controls),
     (rect_generated_rawClockWire g input controls).symm⟩⟩

/-- One bounded rectangular tape tick (grade `shifts` per cycle, one
tick here). -/
theorem rectLiveTick_bounded :
    BoundedTask (fun p : LiveAligned => liveTime p.val) (fun p => livePeak p.val)
      (fun p => send p.val) (fun p => send (rectLiveTick p.val)) :=
  liveTick_bounded

/-- The rectangular per-cell raw control: the phase exponent is the
*left* selector value (over `ZMod shifts`), exactly as in the square
clock. -/
def rectControl (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (x : PackedSignedClock.Rect.Coord g) : RawHeader :=
  (width, coeffWidth, List.replicate x.i.val (), a, L (x.i - 1), c, V (x.j - 1), q)

/-- Local exact readback of the rectangular live tick against the
rectangular packed tick (`PackedSignedClock.Rect.tick_read`). -/
theorem rectLiveTick_read (input : PackedSignedClock.Rect.Bank g Signed)
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (x : PackedSignedClock.Rect.Coord g)
    (gen : GenFits (rectControl g width coeffWidth a c q L V x))
    (fit₁ : MagnitudesFit
      (firstArgs (rectAtCell g input (generate ∘ rectControl g width coeffWidth a c q L V) x)))
    (fit₂ : MagnitudesFit
      (secondArgs (rectAtCell g input (generate ∘ rectControl g width coeffWidth a c q L V) x))) :
    let out := rectLiveTick (rectRawClockWire g input (rectControl g width coeffWidth a c q L V))
    ∃ h : (x.addr g).val < out.length,
      signedMagnitudeValue (out[(x.addr g).val]'h) =
        (PackedSignedClock.Rect.tick g (signedMagnitudeValue q) (signedMagnitudeValue a)
          (signedMagnitudeValue c)
          (fun i => signedMagnitudeValue (L i) • LinearMap.id)
          (fun j => signedMagnitudeValue (V j) • LinearMap.id)
          (PackedSignedClock.Rect.emit g
            (fun k => signedMagnitudeValue (input.read g k)))).read g (x.addr g) := by
  have hv := generate_value _ gen
  simp only [rectControl, leftArgs, rightArgs, List.length_replicate] at hv
  unfold rectLiveTick
  rw [rect_generated_rawClockWire]
  have len : (tick (rectWire g input
      (generate ∘ rectControl g width coeffWidth a c q L V))).length = g.cells := by
    simp [tick, rect_cells_wire]
  refine ⟨len.symm ▸ (x.addr g).isLt, ?_⟩
  simp only [tick, List.getElem_map, rect_cells_wire, List.getElem_ofFn]
  change signedMagnitudeValue (compute (rectAtCell g input
    (generate ∘ rectControl g width coeffWidth a c q L V)
    (PackedSignedClock.Rect.decode g (x.addr g)))) = _
  rw [PackedSignedClock.Rect.decode_addr]
  rw [compute_magnitude_value _ fit₁ fit₂, PackedSignedClock.Rect.tick_read]
  simp only [rectAtCell, Function.comp_apply, rectControl, hv.1, hv.2,
    LinearMap.smul_apply, LinearMap.id_apply, PackedSignedClock.Rect.rows,
    PackedSignedClock.Rect.read_emit, smul_eq_mul]
  ring

theorem rectLiveTick_length (input : PackedSignedClock.Rect.Bank g Signed)
    (controls : PackedSignedClock.Rect.Coord g → RawHeader) :
    (rectLiveTick (rectRawClockWire g input controls)).length = g.cells := by
  simp [rectLiveTick, rect_generated_rawClockWire, tick, rect_cells_wire]

/-- One rectangular live bank tick. -/
def rectLiveBankTick (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) : PackedSignedClock.Rect.Bank g Signed :=
  PackedSignedClock.Rect.emit g fun k =>
    (rectLiveTick (rectRawClockWire g input controls))[k.val]'(by
      rw [rectLiveTick_length]; exact k.isLt)

/-- Iterate the rectangular live bank tick `d` times. -/
def rectLiveCycle (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (initial : PackedSignedClock.Rect.Bank g Signed) : ℕ → PackedSignedClock.Rect.Bank g Signed
  | 0 => initial
  | n + 1 => rectLiveBankTick g controls (rectLiveCycle controls initial n)

/-- Per-step magnitude fits for the rectangular live cycle. -/
def RectStepFits (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) : Prop := ∀ x,
  MagnitudesFit (firstArgs (rectAtCell g input (generate ∘ controls) x)) ∧
    MagnitudesFit (secondArgs (rectAtCell g input (generate ∘ controls) x))

/-- The rectangular live cycle rows are the rectangular producer's
rows (`rectProduce`). -/
theorem rectLiveCycle_rows {R : Type} [CommRing R]
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (initial : PackedSignedClock.Rect.Bank g Signed) (d : ℕ)
    (gen : ∀ x, GenFits (rectControl g width coeffWidth a c q L V x))
    (fit : ∀ n < d, RectStepFits g (rectControl g width coeffWidth a c q L V)
      (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial n))
    (x : PackedSignedClock.Rect.Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    (PackedSignedClock.Rect.rows g
      (PackedSignedClock.Rect.emit g
        (fun k => val ((rectLiveCycle g (rectControl g width coeffWidth a c q L V)
          initial d).read g k))) x) =
      PackedSignedClock.Rect.rectProduce g (val q) (val a) (val c)
        (fun i => val (L i) • LinearMap.id) (fun j => val (V j) • LinearMap.id)
        (PackedSignedClock.Rect.rows g (PackedSignedClock.Rect.emit g
          (fun k => val (initial.read g k))) x) d := by
  let ctrl := rectControl g width coeffWidth a c q L V
  let val : Signed → R := fun s => (signedMagnitudeValue s : R)
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := ih (fun n hn => fit n (by omega))
    funext i j
    let y : PackedSignedClock.Rect.Coord g := {x with i := i, j := j}
    let input := rectLiveCycle g ctrl initial d
    have f := fit d (Nat.lt_succ_self d) y
    obtain ⟨_, read⟩ := rectLiveTick_read g input width coeffWidth a c q L V y (gen y) f.1 f.2
    rw [PackedSignedClock.Rect.rectProduce, ← prev, PackedSignedClock.Rect.rectTick_apply,
      rectLiveCycle]
    simp only [PackedSignedClock.Rect.rows, PackedSignedClock.Rect.read_emit, y]
    change val ((rectLiveBankTick g ctrl input).read g (y.addr g)) = _
    have readEq : (rectLiveBankTick g ctrl input).read g (y.addr g) =
        (rectLiveTick (rectRawClockWire g input ctrl))[(y.addr g).val]'(by
          rw [rectLiveTick_length]; exact (y.addr g).isLt) :=
      PackedSignedClock.Rect.read_emit _ _ _
    unfold val
    rw [readEq, read]
    simp only [PackedSignedClock.Rect.tick_read, PackedSignedClock.Rect.rectTick_apply,
      LinearMap.smul_apply, LinearMap.id_apply, PackedSignedClock.Rect.rows,
      PackedSignedClock.Rect.read_emit, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_pow, y]
    rfl

/-- Rectangular full-cycle (grade `g.shifts`) live readback from the
rectangular producer's full-cycle theorem.

**Corrected statement (no `hdvd`).**  The previously assumed
`hdvd : g.clocks ∣ g.shifts` was used only to rewrite the reached
right selector after `g.shifts` ticks,
`x.j - (g.shifts : ZMod g.clocks)`, (and the initial-row read at
that selector) back to `x.j`.  That divisibility is *false* for
general production inputs: `shifts` and `clocks` are the lengths
of two independent coefficient lists
(`RectStageInput.shiftsPositive` / `clocksPositive`, bounded only
by `batchFits`), and no production constructor
(`mkStageHeader`/`stageRegime`/`stageWire`) relates them.  The
exact statement therefore keeps the stopped right product
`cyclicProduct v g.shifts x.j` applied to the initial bank value
at the **wrapped coordinate** `{ x with j := x.j - (g.shifts :
ZMod g.clocks) }` — note the value moves to the wrapped
coordinate; only the product's endpoint stays `x.j`.  (Evaluating
the product at the wrapped selector instead would run `g.shifts`
extra steps and is not what the tick computes; see
`PackedSignedClock.Rect.rectProduce_full_cycle_rows`.)  The old
form, with both the product and the initial cell at `x`, is the
conditional corollary `rectLiveCycle_full_read_of_dvd` below,
which assumes `hdvd` explicitly. -/
theorem rectLiveCycle_full_read {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → R)) p]
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (initial : PackedSignedClock.Rect.Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (rectControl g width coeffWidth a c q L V x))
    (fit : ∀ n < g.shifts, RectStepFits g (rectControl g width coeffWidth a c q L V)
      (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial n))
    (x : PackedSignedClock.Rect.Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.shifts → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.clocks → Module.End R R := fun j => val (V j) • LinearMap.id
    val ((rectLiveCycle g (rectControl g width coeffWidth a c q L V)
        initial g.shifts).read g (x.addr g)) =
      val a ^ g.shifts • cyclicProduct l g.shifts x.i
          (val (initial.read g (x.addr g))) +
        val c ^ g.shifts • cyclicProduct v g.shifts x.j
          (val (initial.read g
            (({ x with j := x.j - (g.shifts : ZMod g.clocks) } :
              PackedSignedClock.Rect.Coord g).addr g))) := by
  dsimp only
  let val : Signed → R := fun s => (signedMagnitudeValue s : R)
  let l : ZMod g.shifts → Module.End R R := fun i => val (L i) • LinearMap.id
  let v : ZMod g.clocks → Module.End R R := fun j => val (V j) • LinearMap.id
  let init := PackedSignedClock.Rect.rows g
    (PackedSignedClock.Rect.emit g (fun k => val (initial.read g k))) x
  have comm (i : ZMod g.shifts) (j : ZMod g.clocks) : Commute (v j) (l i) := by
    apply LinearMap.ext
    intro z
    simp only [Module.End.mul_apply, l, v, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    ring
  have hr := congrFun (congrFun (rectLiveCycle_rows (R := R) g width coeffWidth a c q L V
    initial g.shifts gen fit x) x.i) x.j
  have hz : NeZero (h * p ^ e) := ⟨cycle ▸ NeZero.ne g.shifts⟩
  have hfull : PackedSignedClock.Rect.rectProduce g (val q) (val a) (val c) l v init
        g.shifts x.i x.j =
      val a ^ g.shifts • cyclicProduct l g.shifts x.i (init x.i x.j) +
        val c ^ g.shifts • cyclicProduct v g.shifts x.j
          (init x.i (x.j - (g.shifts : ZMod g.clocks))) :=
    PackedSignedClock.Rect.rectProduce_full_cycle_rows g e (val q) (val a) (val c)
      hp cycle root primitive l v comm init x
  have hi : init x.i x.j = val (initial.read g (x.addr g)) := by
    cases x
    simp [init, PackedSignedClock.Rect.rows, val]
  have hj : init x.i (x.j - (g.shifts : ZMod g.clocks)) =
      val (initial.read g
        (({ x with j := x.j - (g.shifts : ZMod g.clocks) } :
          PackedSignedClock.Rect.Coord g).addr g)) := by
    cases x
    simp [init, PackedSignedClock.Rect.rows, val]
  change val ((rectLiveCycle g (rectControl g width coeffWidth a c q L V)
      initial g.shifts).read g (x.addr g)) =
    val a ^ g.shifts • cyclicProduct l g.shifts x.i (val (initial.read g (x.addr g))) +
      val c ^ g.shifts • cyclicProduct v g.shifts x.j
        (val (initial.read g
          (({ x with j := x.j - (g.shifts : ZMod g.clocks) } :
            PackedSignedClock.Rect.Coord g).addr g)))
  rw [← hi, ← hj, ← hfull]
  convert hr using 2
  · cases x; simp [PackedSignedClock.Rect.rows, val]

/-- One rectangular loop step: regenerate headers, tick, repack slabs.
Reuses the generic `loopStep` (which is `liveTick`-based; the rectangular
tick coincides definitionally with `liveTick` on rectangular wires). -/
theorem rect_rawClockWire_loop (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) :
    loopStep (rectRawClockWire g input controls) =
      rectRawClockWire g (rectLiveBankTick g controls input) controls := by
  let x := (rectRawClockWire g input controls).2
  let y := (rectRawClockWire g (rectLiveBankTick g controls input) controls).2
  have flat : y.flatten.flatten.flatten =
      rectLiveTick (rectRawClockWire g input controls) := by
    simp only [y, rectRawClockWire, rect_flat_serialize, PackedSignedClock.Rect.addr_decode,
      rectLiveBankTick, PackedSignedClock.Rect.read_emit]
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact (rectLiveTick_length g input controls).symm
    · intro k hk hk'
      simp
  have shape (f₁ f₂ : PackedSignedClock.Rect.Coord g → Signed) :
      slabShape (rectSerialize g f₁) = slabShape (rectSerialize g f₂) := by
    have rr {A : Type} : (ruler : List A → Tally) = fun l => tally l.length := by
      funext l; simp [ruler, tally]
    simp only [slabShape, rectSerialize, List.map_flatten, List.map_ofFn,
      Function.comp_def, rr, List.length_ofFn]
  have hxy : slabShape x = slabShape y :=
    shape (fun kk => input.read g (kk.addr g))
      (fun kk => (rectLiveBankTick g controls input).read g (kk.addr g))
  have hrep : repackSlabs (liveTick (rectRawClockWire g input controls),
        slabShape (rectRawClockWire g input controls).2) = y := by
    have h := repackSlabs_exact x y hxy
    rw [flat] at h
    exact h
  exact congrArg (fun z => ((rectRawClockWire g input controls).1, z)) hrep

/-- Rectangular cycle input: a rectangular geometry with both radices
nonzero, raw controls, and an initial rectangular bank. -/
structure RectCycleInput where
  g : PackedSignedClock.Rect.Geometry
  shiftsPositive : g.shifts ≠ 0
  clocksPositive : g.clocks ≠ 0
  controls : @PackedSignedClock.Rect.Coord g → RawHeader
  initial : PackedSignedClock.Rect.Bank g Signed

instance (p : RectCycleInput) : NeZero p.g.shifts := ⟨p.shiftsPositive⟩
instance (p : RectCycleInput) : NeZero p.g.clocks := ⟨p.clocksPositive⟩

/-- The rectangular cycle state after `j` ticks. -/
def rectCycleState (p : RectCycleInput) (j : ℕ) : LiveWire :=
  rectRawClockWire p.g (rectLiveCycle p.g p.controls p.initial j) p.controls

def rectCycleRoom (p : RectCycleInput) :=
  max (size (tally p.g.shifts))
    (max (((List.range (p.g.shifts + 1)).map (fun j => size (rectCycleState p j))).foldr max 0)
      (((List.range p.g.shifts).map (fun j => loopPeak (rectCycleState p j))).foldr max 0))

private theorem rectMaxList (xs : List ℕ) (x : ℕ) (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h | h
    · subst a; exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

def rectCycleWork (p : RectCycleInput) :=
  (∑ j ∈ Finset.range p.g.shifts, (loopTime (rectCycleState p j) + 2)) + 1

/-- Bounded rectangular full cycle (grade `shifts`), mirroring
`liveCycle_bounded` with `side` replaced by `shifts`. -/
theorem rectLiveCycle_bounded : BoundedTask rectCycleWork rectCycleRoom
    (fun p => send (tally p.g.shifts, rectCycleState p 0))
    (fun p => send (rectCycleState p p.g.shifts)) := by
  let table (_ : RectCycleInput) (_ : ℕ) : Tree := send ()
  let state (p : RectCycleInput) (j : ℕ) : Tree := send (rectCycleState p j)
  let select (z : (p : RectCycleInput) × Fin p.g.shifts) :=
    rectLiveClockWire z.1.g (rectLiveCycle z.1.g z.1.controls z.1.initial z.2.val) z.1.controls
  have discard : Easy (Prod.snd : Unit × LiveWire → LiveWire) := Easy.snd
  have init := (BoundedTask.of_time discard).on
    (fun z : (p : RectCycleInput) × Fin p.g.shifts => ((), rectCycleState z.1 z.2.val))
  have consume := (loopStep_bounded.on select).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => by
      change send (loopStep (rectCycleState z.1 z.2.val)) =
        send (rectCycleState z.1 (z.2.val + 1))
      rw [rectCycleState, rect_rawClockWire_loop]; rfl)
  let time (p : RectCycleInput) (j : ℕ) := size ((), rectCycleState p j) + loopTime (rectCycleState p j)
  let space (p : RectCycleInput) (j : ℕ) :=
    max (2 * size ((), rectCycleState p j)) (loopPeak (rectCycleState p j))
  let room (p : RectCycleInput) := 6 * rectCycleRoom p
  have step : BoundedTask
      (fun z : (p : RectCycleInput) × Fin p.g.shifts => time z.1 z.2.val)
      (fun z => space z.1 z.2.val)
      (fun z => .fork (table z.1 z.2.val) (state z.1 z.2.val))
      (fun z => state z.1 (z.2.val + 1)) := by
    exact (init.compose consume).conform (fun _ => rfl)
      (fun z => by simp only [space, two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)
  have forest (p : RectCycleInput) : Task.forest (table p) (List.range p.g.shifts) =
      send (tally p.g.shifts) := by
    have aux (xs : List ℕ) : Task.forest (table p) xs = send (tally xs.length) := by
      induction xs with
      | nil => rfl
      | cons j xs ih =>
        change (send ()).fork (Task.forest (table p) xs) = send (() :: tally xs.length)
        rw [send_cons, ih]
    simpa using aux (List.range p.g.shifts)
  have hs (p : RectCycleInput) (j : ℕ) (hj : j ≤ p.g.shifts) :
      size (rectCycleState p j) ≤ rectCycleRoom p := by
    apply le_trans (rectMaxList _ _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
    exact (le_max_left ..).trans (le_max_right ..)
  have hw (p : RectCycleInput) (j : ℕ) (hj : j < p.g.shifts) :
      loopPeak (rectCycleState p j) ≤ rectCycleRoom p := by
    apply le_trans (rectMaxList _ _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    exact (le_max_right ..).trans (le_max_right ..)
  have hpos (p : RectCycleInput) : 1 ≤ rectCycleRoom p := by
    have hle : size (tally p.g.shifts) ≤ rectCycleRoom p := le_max_left ..
    rw [size_tally] at hle
    omega
  have run := BoundedTask.indexedPasses (fun p : RectCycleInput => p.g.shifts) table state
    time space room step
    (fun p => by
      rw [forest]
      change size (tally p.g.shifts) ≤ _
      have hle : size (tally p.g.shifts) ≤ rectCycleRoom p := le_max_left ..
      unfold room; omega)
    (fun p j hj => by
      change size (rectCycleState p j) ≤ _
      have hle := hs p j hj; unfold room; omega)
    (fun p j hj => by
      have a := hs p j hj.le
      have b := hw p j hj
      have c := hpos p
      rw [size_prod] at a
      simp only [space, room, max_le_iff, size_prod, show size () = 1 from rfl]
      omega)
  have compiled := run.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by rw [forest]) (fun _ => rfl)
  refine compiled.bound 2 6 ?_ ?_
  · intro p
    have hsum : (∑ j ∈ Finset.range p.g.shifts, (time p j + (table p j).count + 1)) ≤
        ∑ j ∈ Finset.range p.g.shifts, 2 * (loopTime (rectCycleState p j) + 2) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [time, loopTime, size_prod, table, show size () = 1 from rfl,
        show (send ()).count = 1 from rfl]
      omega
    rw [← Finset.mul_sum] at hsum
    unfold rectCycleWork
    omega
  · intro p; unfold room; omega

/-- Rectangular compact controls encoding: identical tuple shape to
`compactEncode`, with `List.ofFn` tables over `Fin shifts`/`Fin clocks`. -/
def rectCompactEncode (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed) : CompactControls :=
  ((width, coeffWidth, a, c, q), tally g.suffix,
    tally (g.prefixes * g.batches * g.labels),
    List.ofFn (fun i : Fin g.shifts => L i.val), List.ofFn (fun j : Fin g.clocks => V j.val))

private theorem rectReplicate_ofFn {A : Type} (n : ℕ) (a : A) :
    List.replicate n a = List.ofFn (fun _ : Fin n => a) := by
  apply List.ext_getElem <;> simp

private def rectShape {A : Type} (f : PackedSignedClock.Rect.Coord g → A) : Slabs A :=
  List.ofFn fun u : Fin (rectN g) => List.ofFn fun i : Fin g.shifts =>
    List.ofFn fun j : Fin g.clocks => List.ofFn fun t : Fin g.suffix =>
      f (rectCoord g u i.val j.val t)

private theorem rectFlatShape {A : Type} (f : PackedSignedClock.Rect.Coord g → A) :
    (rectShape g f).flatten.flatten.flatten =
      List.ofFn (fun k => f (PackedSignedClock.Rect.decode g k)) := by
  have dims : g.cells = ((rectN g * g.shifts) * g.clocks) * g.suffix := by
    unfold PackedSignedClock.Rect.Geometry.cells PackedSignedClock.Rect.Geometry.paddedWidth
      rectN PackedSignedClock.Rect.Geometry.stride
    ring
  let d (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      PackedSignedClock.Rect.Coord g :=
    let (w, t) := finProdFinEquiv.symm k
    let (v, j) := finProdFinEquiv.symm w
    let (u, i) := finProdFinEquiv.symm v
    rectCoord g u i.val j.val t
  have eq (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      (d k).addr g = k.cast dims.symm := by
    let e := finProdFinEquiv (m := (rectN g * g.shifts) * g.clocks) (n := g.suffix)
    obtain ⟨⟨w, t⟩, rfl⟩ := e.surjective k
    obtain ⟨⟨v, j⟩, rfl⟩ := (finProdFinEquiv (m := rectN g * g.shifts) (n := g.clocks)).surjective w
    obtain ⟨⟨u, i⟩, rfl⟩ := (finProdFinEquiv (m := rectN g) (n := g.shifts)).surjective v
    obtain ⟨⟨z, label⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes * g.batches) (n := g.labels)).surjective u
    obtain ⟨⟨pre, batch⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes) (n := g.batches)).surjective z
    apply Fin.ext
    simp only [d, e, Equiv.symm_apply_apply, rectCoord, PackedSignedClock.Rect.Coord.addr,
      Fin.val_cast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    change _ = t.val + g.suffix * (j.val + g.clocks * (i.val + g.shifts *
      (label.val + g.labels * (batch.val + g.batches * pre.val))))
    unfold fragmentAddress PackedSignedClock.Rect.Geometry.paddedWidth
      PackedSignedClock.Rect.Geometry.stride
    ring
  have dec (k : Fin (((rectN g * g.shifts) * g.clocks) * g.suffix)) :
      d k = PackedSignedClock.Rect.decode g (k.cast dims.symm) := by
    rw [← eq, PackedSignedClock.Rect.decode_addr]
  have flat : (rectShape g f).flatten.flatten.flatten = List.ofFn (fun k => f (d k)) := by
    rw [← rectProduct (fun k => f (d k))]
    unfold rectShape
    congr 1
    rw [← rectProduct (fun w : Fin ((rectN g * g.shifts) * g.clocks) =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (w, t)))))]
    congr 1
    rw [← rectProduct (fun v : Fin (rectN g * g.shifts) => List.ofFn (fun j : Fin g.clocks =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (finProdFinEquiv (v, j), t))))))]
    simp only [d, Equiv.symm_apply_apply]
  rw [flat]
  apply List.ext_getElem
  · simp [dims]
  · intro k hk hk'
    simp only [List.getElem_ofFn, dec]
    rfl

theorem rectCompactExpand_exact (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed) :
    compactExpand (rectCompactEncode g width coeffWidth a c q L V) =
      List.ofFn (fun k => rectControl g width coeffWidth a c q L V
        (PackedSignedClock.Rect.decode g k)) := by
  have ord : ordinals (List.ofFn (fun i : Fin g.shifts => L i.val)) =
      List.ofFn (fun i : Fin g.shifts => tally i.val) := by
    have h := fragmentOffsets_lengths (ruler (List.ofFn (fun i : Fin g.shifts => L i.val))) [()]
    have hm : (ordinals (List.ofFn (fun i : Fin g.shifts => L i.val))).map List.length =
        List.range g.shifts := by
      simpa [ordinals, ruler_length] using h
    have he : (List.ofFn (fun i : Fin g.shifts => tally i.val)).map List.length =
        List.range g.shifts := by
      apply List.ext_getElem <;> simp
    apply List.ext_getElem
    · simpa using congrArg List.length (hm.trans he.symm)
    · intro i hi hi'
      have hv := congrArg (fun l : List ℕ => l[i]?) (hm.trans he.symm)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at hv
      apply List.ext_getElem (by simpa only [List.getElem_map, List.getElem_ofFn] using hv)
      intros; exact Subsingleton.elim _ _
  have left : leftControls (List.ofFn (fun i : Fin g.shifts => L i.val)) =
      List.ofFn (fun i : Fin g.shifts => (tally i.val, L ((i.val : ZMod g.shifts) - 1))) := by
    unfold leftControls
    rw [ord, rect_predecessor_fn L]
    apply List.ext_getElem <;> simp
  rw [← rectFlatShape g]
  unfold compactExpand compactAfterZip rectCompactEncode cartesianControls repeatList
    rectShape
  simp only [left, rect_predecessor_fn V, List.map_ofFn, Function.comp_def, makeRaw, fill,
    List.flatMap_def, List.map_flatten, List.map_const', tally_length,
    rectReplicate_ofFn, rectControl]
  simp only [List.flatten_flatten, List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext u
  congr 1
  apply congrArg List.ofFn
  funext i
  congr 1
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext t
  simp [rectCoord, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, tally]

/-- Rectangular compact cycle input. -/
abbrev RectCompactCycleInput := (g : {g : PackedSignedClock.Rect.Geometry //
      g.shifts ≠ 0 ∧ g.clocks ≠ 0}) ×
  Tally × Tally × Signed × Signed × Signed ×
  (ZMod g.val.shifts → Signed) × (ZMod g.val.clocks → Signed) ×
  PackedSignedClock.Rect.Bank g.val Signed

/-- The rectangular object form of a compact cycle input. -/
def rectCompactCycleObject (p : RectCompactCycleInput) : RectCycleInput :=
  letI : NeZero p.1.val.shifts := ⟨p.1.property.1⟩
  letI : NeZero p.1.val.clocks := ⟨p.1.property.2⟩
  ⟨p.1.val, p.1.property.1, p.1.property.2,
    rectControl p.1.val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩

def rectCompactCycleControls (p : RectCompactCycleInput) : CompactControls :=
  letI : NeZero p.1.val.shifts := ⟨p.1.property.1⟩
  letI : NeZero p.1.val.clocks := ⟨p.1.property.2⟩
  rectCompactEncode p.1.val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1

def rectCompactCycleTape (p : RectCompactCycleInput) :=
  let obj := rectCompactCycleObject p
  (rectCompactCycleControls p, (tally obj.g.shifts, (rectCycleState obj 0).2))

def rectCompactBoundary (p : RectCompactCycleInput) :=
  let obj := rectCompactCycleObject p
  (compactExpand (rectCompactCycleControls p), (tally obj.g.shifts, (rectCycleState obj 0).2))

/-- Uniform rectangular full run from compact axis tables. -/
theorem rectCompactCycle_bounded : ∃ t s : CompactControls → ℕ,
    BoundedTask (fun p => t (rectCompactCycleControls p) + size (rectCompactBoundary p) +
        rectCycleWork (rectCompactCycleObject p))
      (fun p => max (s (rectCompactCycleControls p) + size (rectCompactCycleTape p).2)
        (max (size (rectCompactBoundary p) + size (rectCompactBoundary p))
          (rectCycleRoom (rectCompactCycleObject p))))
      (fun p => send (rectCompactCycleTape p))
      (fun p => send ((rectCycleState (rectCompactCycleObject p)
        (rectCompactCycleObject p).g.shifts))) := by
  obtain ⟨t, s, expand⟩ := compactExpand_bounded
  let obj := rectCompactCycleObject
  have make := (expand.on rectCompactCycleControls).left
    (fun p => send (rectCompactCycleTape p).2)
  have arrange : Easy (fun p : List RawHeader × Tally × Slabs Signed =>
      (p.2.1, p.1, p.2.2)) := by fun_prop
  have layout := (BoundedTask.of_time arrange).on rectCompactBoundary
  have ea (p : RectCompactCycleInput) : (rectCompactBoundary p).1 =
      (rectCycleState (obj p) 0).1 := by
    let : NeZero p.1.val.shifts := ⟨p.1.property.1⟩
    let : NeZero p.1.val.clocks := ⟨p.1.property.2⟩
    exact rectCompactExpand_exact p.1.val _ _ _ _ _ _ _
  have rewire := layout.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((rectCompactBoundary p).2.1, (rectCompactBoundary p).1,
        (rectCompactBoundary p).2.2) =
        send (tally (obj p).g.shifts, rectCycleState (obj p) 0)
      rw [ea]; rfl)
  refine ⟨t, s, ?_⟩
  exact ((make.compose rewire).compose (rectLiveCycle_bounded.on obj)).conform
    (fun _ => rfl) (fun p => by simp only [max_assoc]; rfl) (fun _ => rfl) (fun _ => rfl)

/-- The rectangular final state after the full grade. -/
def rectCompactFinal (p : RectCompactCycleInput) :=
  rectCycleState (rectCompactCycleObject p) p.1.val.shifts

/-- The flattened rectangular readback. -/
def rectCompactReadback (p : RectCompactCycleInput) :=
  (rectCompactFinal p).2.flatten.flatten.flatten

theorem rectCompactCycle_readback_bounded : ∃ t s : CompactControls → ℕ,
    BoundedTask (fun p => t (rectCompactCycleControls p) + size (rectCompactBoundary p) +
        rectCycleWork (rectCompactCycleObject p) + size (rectCompactFinal p))
      (fun p => max (s (rectCompactCycleControls p) + size (rectCompactCycleTape p).2)
        (max (2 * size (rectCompactBoundary p))
          (max (rectCycleRoom (rectCompactCycleObject p)) (2 * size (rectCompactFinal p)))))
      (fun p => send (rectCompactCycleTape p)) (fun p => send (rectCompactReadback p)) := by
  obtain ⟨t, s, run⟩ := rectCompactCycle_bounded
  have flatten : Easy (fun p : LiveWire => p.2.flatten.flatten.flatten) :=
    Easy.snd.compose (Easy.flatten.compose (Easy.flatten.compose Easy.flatten))
  refine ⟨t, s, ?_⟩
  exact (run.compose ((BoundedTask.of_time flatten).on rectCompactFinal)).conform
    (fun _ => rfl) (fun p => by simp only [two_mul, max_assoc]; rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem rectFlatBank_read (input : PackedSignedClock.Rect.Bank g Signed)
    (x : PackedSignedClock.Rect.Coord g) :
    let flat := (rectSerialize g (fun y => input.read g (y.addr g))).flatten.flatten.flatten
    ∃ h : (x.addr g).val < flat.length, flat[(x.addr g).val]'h = input.read g (x.addr g) := by
  simp only [rect_flat_serialize, PackedSignedClock.Rect.addr_decode]
  refine ⟨by simp, ?_⟩
  rw [List.getElem_ofFn]

/-- Rectangular full-cycle readback in packed address order.
**Corrected: no `hdvd`.**  The stopped right product
`cyclicProduct v g.shifts x.j` is applied to the initial value at
the wrapped coordinate `{ x with j := x.j - (g.shifts : ZMod
g.clocks) }`.  See `rectLiveCycle_full_read`. -/
theorem rectCompactReadback_full_cycle {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → R)) p]
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (initial : PackedSignedClock.Rect.Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (rectControl g width coeffWidth a c q L V x))
    (fit : ∀ n < g.shifts, RectStepFits g (rectControl g width coeffWidth a c q L V)
      (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial n))
    (x : PackedSignedClock.Rect.Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.shifts → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.clocks → Module.End R R := fun j => val (V j) • LinearMap.id
    let out := rectCompactReadback ⟨⟨g, NeZero.ne g.shifts, NeZero.ne g.clocks⟩,
      width, coeffWidth, a, c, q, L, V, initial⟩
    ∃ h : (x.addr g).val < out.length,
      val (out[(x.addr g).val]'h) =
        val a ^ g.shifts • cyclicProduct l g.shifts x.i
            (val (initial.read g (x.addr g))) +
          val c ^ g.shifts • cyclicProduct v g.shifts x.j
            (val (initial.read g
              (({ x with j := x.j - (g.shifts : ZMod g.clocks) } :
                PackedSignedClock.Rect.Coord g).addr g))) := by
  have ⟨bound, read⟩ := rectFlatBank_read g
    (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial g.shifts) x
  refine ⟨bound, ?_⟩
  exact (congrArg (fun s => (signedMagnitudeValue s : R)) read).trans
    (rectLiveCycle_full_read g e hp cycle width coeffWidth a c q L V initial
      root primitive gen fit x)

/-- The old `x.j` form of `rectCompactReadback_full_cycle`, retained
only under the explicit divisibility `hdvd : g.clocks ∣ g.shifts`
(which does **not** hold for general production coefficient
streams). -/
theorem rectCompactReadback_full_cycle_of_dvd {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.shifts) (hdvd : g.clocks ∣ g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → R)) p]
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (initial : PackedSignedClock.Rect.Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (rectControl g width coeffWidth a c q L V x))
    (fit : ∀ n < g.shifts, RectStepFits g (rectControl g width coeffWidth a c q L V)
      (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial n))
    (x : PackedSignedClock.Rect.Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.shifts → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.clocks → Module.End R R := fun j => val (V j) • LinearMap.id
    let out := rectCompactReadback ⟨⟨g, NeZero.ne g.shifts, NeZero.ne g.clocks⟩,
      width, coeffWidth, a, c, q, L, V, initial⟩
    ∃ h : (x.addr g).val < out.length,
      val (out[(x.addr g).val]'h) =
        val a ^ g.shifts • cyclicProduct l g.shifts x.i
            (val (initial.read g (x.addr g))) +
          val c ^ g.shifts • cyclicProduct v g.shifts x.j
            (val (initial.read g (x.addr g))) := by
  obtain ⟨bound, read⟩ := rectCompactReadback_full_cycle g e hp cycle width coeffWidth
    a c q L V initial root primitive gen fit x
  refine ⟨bound, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hcast : (g.shifts : ZMod g.clocks) = 0 := by rw [hk]; simp
  rw [hcast, sub_zero] at read
  exact read

/-- **The `x.j` form of `rectLiveCycle_full_read` under `hdvd`**
(correction corollary; `hdvd` is false in general production, see
`rectLiveCycle_full_read`). -/
theorem rectLiveCycle_full_read_of_dvd {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.shifts) (hdvd : g.clocks ∣ g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → R)) p]
    (width coeffWidth : Tally) (a c q : Signed)
    (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (initial : PackedSignedClock.Rect.Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (rectControl g width coeffWidth a c q L V x))
    (fit : ∀ n < g.shifts, RectStepFits g (rectControl g width coeffWidth a c q L V)
      (rectLiveCycle g (rectControl g width coeffWidth a c q L V) initial n))
    (x : PackedSignedClock.Rect.Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.shifts → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.clocks → Module.End R R := fun j => val (V j) • LinearMap.id
    val ((rectLiveCycle g (rectControl g width coeffWidth a c q L V)
        initial g.shifts).read g (x.addr g)) =
      val a ^ g.shifts • cyclicProduct l g.shifts x.i
          (val (initial.read g (x.addr g))) +
        val c ^ g.shifts • cyclicProduct v g.shifts x.j
          (val (initial.read g (x.addr g))) := by
  have hwrap := rectLiveCycle_full_read g e hp cycle width coeffWidth a c q L V initial
    root primitive gen fit x
  obtain ⟨k, hk⟩ := hdvd
  have hcast : (g.shifts : ZMod g.clocks) = 0 := by rw [hk]; simp
  rw [hcast, sub_zero] at hwrap
  exact hwrap

/-! ## Rectangular flat entry / source (grade `shifts`) -/

/-- Rectangular flat header: prefix count, unpadded strip width, zero
count, payload width, shifts, clocks, suffix, slabs per prefix. -/
abbrev RectFlatHeader := Tally × Tally × Tally × Tally × Tally × Tally × Tally × Tally

/-- Padding for rectangular strips: identical to `paddedStrips` but on
the 8-field rectangular header.  Only the first four fields are read
(prefix count, live strip width, gap, payload width). -/
def rectPaddedStrips (p : RectFlatHeader × Flat) : List Flat :=
  polyPush padStrip (fill (flatZero p.1.2.2.2.1) p.1.2.2.1,
    cutUniform (p.1.1, p.1.2.1, p.2))

theorem rectPaddedStrips_poly : Poly rectPaddedStrips := by
  have zero : Easy (fun p : RectFlatHeader × Flat => flatZero p.1.2.2.2.1) := by
    unfold flatZero; fun_prop
  have gap : Easy (fun p : RectFlatHeader × Flat => p.1.2.2.1) := by fun_prop
  have strips : Easy (fun p : RectFlatHeader × Flat => (p.1.1, p.1.2.1, p.2)) := by fun_prop
  have pad : Easy padStrip := by unfold padStrip; fun_prop
  have fillLive : Poly (fun p : Signed × Tally => fill p.1 p.2) :=
    Poly.push (false, []) () Easy.fst.poly
  exact (((zero.pair gap).poly.compose fillLive).pair
    (strips.poly.compose cutUniform_poly)).compose (Poly.push [] [] pad.poly)

/-- Cut suffix chunks, then clock-rows, then shift-rows, then slabs.
All cuts use the live tape; dimensions are shared across strips. -/
def rectCutSlabs (p : (Tally × Tally × Tally × Tally) × Flat) : Slabs Signed :=
  let (shiftsT, clocksT, suffixT, slabsT) := p.1
  let chunks : List (List Signed) :=
    cutUniform ((fill (fill slabsT shiftsT).flatten clocksT).flatten,
      suffixT, p.2)
  let crows : List (List (List Signed)) :=
    cutUniform ((fill slabsT shiftsT).flatten, clocksT, chunks)
  cutUniform (slabsT, shiftsT, crows)

theorem rectCutSlabs_poly : Poly rectCutSlabs := by
  let P := (Tally × Tally × Tally × Tally) × Flat
  let sh (p : P) := p.1.1
  let cl (p : P) := p.1.2.1
  let sf (p : P) := p.1.2.2.1
  let sl (p : P) := p.1.2.2.2
  have hsh : Easy sh := by unfold sh; fun_prop
  have hcl : Easy cl := by unfold cl; fun_prop
  have hsf : Easy sf := by unfold sf; fun_prop
  have hsl : Easy sl := by unfold sl; fun_prop
  have mulT : Poly (fun p : Tally × Tally => (fill p.1 p.2).flatten) :=
    (Poly.push ([] : Tally) () Easy.fst.poly).compose Easy.flatten.poly
  have rows0 := (hsl.pair hsh).poly.compose mulT
  have rows1 := (rows0.pair hcl.poly).compose mulT
  have first := ((rows1.pair (hsf.poly.pair Easy.snd.poly)).compose cutUniform_poly)
  have second := ((rows0.pair (hcl.poly.pair first)).compose cutUniform_poly)
  have third := ((rows0.pair (hsh.poly.pair second)).compose cutUniform_poly)
  exact ((hsl.poly.pair (hsh.poly.pair second)).compose cutUniform_poly)

private theorem rectMultTally_exact (m n : ℕ) :
    (fill (tally m) (tally n)).flatten = tally (n * m) := by
  apply List.ext_getElem
  · simp [List.length_flatten, fill_eq]
  · intros; exact Subsingleton.elim _ _

theorem rectCutSlabs_serialize (f : PackedSignedClock.Rect.Coord g → Signed) :
    rectCutSlabs ((tally g.shifts, tally g.clocks, tally g.suffix,
        tally (g.prefixes * g.batches * g.labels)),
      (rectSerialize g f).flatten.flatten.flatten) = rectSerialize g f := by
  have slab : ∀ xs ∈ rectSerialize g f, (xs : List (List Flat)).length = g.shifts := by
    intro xs h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show xs ∈ rectSerialize g f from h)
    simp
  have row : ∀ xs ∈ (rectSerialize g f).flatten, (xs : List Flat).length = g.clocks := by
    intro xs h
    obtain ⟨ys, hy, hx⟩ := List.mem_flatten.mp h
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  have chunk : ∀ xs ∈ (rectSerialize g f).flatten.flatten, (xs : Flat).length = g.suffix := by
    intro xs h
    obtain ⟨ys, hy, hx⟩ := List.mem_flatten.mp h
    obtain ⟨zs, hz, hy⟩ := List.mem_flatten.mp hy
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp
  have counts {A : Type} (xs : List (List A)) (w : ℕ)
      (h : ∀ x ∈ xs, (x : List A).length = w) :
      xs.flatten.length = xs.length * w := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]
  have n : (rectSerialize g f).length = g.prefixes * g.batches * g.labels := by simp [rectSerialize, rectN]
  have n₁ : (rectSerialize g f).flatten.length = rectN g * g.shifts := by
    rw [counts _ _ slab, n]; rfl
  have n₂ : (rectSerialize g f).flatten.length = rectN g * g.shifts := n₁
  have nchunk : ((rectSerialize g f).flatten.flatten).length =
      rectN g * g.shifts * g.clocks := by
    have h1 : (rectSerialize g f).flatten.length = rectN g * g.shifts := n₁
    have h2 := counts (rectSerialize g f).flatten g.clocks row
    rw [h1] at h2
    -- h2 : flatten.flatten.length = rectN*shifts*clocks; flatten.flatten of serialize is (serialize.flatten).flatten
    exact h2
  unfold rectCutSlabs
  dsimp only
  simp only [rectMultTally_exact]
  rw [show g.clocks * (g.shifts * (g.prefixes * g.batches * g.labels)) =
        rectN g * g.shifts * g.clocks from by unfold rectN; ring,
    show g.shifts * (g.prefixes * g.batches * g.labels) = rectN g * g.shifts from by
      unfold rectN; ring]
  rw [cutUniform_exact _ _ _ nchunk chunk, cutUniform_exact _ _ _ n₁ row,
    cutUniform_exact _ _ _ n slab]

/-- Rectangular live strip width. -/
def rectLiveStripWidth (g : PackedSignedClock.Rect.Geometry) := g.width * g.suffix

/-- Rectangular padded strip width. -/
def rectPaddedStripWidth (g : PackedSignedClock.Rect.Geometry) :=
  g.paddedWidth * g.suffix

def rectEntryHeader (g : PackedSignedClock.Rect.Geometry) (w : Tally) : RectFlatHeader :=
  (tally g.prefixes, tally (rectLiveStripWidth g),
    tally (rectPaddedStripWidth g - rectLiveStripWidth g),
    w, tally g.shifts, tally g.clocks, tally g.suffix,
    tally (g.prefixes * g.batches * g.labels))

/-- Rectangular flat entry: pad strips, then cut rectangular slabs. -/
def rectFlatEntry (p : RectFlatHeader × Flat) : Slabs Signed :=
  rectCutSlabs ((p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.1, p.1.2.2.2.2.2.2.2),
    (rectPaddedStrips p).flatten)

theorem rectFlatEntry_poly : Poly rectFlatEntry := by
  have dims : Easy (fun p : RectFlatHeader × Flat =>
      (p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.1, p.1.2.2.2.2.2.2.2)) := by
    fun_prop
  exact (dims.poly.pair (rectPaddedStrips_poly.compose Easy.flatten.poly)).compose
    rectCutSlabs_poly

private theorem rectFlatten_uniform {A : Type} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, (x : List A).length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]

/-- **Rectangular flat source**: both selectors over their own radices. -/
structure RectFlatSource where
  g : PackedSignedClock.Rect.Geometry
  shiftsPositive : g.shifts ≠ 0
  clocksPositive : g.clocks ≠ 0
  width : Tally
  coeffWidth : Tally
  a : Signed
  c : Signed
  q : Signed
  L : ZMod g.shifts → Signed
  V : ZMod g.clocks → Signed
  strips : List Flat
  stripCount : strips.length = g.prefixes
  stripWidth : ∀ xs ∈ strips, (xs : Flat).length = rectLiveStripWidth g
  volume : g.paddedWidth ≤ 2 * g.width

instance (p : RectFlatSource) : NeZero p.g.shifts := ⟨p.shiftsPositive⟩
instance (p : RectFlatSource) : NeZero p.g.clocks := ⟨p.clocksPositive⟩

def rectSourcePad (p : RectFlatSource) : Flat :=
  fill (flatZero p.width) (tally (rectPaddedStripWidth p.g - rectLiveStripWidth p.g))

def rectSourcePadded (p : RectFlatSource) : List Flat :=
  p.strips.map (· ++ rectSourcePad p)

theorem rectSourcePadded_width (p : RectFlatSource) (xs : Flat)
    (h : xs ∈ rectSourcePadded p) : xs.length = rectPaddedStripWidth p.g := by
  obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h
  have cover : rectLiveStripWidth p.g ≤ rectPaddedStripWidth p.g :=
    Nat.mul_le_mul_right p.g.suffix p.g.cover
  simp [rectSourcePad, fill_eq, p.stripWidth _ hy, Nat.add_sub_of_le cover]

theorem rectSourcePadded_volume (p : RectFlatSource) :
    (rectSourcePadded p).flatten.length ≤ 2 * p.strips.flatten.length := by
  rw [rectFlatten_uniform _ _ (rectSourcePadded_width p),
    rectFlatten_uniform _ _ p.stripWidth]
  simp only [rectSourcePadded, List.length_map, rectLiveStripWidth,
    rectPaddedStripWidth]
  calc
    _ ≤ p.strips.length * ((2 * p.g.width) * p.g.suffix) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.volume)
    _ = _ := by ring

def rectSourceBank (p : RectFlatSource) : PackedSignedClock.Rect.Bank p.g Signed :=
  ⟨(rectSourcePadded p).flatten.toArray, by
    rw [List.size_toArray, rectFlatten_uniform _ _ (rectSourcePadded_width p)]
    simp [rectSourcePadded, p.stripCount, rectPaddedStripWidth,
      PackedSignedClock.Rect.Geometry.cells, Nat.mul_assoc]⟩

def rectSourceCycle (p : RectFlatSource) : RectCompactCycleInput :=
  ⟨⟨p.g, p.shiftsPositive, p.clocksPositive⟩, p.width, p.coeffWidth, p.a, p.c, p.q,
    p.L, p.V, rectSourceBank p⟩

theorem rectSourceEntry_exact (p : RectFlatSource) :
    rectFlatEntry (rectEntryHeader p.g p.width, p.strips.flatten) =
      (rectCompactCycleTape (rectSourceCycle p)).2.2 := by
  have pad : rectPaddedStrips (rectEntryHeader p.g p.width, p.strips.flatten) =
      rectSourcePadded p := by
    unfold rectPaddedStrips rectEntryHeader rectSourcePadded rectSourcePad
    dsimp only
    rw [cutUniform_exact _ _ _ p.stripCount p.stripWidth]
    rfl
  change rectFlatEntry _ =
    rectSerialize p.g (fun x => (rectSourceBank p).read p.g (x.addr p.g))
  rw [rectFlatEntry, pad]
  have eq : (rectSerialize p.g
        (fun x => (rectSourceBank p).read p.g (x.addr p.g))).flatten.flatten.flatten =
      (rectSourcePadded p).flatten := by
    rw [rect_flat_serialize]
    simp only [PackedSignedClock.Rect.addr_decode]
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact (rectSourceBank p).size_eq.symm.trans List.size_toArray
    · intro j hj hj'
      simp [PackedSignedClock.Rect.Bank.read, rectSourceBank]
  change rectCutSlabs ((tally p.g.shifts, tally p.g.clocks, tally p.g.suffix,
      tally (p.g.prefixes * p.g.batches * p.g.labels)), (rectSourcePadded p).flatten) = _
  rw [← eq, rectCutSlabs_serialize]

/-- Rectangular trim header. -/
def rectTrimHeader (g : PackedSignedClock.Rect.Geometry) : Tally × Tally × Tally :=
  (tally g.prefixes, tally (rectPaddedStripWidth g), tally (rectLiveStripWidth g))

/-- The rectangular flat-source tape. -/
def rectFlatSourceTape (p : RectFlatSource) :=
  ((rectEntryHeader p.g p.width, p.strips.flatten),
    (rectCompactCycleControls (rectSourceCycle p), tally p.g.shifts, rectTrimHeader p.g))

/-- The rectangular flat-source readback. -/
def rectFlatSourceReadback (p : RectFlatSource) :=
  trimFlat (rectTrimHeader p.g, rectCompactReadback (rectSourceCycle p))

/-- One command reads the unpadded stream, runs the rectangular signed
cycle (grade `shifts`), and returns the unpadded stream in the original
strip order. -/
theorem rectFlatSource_bounded : ∃ time room : RectFlatSource → ℕ,
    BoundedTask time room (fun p => send (rectFlatSourceTape p))
      (fun p => send (rectFlatSourceReadback p)) := by
  obtain ⟨_, _, enter⟩ := rectFlatEntry_poly
  obtain ⟨_, _, trim⟩ := trimFlat_poly
  obtain ⟨_, _, run⟩ := rectCompactCycle_readback_bounded
  let mid (p : RectFlatSource) :=
    (rectFlatEntry (rectFlatSourceTape p).1, (rectFlatSourceTape p).2)
  have first := ((BoundedTask.of_time enter).on
    (fun p => (rectFlatSourceTape p).1)).left
    (fun p => send (rectFlatSourceTape p).2)
  have arrange : Easy (fun x : Slabs Signed ×
        (CompactControls × Tally × (Tally × Tally × Tally)) =>
      ((x.2.1, x.2.2.1, x.1), x.2.2.2)) := by fun_prop
  have second := ((BoundedTask.of_time arrange).on mid).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((rectCompactCycleControls (rectSourceCycle p), tally p.g.shifts,
        rectFlatEntry (rectEntryHeader p.g p.width, p.strips.flatten)),
        rectTrimHeader p.g) =
        send (rectCompactCycleTape (rectSourceCycle p), rectTrimHeader p.g)
      rw [rectSourceEntry_exact]; rfl)
  have third := (run.on rectSourceCycle).left (fun p => send (rectTrimHeader p.g))
  have swap := (BoundedTask.of_time (Easy.exchange :
    Easy (Prod.swap : Flat × (Tally × Tally × Tally) → _))).on
    (fun p => (rectCompactReadback (rectSourceCycle p), rectTrimHeader p.g))
  have last := (BoundedTask.of_time trim).on
    (fun p => (rectTrimHeader p.g, rectCompactReadback (rectSourceCycle p)))
  exact ⟨_, _, (((first.compose second).compose third).compose swap).compose last⟩

/-- Rectangular clock controls (parked header + compact controls). -/
abbrev RectClockControls :=
  RectFlatHeader × (CompactControls × Tally × (Tally × Tally × Tally))

def rectClockControls (p : RectFlatSource) : RectClockControls :=
  ((rectFlatSourceTape p).1.1, (rectFlatSourceTape p).2)

/-- Rectangular native rows replacement. -/
def rectWithNativeRows (p : RectFlatSource) (xs : NativeRows)
    (hn : xs.length = p.g.prefixes)
    (hd : ∀ x ∈ xs, (x : List Tally).length = rectLiveStripWidth p.g) :
    RectFlatSource :=
  { p with
    strips := liftRows (p.width, xs)
    stripCount := by simpa [liftRows_eq] using hn
    stripWidth := by
      intro x hx
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp (by simpa only [liftRows_eq] using hx)
      simpa using hd row hr }

theorem rectClockControls_withNativeRows (p : RectFlatSource) (rows : NativeRows)
    (hn : rows.length = p.g.prefixes)
    (hd : ∀ row ∈ rows, (row : List Tally).length = rectLiveStripWidth p.g) :
    rectClockControls (rectWithNativeRows p rows hn hd) = rectClockControls p := rfl
/-- Rectangular pack: lift the flat stream and park rectangular controls. -/
def rectPackClock (p : List Tally × RectClockControls) :=
  ((p.2.1, liftFlat (p.2.1.2.2.2.1, [p.1])), p.2.2)

theorem rectPackClock_poly : Poly rectPackClock := by
  have args : Easy (fun p : List Tally × RectClockControls =>
      (p.2.1.2.2.2.1, [p.1])) := by fun_prop
  have h : Easy (fun p : List Tally × RectClockControls => p.2.1) := by fun_prop
  have c : Easy (fun p : List Tally × RectClockControls => p.2.2) := by fun_prop
  exact (h.poly.pair (args.poly.compose liftFlat_poly)).pair c.poly

theorem rectPackClock_exact (p : RectFlatSource) (rows : NativeRows)
    (hn : rows.length = p.g.prefixes)
    (hd : ∀ r ∈ rows, (r : List Tally).length = rectLiveStripWidth p.g) :
    rectPackClock (rows.flatten, rectClockControls (rectWithNativeRows p rows hn hd)) =
      rectFlatSourceTape (rectWithNativeRows p rows hn hd) := by
  unfold rectPackClock rectClockControls rectFlatSourceTape rectEntryHeader
  dsimp only
  rw [liftFlat_flatten]
  rfl

/-- Rectangular gather entry: the rectangular analogue of
`gatherClock_bounded`, with `u`, `q`, `w` supplied by the caller. -/
theorem rectGatherClock_bounded {I : Type*}
    (w q u : I → ℕ) (intervalRows strips : I → NativeRows) (p : I → RectFlatSource)
    (shape : ∀ i, 0 < u i ∧ 0 < (intervalRows i).length ∧ u i ≤ w i ∧
      w i ≤ q i * u i ∧ q i * u i ≤ 2 * w i ∧
      ∀ row ∈ intervalRows i, (row : List Tally).length = w i)
    (order : ∀ i, (intervalRows i).flatten = (strips i).flatten)
    (hn : ∀ i, (strips i).length = (p i).g.prefixes)
    (hd : ∀ i, ∀ row ∈ strips i, (row : List Tally).length = rectLiveStripWidth (p i).g) :
    let source i := rectWithNativeRows (p i) (strips i) (hn i) (hd i)
    let gather i : Tally × FragmentGatherState Tally :=
      (tally (q i), (((tally (intervalRows i).length, tally (w i)),
        (intervalRows i).flatten), (tally (u i), ([] : Tally)), ([] : List (List Tally))))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (gather i, rectClockControls (source i)))
      (fun i => send (rectFlatSourceReadback (source i))) := by
  intro source gather
  obtain ⟨_, rt⟩ := generatedFragmentGather_roundTrip_bounded (A := Tally)
  have first := rt.on (fun i : I => ⟨(w i, q i, u i, ([] : Tally), intervalRows i), shape i⟩)
  change BoundedTask _ _ (fun i => send (gather i))
    (fun i => send (intervalRows i).flatten) at first
  obtain ⟨_, _, run⟩ := rectFlatSource_bounded
  obtain ⟨_, _, pack⟩ := rectPackClock_poly
  have packRun := ((BoundedTask.of_time pack).on
    (fun i => ((intervalRows i).flatten, rectClockControls (source i)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
        rw [order i, rectPackClock_exact])
  exact ⟨_, _, ((first.left (fun i => send (rectClockControls (source i)))).compose
    packRun).compose (run.on source)⟩


end RectStream

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
