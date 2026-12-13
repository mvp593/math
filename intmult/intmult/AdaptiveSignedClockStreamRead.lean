/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockStreamTick
import Mathlib.Data.List.OfFn

namespace AdaptiveTape.PackedSignedClock.Stream

set_option maxHeartbeats 700000

variable (g : Geometry) [NeZero g.side]

private theorem pred_val {n : ℕ} [NeZero n] (i : ZMod n) :
    (i - 1).val = (i.val + (n - 1)) % n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_one]; rfl

private theorem predecessor_fn {B : Type*} (f : ZMod g.side → B) :
    predecessor (List.ofFn fun i : Fin g.side => f (i.val : ZMod g.side)) =
      List.ofFn (fun i : Fin g.side => f ((i.val : ZMod g.side) - 1)) := by
  rw [predecessor_eq_rotate]
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
    congr 1
    rw [← ZMod.natCast_zmod_val ((k : ZMod g.side) - 1), pred_val, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show k < g.side by simpa using hk')]

private def N := g.prefixes * g.batches * g.labels

private def coord (u : Fin (N g)) (i j : ZMod g.side) (t : Fin g.suffix) : Coord g :=
  let (v, label) := finProdFinEquiv.symm u
  let (pre, batch) := finProdFinEquiv.symm v
  ⟨pre, batch, label, i, j, t⟩

/-- Serialize the canonical clock rows of an existing packed bank. This
is the input representation, not a routing pass. -/
def serialize (f : Coord g → Signed) : Slabs Signed :=
  List.ofFn fun u : Fin (N g) => List.ofFn fun i : Fin g.side =>
    List.ofFn fun j : Fin g.side => List.ofFn fun t => f (coord g u i.val j.val t)

theorem left_serialize (f : Coord g → Signed) :
    leftPass (serialize g f) = serialize g (fun x => f {x with i := x.i - 1}) := by
  simp only [leftPass, serialize, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext u
  exact predecessor_fn g (fun i => List.ofFn fun j : Fin g.side =>
    List.ofFn fun t => f (coord g u i j.val t))

theorem right_serialize (f : Coord g → Signed) :
    rightPass (serialize g f) = serialize g (fun x => f {x with j := x.j - 1}) := by
  simp only [rightPass, serialize, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext u
  apply congrArg List.ofFn
  funext i
  exact predecessor_fn g (fun j => List.ofFn fun t => f (coord g u i.val j t))

private theorem product {m n : ℕ} {B : Type*} (F : Fin (m * n) → B) :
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

theorem flat_serialize (f : Coord g → Signed) :
    (serialize g f).flatten.flatten.flatten = List.ofFn (fun k => f (decode g k)) := by
  have dims : g.cells = ((N g * g.side) * g.side) * g.suffix := by
    unfold Geometry.cells Geometry.paddedWidth N
    ring
  let d (k : Fin (((N g * g.side) * g.side) * g.suffix)) : Coord g :=
    let (w, t) := finProdFinEquiv.symm k
    let (v, j) := finProdFinEquiv.symm w
    let (u, i) := finProdFinEquiv.symm v
    coord g u i.val j.val t
  have eq (k : Fin (((N g * g.side) * g.side) * g.suffix)) :
      (d k).addr g = k.cast dims.symm := by
    let e := finProdFinEquiv (m := (N g * g.side) * g.side) (n := g.suffix)
    obtain ⟨⟨w, t⟩, rfl⟩ := e.surjective k
    obtain ⟨⟨v, j⟩, rfl⟩ := (finProdFinEquiv (m := N g * g.side) (n := g.side)).surjective w
    obtain ⟨⟨u, i⟩, rfl⟩ := (finProdFinEquiv (m := N g) (n := g.side)).surjective v
    obtain ⟨⟨z, label⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes * g.batches) (n := g.labels)).surjective u
    obtain ⟨⟨pre, batch⟩, rfl⟩ := (finProdFinEquiv (m := g.prefixes) (n := g.batches)).surjective z
    apply Fin.ext
    simp only [d, e, Equiv.symm_apply_apply, coord, Coord.addr, Fin.val_cast,
      ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    change _ = t.val + g.suffix * (j.val + g.side * (i.val + g.side *
      (label.val + g.labels * (batch.val + g.batches * pre.val))))
    unfold fragmentAddress Geometry.paddedWidth
    ring
  have dec (k : Fin (((N g * g.side) * g.side) * g.suffix)) : d k = decode g (k.cast dims.symm) := by
    rw [← eq, decode_addr]
  have flat : (serialize g f).flatten.flatten.flatten = List.ofFn (fun k => f (d k)) := by
    rw [← product (fun k => f (d k))]
    unfold serialize
    congr 1
    rw [← product (fun w : Fin ((N g * g.side) * g.side) =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (w, t)))))]
    congr 1
    rw [← product (fun v : Fin (N g * g.side) => List.ofFn (fun j : Fin g.side =>
      List.ofFn (fun t : Fin g.suffix => f (d (finProdFinEquiv (finProdFinEquiv (v, j), t))))))]
    simp only [d, Equiv.symm_apply_apply]
  rw [flat]
  apply List.ext_getElem
  · simp [dims]
  · intro k hk hk'
    simp only [List.getElem_ofFn, dec]
    rfl

open OAI.Computability.IntegerMultiplication Code

def wire (input : Bank g Signed) (header : Coord g → Header) : Wire :=
  (List.ofFn (fun k => header (decode g k)), serialize g (fun x => input.read g (x.addr g)))

def atCell (input : Bank g Signed) (header : Coord g → Header) (x : Coord g) : Cell :=
  (header x, input.read g (({x with i := x.i - 1} : Coord g).addr g),
    input.read g (({x with j := x.j - 1} : Coord g).addr g))

theorem cells_wire (input : Bank g Signed) (header : Coord g → Header) :
    cells (wire g input header) = List.ofFn (fun k => atCell g input header (decode g k)) := by
  simp only [cells, wire, lands, falls, left_serialize, right_serialize, flat_serialize]
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [atCell]

/-- Exact arithmetic readback against the packed clock with signed integer
records and scalar endomorphisms. Each header holds the two effective weights;
no incoming data values are supplied by the header. -/
theorem tick_read (input : Bank g Signed) (header : Coord g → Header)
    (q a c : ℤ) (L V : ZMod g.side → ℤ) (x : Coord g)
    (hw₁ : signedMagnitudeValue (header x).2.1 = a * L (x.i - 1))
    (hw₂ : signedMagnitudeValue (header x).2.2 = (c * q ^ x.i.val) * V (x.j - 1))
    (fit₁ : Fits (firstArgs (atCell g input header x)))
    (fit₂ : Fits (secondArgs (atCell g input header x))) :
    ∃ h : (x.addr g).val < (tick (wire g input header)).length,
      signedMagnitudeValue ((tick (wire g input header))[(x.addr g).val]'h) =
        (PackedSignedClock.tick g q a c (fun i => L i • LinearMap.id)
          (fun j => V j • LinearMap.id)
          (emit g (fun k => signedMagnitudeValue (input.read g k)))).read g (x.addr g) := by
  have hlen : (tick (wire g input header)).length = g.cells := by
    simp [tick, cells_wire]
  refine ⟨hlen.symm ▸ (x.addr g).isLt, ?_⟩
  simp only [tick, List.getElem_map, cells_wire, List.getElem_ofFn]
  change signedMagnitudeValue (compute (atCell g input header (decode g (x.addr g)))) = _
  rw [decode_addr]
  rw [compute_value _ fit₁ fit₂, PackedSignedClock.tick_read]
  simp only [atCell, hw₁, hw₂, signedClockTick_apply, LinearMap.smul_apply,
    LinearMap.id_apply, rows, read_emit, smul_eq_mul]
  ring

#print axioms cells_wire
#print axioms tick_read

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
