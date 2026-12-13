/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockLiveCycleBudget
import OAI.Computability.IntegerMultiplication.Code.Pace

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

abbrev CommonControls := Tally × Tally × Signed × Signed × Signed
/-- Widths and scalars, suffix length, number of outer slabs, and the two
axis tables. The tape carries each axis table once. -/
abbrev CompactControls := CommonControls × Tally × Tally × List Signed × List Signed
abbrev LeftControl := Tally × Signed

def makeRaw (p : (CommonControls × LeftControl) × Signed) : RawHeader :=
  (p.1.1.1, p.1.1.2.1, p.1.2.1, p.1.1.2.2.1, p.1.2.2,
    p.1.1.2.2.2.1, p.2, p.1.1.2.2.2.2)

def cartesianControls (p : (CommonControls × List Signed) × List LeftControl) : List RawHeader :=
  (p.2.map fun z => p.1.2.map fun r => makeRaw ((p.1.1, z), r)).flatten

def repeatList {A : Type} (p : List A × Tally) : List A := (fill p.1 p.2).flatten

theorem repeatList_poly {A : Type} [Codec A] : Poly (repeatList (A := A)) := by
  have g : Poly (fun p : List A × Tally => fill p.1 p.2) :=
    Poly.push ([] : List A) () Easy.fst.poly
  exact g.compose Easy.flatten.poly

theorem cartesianControls_poly : Poly cartesianControls := by
  have prep : Easy (fun p : (CommonControls × List Signed) × LeftControl =>
      (((p.1.1, p.2) : CommonControls × LeftControl), p.1.2)) := by fun_prop
  have raw : Easy makeRaw := by unfold makeRaw; fun_prop
  have rowMap : Poly (polyPush makeRaw) := Poly.push (default : CommonControls × LeftControl) ((false, []) : Signed) raw.poly
  have row := prep.poly.compose rowMap
  have rows := Poly.push (default : CommonControls × List Signed) (default : LeftControl) row
  exact rows.compose Easy.flatten.poly

def compactAfterZip (p : CompactControls × List LeftControl) : List RawHeader :=
  repeatList ((cartesianControls ((p.1.1, predecessor p.1.2.2.2.2), p.2)).flatMap
    (fun row => fill row p.1.2.1), p.1.2.2.1)

theorem compactAfterZip_poly : Poly compactAfterZip := by
  let P := CompactControls × List LeftControl
  have common : Easy (fun p : P => p.1.1) := by fun_prop
  have edge : Easy (fun p : P => p.1.2.2.2.2) := by fun_prop
  have car : Poly (fun p : P => cartesianControls ((p.1.1, predecessor p.1.2.2.2.2), p.2)) :=
    ((common.pair (edge.compose predecessor_easy)).pair Easy.snd).poly.compose cartesianControls_poly
  have sfx : Easy (fun p : P => p.1.2.1) := by fun_prop
  have outer : Easy (fun p : P => p.1.2.2.1) := by fun_prop
  have fillPoly : Poly (fun p : Tally × RawHeader => (fill p.2 p.1 : List RawHeader)) :=
    Easy.exchange.poly.compose (Poly.push (default : RawHeader) () Easy.fst.poly)
  have push : Poly (polyPush (fun p : Tally × RawHeader => fill p.2 p.1)) :=
    Poly.push ([] : Tally) (default : RawHeader) fillPoly
  have spread := ((sfx.poly.pair car).compose push).compose Easy.flatten.poly
  exact (spread.pair outer.poly).compose repeatList_poly

def ordinals (xs : List Signed) := fragmentOffsets (ruler xs) [()]
def leftControls (xs : List Signed) : List LeftControl := (ordinals xs).zip (predecessor xs)
def compactExpand (p : CompactControls) := compactAfterZip (p, leftControls p.2.2.2.1)

private theorem ordinals_length (xs : List Signed) : (ordinals xs).length = xs.length := by
  have h := congrArg List.length (fragmentOffsets_lengths (ruler xs) [()])
  simpa [ordinals, ruler_length] using h

private theorem predecessor_length (xs : List Signed) : (predecessor xs).length = xs.length := by
  simp [predecessor_eq_rotate]

/-- Expand from a single pair of axis tables. Only the generated controls
are traversed; slab storage is not read by this command. -/
theorem compactExpand_bounded : ∃ (t s : CompactControls → ℕ), BoundedTask t s send
    (fun p => send (compactExpand p)) := by
  let L (p : CompactControls) := p.2.2.2.1
  let stage (p : CompactControls) := (ordinals (L p), predecessor (L p))
  let args (p : CompactControls) : Tally × Tally := (ruler (L p), [()])
  have l : Easy L := by unfold L; fun_prop
  have aa : Easy args := (Easy.ruler l).pair (Easy.const [()])
  have prep : Easy (fun p : CompactControls => (args p, (predecessor (L p), p))) :=
    aa.pair ((l.compose predecessor_easy).pair Easy.identity)
  have prepTask := BoundedTask.of_time prep
  have ord := (fragmentOffsets_bounded.on args).left (fun p => send (predecessor (L p), p))
  let zipped (p : CompactControls) : {p : List Tally × List Signed // p.1.length = p.2.length} :=
    ⟨stage p, (ordinals_length _).trans (predecessor_length _).symm⟩
  have rearrange : Easy (fun p : List Tally × List Signed × CompactControls => ((p.1,p.2.1),p.2.2)) := by fun_prop
  have ra := (BoundedTask.of_time rearrange).on (fun p : CompactControls => (ordinals (L p), predecessor (L p), p))
  have zip := (BoundedTask.of_time (zip_spec.on zipped)).left (fun p => send p)
  have swap := (BoundedTask.of_time (Easy.exchange : Easy (Prod.swap : List LeftControl × CompactControls → _))).on
    (fun p : CompactControls => (leftControls (L p), p))
  obtain ⟨t, _, after⟩ := compactAfterZip_poly
  have afterTask := (BoundedTask.of_time after).on (fun p : CompactControls => (p, leftControls (L p)))
  exact ⟨_, _, (((((prepTask.compose ord).compose ra).compose zip).compose swap).compose afterTask)⟩


variable (g : Geometry) [NeZero g.side]

def compactEncode (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed) : CompactControls :=
  ((width, coeffWidth, a, c, q), tally g.suffix, tally (g.prefixes * g.batches * g.labels),
    List.ofFn (fun i : Fin g.side => L i.val), List.ofFn (fun j : Fin g.side => V j.val))

private theorem replicate_ofFn {A : Type} (n : ℕ) (a : A) : List.replicate n a = List.ofFn (fun _ : Fin n => a) := by
  apply List.ext_getElem <;> simp

open private predecessor_fn N coord product from AdaptiveSignedClockStreamRead

private def shape {A : Type} (f : Coord g → A) :=
  List.ofFn fun u : Fin (N g) => List.ofFn fun i : Fin g.side =>
    List.ofFn fun j : Fin g.side => List.ofFn fun t : Fin g.suffix => f (coord g u i.val j.val t)

private theorem flatShape {A : Type} (f : Coord g → A) :
    (shape g f).flatten.flatten.flatten = List.ofFn (fun k => f (decode g k)) := by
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
  have flat : (shape g f).flatten.flatten.flatten = List.ofFn (fun k => f (d k)) := by
    rw [← product (fun k => f (d k))]
    unfold shape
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

theorem compactExpand_exact (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed) :
    compactExpand (compactEncode g width coeffWidth a c q L V) =
      List.ofFn (fun k => control g width coeffWidth a c q L V (decode g k)) := by
  have ord : ordinals (List.ofFn (fun i : Fin g.side => L i.val)) =
      List.ofFn (fun i : Fin g.side => tally i.val) := by
    have h := fragmentOffsets_lengths (ruler (List.ofFn (fun i : Fin g.side => L i.val))) [()]
    have hm : (ordinals (List.ofFn (fun i : Fin g.side => L i.val))).map List.length = List.range g.side := by
      simpa [ordinals, ruler_length] using h
    have he : (List.ofFn (fun i : Fin g.side => tally i.val)).map List.length = List.range g.side := by
      apply List.ext_getElem <;> simp
    apply List.ext_getElem
    · simpa using congrArg List.length (hm.trans he.symm)
    · intro i hi hi'
      have hv := congrArg (fun l : List ℕ => l[i]?) (hm.trans he.symm)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
        Option.some.injEq] at hv
      apply List.ext_getElem (by simpa only [List.getElem_map, List.getElem_ofFn] using hv)
      intros; exact Subsingleton.elim _ _
  have left : leftControls (List.ofFn (fun i : Fin g.side => L i.val)) =
      List.ofFn (fun i : Fin g.side => (tally i.val, L ((i.val : ZMod g.side) - 1))) := by
    unfold leftControls
    rw [ord, predecessor_fn g L]
    apply List.ext_getElem <;> simp
  rw [← flatShape g]
  unfold compactExpand compactAfterZip compactEncode cartesianControls repeatList shape
  simp only [left, predecessor_fn g V, List.map_ofFn, Function.comp_def, makeRaw, fill,
    List.flatMap_def, List.map_flatten, List.map_const', tally_length, replicate_ofFn, control]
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
  simp [coord, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, tally]

abbrev CompactCycleInput := (g : {g : Geometry // g.side ≠ 0}) ×
  Tally × Tally × Signed × Signed × Signed ×
  (ZMod g.val.side → Signed) × (ZMod g.val.side → Signed) × Bank g.val Signed

def compactCycleObject (p : CompactCycleInput) : CycleInput :=
  letI : NeZero p.1.val.side := ⟨p.1.property⟩
  ⟨p.1.val, p.1.property, control p.1.val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩

def compactCycleControls (p : CompactCycleInput) : CompactControls :=
  letI : NeZero p.1.val.side := ⟨p.1.property⟩
  compactEncode p.1.val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1

def compactCycleTape (p : CompactCycleInput) :=
  let obj := compactCycleObject p
  (compactCycleControls p, (tally obj.g.side, (cycleState obj 0).2))

def compactBoundary (p : CompactCycleInput) :=
  let obj := compactCycleObject p
  (compactExpand (compactCycleControls p), (tally obj.g.side, (cycleState obj 0).2))

/-- Uniform full run from compact axis tables, unary live dimensions and
initial slabs. No effective weights, raw per-cell controls or intermediate
payload banks enter the command. The geometry controls are expanded once;
effective weights are generated anew at every tick. -/
theorem compactCycle_bounded : ∃ t s : CompactControls → ℕ,
    BoundedTask (fun p => t (compactCycleControls p) + size (compactBoundary p) + cycleWork (compactCycleObject p))
      (fun p => max (s (compactCycleControls p) + size (compactCycleTape p).2)
        (max (size (compactBoundary p) + size (compactBoundary p)) (cycleRoom (compactCycleObject p))))
      (fun p => send (compactCycleTape p))
      (fun p => send ((cycleState (compactCycleObject p) (compactCycleObject p).g.side))) := by
  obtain ⟨t, s, expand⟩ := compactExpand_bounded
  let obj := compactCycleObject
  have make := (expand.on compactCycleControls).left (fun p => send (compactCycleTape p).2)
  have arrange : Easy (fun p : List RawHeader × Tally × Slabs Signed => (p.2.1, p.1, p.2.2)) := by fun_prop
  have layout := (BoundedTask.of_time arrange).on compactBoundary
  have ea (p : CompactCycleInput) : (compactBoundary p).1 = (cycleState (obj p) 0).1 := by
    let : NeZero p.1.val.side := ⟨p.1.property⟩
    exact compactExpand_exact p.1.val _ _ _ _ _ _ _
  have rewire := layout.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((compactBoundary p).2.1, (compactBoundary p).1, (compactBoundary p).2.2) =
        send (tally (obj p).g.side, cycleState (obj p) 0)
      rw [ea]; rfl)
  refine ⟨t, s, ?_⟩
  exact ((make.compose rewire).compose (liveCycle_bounded.on obj)).conform
    (fun _ => rfl) (fun p => by simp only [max_assoc]; rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms repeatList_poly
#print axioms cartesianControls_poly
#print axioms compactAfterZip_poly
#print axioms compactExpand_bounded
#print axioms compactExpand_exact
#print axioms compactCycle_bounded

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
