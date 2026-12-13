/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import AdaptiveNativeStrokeAnchor

/-! # Compact Poly wire for the deterministic stroke anchor alternative

Per chapters 03 (§3: reductions / deterministic frame data) and 04 (§1:
trace by construction, no hidden choice) of
`intmult-handoff/completion-proof`, `StrokeAnchor.altOf` is

`((pointsList r).find? (fun i => i.side ≠ ref.side)).getD ref`,

i.e. the first point on the opposite side, or `ref` when none exists.
This file is its tape-level `OAI.Computability.IntegerMultiplication.Code.Poly` counterpart, uniformly for an
arbitrary codec type `X` (in particular `X = Tally`, via the tally
primitives of `AdaptiveNativePolyMul` / `AdaptiveNativePolyAt` /
`AdaptiveNativePolySub` / `AdaptiveTape.NativePrice`): `altWire` on
`(refCoded, codedPoints)` returns the first opposite-side coded point,
defaulting to `refCoded`.

Implementation: one `Carry.trek` fold (the checked primitive behind
`AdaptiveNativePolyMul.polyTally`) whose state is the current best coded
point, initialised to `refCoded`.  The state is replaced by a candidate
exactly while the state is not yet opposite-side and the candidate is;
once an opposite-side point is the state it is never replaced.  Hence
the final state is the first opposite-side entry, or `refCoded`.

Correctness at the anchor: for every `p k (hp : 0 < p) (r : Key k hp)`,
every `ref : Pt r`, and *every* `encode : Lbl p k → X` (any codec `X`),
coding `ref` as `(ref.side, encode ref.lab)` and coding
`StrokeAnchor.pointsList r` pointwise by `(i.side, encode i.lab)` makes
`altWire` return the coding of `StrokeAnchor.altOf r ref`
(`altWire_pointsList`).  All parameters vary; nothing is specialised to
a concrete `m` or `p`.  No downstream or WalshVisit imports, no
`Classical.choose`, no `sorry`/`admit`.
-/

namespace AdaptiveTape.StrokeMinor.AltWireSlim31

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry

variable {X : Type} [Codec X]

theorem ne_bool_iff {a b : Bool} : (a ≠ b) ↔ (a = !b) := by
  cases a <;> cases b <;> simp

/-- Equivalence of two Booleans as a finite map `Bool × Bool → Bool`. -/
def eqBool (q : Bool × Bool) : Bool := decide (q.1 = q.2)

/-- `eqBool` is `Easy`: a finite map on a finite codec type pair. -/
theorem eqBool_easy : Easy eqBool :=
  Easy.finite (X := Bool × Bool) (Y := Bool) (fun q : Bool × Bool => decide (q.1 = q.2))

/-! ## The fold step -/

/-- One selection step on `(ref, current, candidate)`: keep `current`
once it is on the opposite side from `ref`; otherwise take `candidate`
iff it is on the opposite side, else keep `current`. -/
def altStep {X : Type} [Codec X] (q : (Bool × X) × (Bool × X) × (Bool × X)) : Bool × X :=
  bif !(q.2.1.1 = q.1.1) then q.2.1
  else bif !(q.2.2.1 = q.1.1) then q.2.2
  else q.2.1

/-- [`altStep`] is `Poly`: both side tests are compositions of projections
with the finite map [`eqBool`]; the two conditionals are `Poly.choose`. -/
theorem altStep_poly {X : Type} [Codec X] : OAI.Computability.IntegerMultiplication.Code.Poly (altStep (X := X)) := by
  have htestCur : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
      !(q.2.1.1 = q.1.1)) := by
    have hp : Easy (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
        (q.2.1.1, q.1.1)) := by fun_prop
    have hneg : Easy (fun b : Bool => !b) := Easy.finite _
    have hcomp : Easy (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
        !(q.2.1.1 = q.1.1)) := (hp.compose eqBool_easy).compose hneg
    exact hcomp.poly
  have htestCand : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
      !(q.2.2.1 = q.1.1)) := by
    have hp : Easy (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
        (q.2.2.1, q.1.1)) := by fun_prop
    have hneg : Easy (fun b : Bool => !b) := Easy.finite _
    have hcomp : Easy (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
        !(q.2.2.1 = q.1.1)) := (hp.compose eqBool_easy).compose hneg
    exact hcomp.poly
  have hcur : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × (Bool × X) × (Bool × X) => q.2.1) := by
    fun_prop
  have hcand : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × (Bool × X) × (Bool × X) => q.2.2) := by
    fun_prop
  have hinner : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × (Bool × X) × (Bool × X) =>
      bif !(q.2.2.1 = q.1.1) then q.2.2 else q.2.1) :=
    htestCand.choose hcand hcur
  exact htestCur.choose hcur hinner

/-- Size bound for `polyTrek`: the output is either the state or a
candidate, so `size ≤ size state + size candidate + 2`. -/
theorem altStep_size {X : Type} [Codec X] (u : Bool × X) (acc e : Bool × X) :
    size (altStep (u, acc, e)) ≤ size acc + 3 * (size u + size e) := by
  have h1 : size acc ≤ size acc + 3 * (size u + size e) := Nat.le_add_right _ _
  have h2 : size e ≤ size acc + 3 * (size u + size e) := by
    have hpos : 0 < size acc := size_pos acc
    have hposu : 0 < size u := size_pos u
    omega
  by_cases hcur : acc.1 = u.1
  · by_cases hcand : e.1 = u.1
    · have hstep : altStep (u, acc, e) = acc := by
        simp [altStep, hcur, hcand]
      rw [hstep]; exact h1
    · have hstep : altStep (u, acc, e) = e := by
        simp [altStep, hcur, hcand]
      rw [hstep]; exact h2
  · have hstep : altStep (u, acc, e) = acc := by
      simp [altStep, hcur]
    rw [hstep]; exact h1

/-! ## The wire -/

/-- `altWire`: first coded point on the opposite side from the reference,
defaulting to the reference coding.  A `trek` fold seeded with the
reference coding. -/
def altWire {X : Type} [Codec X] (q : (Bool × X) × List (Bool × X)) : Bool × X :=
  trek (altStep (X := X)) (q.2, q.1, q.1)

/-- **`altWire` is `Poly`, uniformly in the codec type `X` and all data**:
a preparation composing `Poly` projections with `polyTrek altStep`. -/
theorem altWire_poly {X : Type} [Codec X] : OAI.Computability.IntegerMultiplication.Code.Poly (altWire (X := X)) := by
  have hprep : OAI.Computability.IntegerMultiplication.Code.Poly (fun q : (Bool × X) × List (Bool × X) =>
      (q.2, q.1, q.1)) := by fun_prop
  have htrek : OAI.Computability.IntegerMultiplication.Code.Poly (trek (altStep (X := X))) :=
    polyTrek (altStep (X := X)) altStep_poly 3 altStep_size
  exact hprep.compose htrek

/-! ## Semantics of the fold -/

theorem trek_altStep {X : Type} [Codec X] (c : List (Bool × X)) (ref cur : Bool × X) :
    trek (altStep (X := X)) (c, ref, cur) =
      if cur.1 ≠ ref.1 then cur
      else ((c.find? fun e => decide (e.1 ≠ ref.1)).getD cur) := by
  induction c generalizing cur with
  | nil =>
    by_cases hcur : cur.1 ≠ ref.1
    · simp [trek, hcur]
    · simp [trek, hcur]
  | cons e c ih =>
    by_cases hcur : cur.1 ≠ ref.1
    · have hstep : altStep (ref, cur, e) = cur := by
        simp [altStep, hcur]
      have htrek : trek altStep (e :: c, ref, cur) =
          trek altStep (c, ref, cur) := by
        simp only [trek, List.foldl_cons, hstep]
      rw [htrek, ih]
      simp [hcur]
    · by_cases he : e.1 ≠ ref.1
      · have hstep : altStep (ref, cur, e) = e := by
          simp [altStep, hcur, he]
        have htrek : trek altStep (e :: c, ref, cur) =
            trek altStep (c, ref, e) := by
          simp only [trek, List.foldl_cons, hstep]
        have hfind : (e :: c).find? (fun e => decide (e.1 ≠ ref.1)) = some e := by
          simp [he]
        rw [htrek, ih]
        simp [hcur, he]
      · have hstep : altStep (ref, cur, e) = cur := by
          simp [altStep, hcur, he]
        have htrek : trek altStep (e :: c, ref, cur) =
            trek altStep (c, ref, cur) := by
          simp only [trek, List.foldl_cons, hstep]
        have hfind : (e :: c).find? (fun e => decide (e.1 ≠ ref.1)) =
            c.find? (fun e => decide (e.1 ≠ ref.1)) := by
          have heq : e.1 = ref.1 := by
            by_cases h : e.1 = ref.1
            · exact h
            · exact absurd h he
          simp [heq]
        rw [htrek, ih, hfind]

/-- **Main semantics**: `altWire` is `List.find?` (first opposite side)
with the reference coding as default. -/
theorem altWire_getD {X : Type} [Codec X] (ref : Bool × X) (c : List (Bool × X)) :
    altWire (X := X) (ref, c) =
      (c.find? fun e => decide (e.1 ≠ ref.1)).getD ref := by
  unfold altWire
  rw [trek_altStep]
  simp

/-! ## Transport to `StrokeAnchor.altOf` -/

section Anchor

open AdaptiveTape.NativeSite.AstraMint.StrokeAnchor
open AdaptiveTape.AstraPivot

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- The coding of a point by an arbitrary label encoding `encode`. -/
def codePt (encode : AdaptiveTape.AstraPivot.Lbl p k → X) (i : Pt r) : Bool × X :=
  (i.side, encode i.lab)

theorem codePt_fst (encode : AdaptiveTape.AstraPivot.Lbl p k → X) (i : Pt r) :
    (codePt encode i).1 = i.side := rfl

/-- The coded points list is the pointwise coding of `pointsList r`. -/
theorem map_pointsList (encode : AdaptiveTape.AstraPivot.Lbl p k → X) :
    (pointsList r).map (codePt encode) =
      (pointsList r).map (fun i => (i.side, encode i.lab)) := rfl

/-- `find?` on the coded list is the coded `find?` on `pointsList r`:
the predicates agree pointwise, so `List.find?_map` transports it. -/
theorem find?_codePt (encode : AdaptiveTape.AstraPivot.Lbl p k → X)
    (ref : Pt r) :
    ((pointsList r).map (codePt encode)).find?
        (fun e => decide (e.1 ≠ (codePt encode ref).1)) =
      ((pointsList r).find?
        (fun i => decide (i.side ≠ ref.side))).map (codePt encode) := by
  rw [List.find?_map]
  rfl

/-- **Main anchor theorem**: with input reference coded by
`(ref.side, encode ref.lab)` and input list
`(pointsList r).map (fun i => (i.side, encode i.lab))`, for *any*
encoding `encode : Lbl p k → X`, `altWire` returns the coding
`(alt.side, encode alt.lab)` of `StrokeAnchor.altOf r ref`. -/
theorem altWire_pointsList (encode : AdaptiveTape.AstraPivot.Lbl p k → X)
    (ref : Pt r) :
    altWire ((codePt encode ref),
        (pointsList r).map (codePt encode)) =
      codePt encode (altOf r ref) := by
  rw [altWire_getD, find?_codePt]
  unfold altOf
  cases hfind : (pointsList r).find? (fun i => decide (i.side ≠ ref.side)) with
  | none => rfl
  | some a => rfl

end Anchor

#print axioms ne_bool_iff
#print axioms eqBool_easy
#print axioms altStep_poly
#print axioms altStep_size
#print axioms altWire_poly
#print axioms trek_altStep
#print axioms altWire_getD
#print axioms codePt_fst
#print axioms find?_codePt
#print axioms altWire_pointsList

end AdaptiveTape.StrokeMinor.AltWireSlim31
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
