/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncident

/-!
# Poly cartesian assembly of nested rectangle keys (`RowKey`)

Per chapters 03-04 of `intmult-handoff/completion-proof`, this file builds,
for arbitrary (varying) anchor tally, letter list, active-assignment list
and inactive-assignment list (nothing hardcoded), the cartesian assembly

`assemble (anchor, letters, act, inact) =
  ((letters.product letters).product (act.product inact)).map
    (fun z => (anchor, z.1.1, z.1.2, z.2.1, z.2.2))`
: `List Incidence.RowKey`,

and proves it `Poly`.  The output order is exactly `List.product` order
(first factor outer) twice, then the tuple map.  Only the assembly is done
here: no assignments or key semantics are redone (`Incidence.RowKey`,
`Incidence.BitKey` are used as given).

The generic `List.product` Poly lemma is implemented via `Poly.push`
(common-data row replication) + `Easy.flatten`, following the chamber
pattern of the checked `Code.Poly` machinery (`AdaptiveNativePolyMul`,
`AdaptiveNativePolyAt`, `AdaptiveNativePolySub`, `AdaptiveNativePrice*`
tally primitives are pulled in transitively through
`AdaptiveNativeStrokeIncident`).  No downstream imports, no new dependence
on other workers.  Namespace `AdaptiveTape.StrokeMinor.InnerProductSlim35`.
-/

namespace AdaptiveTape.StrokeMinor.InnerProductSlim35

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.StrokeMinor

/-- Row replication formulation of `List.product` (first factor outer). -/
def listProd {A B : Type} (q : List A × List B) : List (A × B) :=
  (q.1.map (fun x => q.2.map (Prod.mk x))).flatten

theorem listProd_eq_product {A B : Type} (xs : List A) (ys : List B) :
    listProd (xs, ys) = xs.product ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listProd, List.map_cons, List.flatten_cons, ih, List.product_cons]
    rfl

/-- **`List.product` is `Poly`** (generic, via `Poly.push` rows + flatten).
Dummy values `da db` only discharge the inhabitedness side-goals of
`Poly.push`; they do not occur in the computed function. -/
theorem product_poly {A B : Type} [Codec A] [Codec B] (da : A) (db : B) :
    Poly (fun q : List A × List B => q.1.product q.2) := by
  have hrow : Poly (fun p : List B × A => p.1.map (fun y => (p.2, y))) := by
    have hpush : Poly (polyPush (fun p : A × B => (p.1, p.2))) :=
      Poly.push da db (by fun_prop)
    have heq : (fun p : List B × A => p.1.map (fun y => (p.2, y))) =
        fun p : List B × A => polyPush (fun p : A × B => (p.1, p.2)) (p.2, p.1) := by
      funext p
      simp [polyPush]
    rw [heq]
    have hswap : Poly (fun p : List B × A => ((p.2, p.1) : A × List B)) := by fun_prop
    exact hswap.compose hpush
  have hpushrow : Poly (polyPush (fun p : List B × A => p.1.map (fun y => (p.2, y)))) :=
    Poly.push ([] : List B) da hrow
  have hchamber : Poly (fun q : List A × List B =>
      q.1.map (fun x => q.2.map (fun y => (x, y)))) := by
    have heq : (fun q : List A × List B => q.1.map (fun x => q.2.map (fun y => (x, y)))) =
        fun q : List A × List B =>
          polyPush (fun p : List B × A => p.1.map (fun y => (p.2, y))) (q.2, q.1) := by
      funext q
      simp [polyPush]
    rw [heq]
    have hprep : Poly (fun q : List A × List B =>
        ((q.2, q.1) : List B × List A)) := by fun_prop
    exact hprep.compose hpushrow
  have hprod : Poly (listProd (A := A) (B := B)) := by
    unfold listProd
    exact hchamber.compose Easy.flatten.poly
  have heq : (fun q : List A × List B => q.1.product q.2) = listProd := by
    funext q
    exact (listProd_eq_product q.1 q.2).symm
  rw [heq]
  exact hprod

/-- Assembly input: tally anchor, list of letters (`List Bool`s), list of
active assignments (`Tally × Incidence.BitKey`), list of inactive
assignments (`Tally × List Bool`). -/
abbrev Input := Tally × List (List Bool) × List (List (Tally × Incidence.BitKey)) ×
  List (List (Tally × List Bool))

/-- The assembled nested rectangle keys, in exactly
`((letters.product letters).product (act.product inact)).map
  (fun z => (anchor, z.1.1, z.1.2, z.2.1, z.2.2))` order. -/
def assemble (q : Input) : List Incidence.RowKey :=
  ((q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)).map
    (fun z => (q.1, z.1.1, z.1.2, z.2.1, z.2.2))

theorem assemble_eq (q : Input) :
    assemble q =
      ((q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)).map
        (fun z => (q.1, z.1.1, z.1.2, z.2.1, z.2.2)) :=
  rfl

/-- Length of the assembly: product of the four list lengths. -/
theorem assemble_length (q : Input) :
    (assemble q).length =
      q.2.1.length * q.2.1.length * (q.2.2.1.length * q.2.2.2.length) := by
  have h1 : ((q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)).length =
      ((q.2.1.product q.2.1).length) * ((q.2.2.1.product q.2.2.2).length) :=
    List.length_product _ _
  have h2 : (q.2.1.product q.2.1).length = q.2.1.length * q.2.1.length :=
    List.length_product _ _
  have h3 : (q.2.2.1.product q.2.2.2).length = q.2.2.1.length * q.2.2.2.length :=
    List.length_product _ _
  simp only [assemble, List.length_map]
  rw [h1, h2, h3]

/-- Membership in the assembly, in the exact tuple form. -/
theorem mem_assemble {q : Input} {y : Incidence.RowKey} :
    y ∈ assemble q ↔
      ∃ (l₁ l₂ : List Bool) (a : List (Tally × Incidence.BitKey))
          (i : List (Tally × List Bool)),
        l₁ ∈ q.2.1 ∧ l₂ ∈ q.2.1 ∧ a ∈ q.2.2.1 ∧ i ∈ q.2.2.2 ∧
        y = (q.1, l₁, l₂, a, i) := by
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := List.mem_map.mp hy
    obtain ⟨⟨l₁, l₂⟩, a, i⟩ := w
    have h1 := List.mem_product.mp hw
    have h2 := List.mem_product.mp h1.1
    have h3 := List.mem_product.mp h1.2
    exact ⟨l₁, l₂, a, i, h2.1, h2.2, h3.1, h3.2, hwy.symm⟩
  · rintro ⟨l₁, l₂, a, i, hl₁, hl₂, ha, hi, rfl⟩
    apply List.mem_map.mpr
    exact ⟨((l₁, l₂), (a, i)),
      List.mem_product.mpr ⟨List.mem_product.mpr ⟨hl₁, hl₂⟩,
        List.mem_product.mpr ⟨ha, hi⟩⟩, rfl⟩

/-- One assembled entry: `(anchor, ((l₁,l₂),(a,i))) ↦ (anchor,l₁,l₂,a,i)`. -/
def entry (w : Tally × ((List Bool × List Bool) ×
    (List (Tally × Incidence.BitKey) × List (Tally × List Bool)))) :
    Incidence.RowKey :=
  (w.1, w.2.1.1, w.2.1.2, w.2.2.1, w.2.2.2)

theorem entry_poly : Poly entry := by
  unfold entry
  fun_prop

/-- **`assemble` is `Poly`**, uniformly in anchor, letters, active and
inactive assignments.  Assembled by `Poly.push` (entry map with common
data the anchor) over the generic `Poly` cartesian product. -/
theorem assemble_poly : Poly assemble := by
  -- letters.product letters
  have hLetters : Poly (fun q : Input => q.2.1.product q.2.1) := by
    have hpair : Poly (fun q : Input =>
        ((q.2.1, q.2.1) : List (List Bool) × List (List Bool))) := by fun_prop
    exact hpair.compose (product_poly ([] : List Bool) ([] : List Bool))
  -- act.product inact
  have hActInact : Poly (fun q : Input => q.2.2.1.product q.2.2.2) := by
    have hpair : Poly (fun q : Input =>
        ((q.2.2.1, q.2.2.2) :
          List (List (Tally × Incidence.BitKey)) × List (List (Tally × List Bool)))) := by fun_prop
    exact hpair.compose (product_poly
      ([] : List (Tally × Incidence.BitKey)) ([] : List (Tally × List Bool)))
  -- (letters.product letters).product (act.product inact)
  have hCombined : Poly (fun q : Input =>
      (q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)) := by
    have hpair : Poly (fun q : Input =>
        ((q.2.1.product q.2.1, q.2.2.1.product q.2.2.2) :
          List (List Bool × List Bool) ×
            List (List (Tally × Incidence.BitKey) × List (Tally × List Bool)))) :=
      hLetters.pair hActInact
    exact hpair.compose (product_poly
      (([] : List Bool), ([] : List Bool))
      (([] : List (Tally × Incidence.BitKey)), ([] : List (Tally × List Bool))))
  -- prep: (anchor, combined list)
  have hprep : Poly (fun q : Input =>
      ((q.1, (q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)) :
        Tally × List ((List Bool × List Bool) ×
          (List (Tally × Incidence.BitKey) × List (Tally × List Bool))))) := by
    have hAnchor : Poly (fun q : Input => q.1) := by fun_prop
    exact hAnchor.pair hCombined
  -- entry map over the combined list, common data = anchor, via Poly.push
  have hpush : Poly (polyPush entry) :=
    Poly.push ([] : Tally)
      ((([] : List Bool), ([] : List Bool)),
        (([] : List (Tally × Incidence.BitKey)), ([] : List (Tally × List Bool)))) entry_poly
  have heq : assemble = fun q : Input => polyPush entry
      ((q.1, (q.2.1.product q.2.1).product (q.2.2.1.product q.2.2.2)) :
        Tally × List ((List Bool × List Bool) ×
          (List (Tally × Incidence.BitKey) × List (Tally × List Bool)))) := by
    funext q
    simp [assemble, polyPush, entry]
  rw [heq]
  exact hprep.compose hpush

#print axioms listProd_eq_product
#print axioms product_poly
#print axioms assemble_eq
#print axioms assemble_length
#print axioms mem_assemble
#print axioms entry_poly
#print axioms assemble_poly

end AdaptiveTape.StrokeMinor.InnerProductSlim35
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
