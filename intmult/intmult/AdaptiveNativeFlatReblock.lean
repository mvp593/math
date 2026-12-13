/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativeTileSizes NativeTileStock
noncomputable section

/-- The completed run of a flat action is good for its own shape.
This is the `runStages_good` invariant transported to `Action.out`. -/
theorem Action.out_good (a : Action) :
    Good a.i (runStages (fun f x => step (f, x)) a.fs a.start) :=
  runStages_good a.i a.fs a.start a.valid a.good

theorem Action.out_length (a : Action) :
    a.out.length = a.i.P * a.i.b * a.i.S :=
  a.out_good.hd

theorem Action.out_bound (a : Action) :
    ∀ r ∈ a.out, RecordBound a.i.k a.i.w r :=
  a.out_good.hdst

theorem Action.out_full (a : Action) :
    ∀ r ∈ a.out, r.length = a.i.k :=
  a.out_good.full

/-- Reblock arbitrary flat records satisfying the `i`-side invariants
into an `Action` of shape `j`, assuming the same volume `P*b*S`
and the same `k, w`.  No tape claims are made. -/
def Action.reblockFlat (a : Action) {j : Shape}
    (hvol : a.i.P * a.i.b * a.i.S = j.P * j.b * j.S)
    (hk : j.k = a.i.k) (hw : j.w = a.i.w) (hpos : 0 < j.P)
    (p : Word) (hp : p.length ≤ j.w)
    (fs : List Factor) (valid : ∀ f ∈ fs, legal j f)
    (src : List (List Word))
    (hlen : src.length = a.i.P * a.i.b * a.i.S)
    (hbound : ∀ r ∈ src, RecordBound a.i.k a.i.w r)
    (hfull : ∀ r ∈ src, r.length = a.i.k) : Action where
  i := j
  prefix_pos := hpos
  p := p
  hp := hp
  fs := fs
  valid := valid
  src := src
  len := by rw [← hvol]; exact hlen
  bound := by intro r hr; rw [hk, hw]; exact hbound r hr
  full := by intro r hr; rw [hk]; exact hfull r hr

/-- The next action after a completed action `a`: shape `j`, fresh
prefix/factors legal for `j`, and flat source records exactly `a.out`.
The required source invariants for `j` are obtained from
`runStages_good` (via `out_length/out_bound/out_full`) and transported
along the volume/`k`/`w` equalities. -/
def Action.reblock (a : Action) {j : Shape}
    (hvol : a.i.P * a.i.b * a.i.S = j.P * j.b * j.S)
    (hk : j.k = a.i.k) (hw : j.w = a.i.w) (hpos : 0 < j.P)
    (p : Word) (hp : p.length ≤ j.w)
    (fs : List Factor) (valid : ∀ f ∈ fs, legal j f) : Action :=
  a.reblockFlat hvol hk hw hpos p hp fs valid a.out
    a.out_length a.out_bound a.out_full

theorem Action.reblock_src (a : Action) {j : Shape}
    (hvol : a.i.P * a.i.b * a.i.S = j.P * j.b * j.S)
    (hk : j.k = a.i.k) (hw : j.w = a.i.w) (hpos : 0 < j.P)
    (p : Word) (hp : p.length ≤ j.w)
    (fs : List Factor) (valid : ∀ f ∈ fs, legal j f) :
    (a.reblock hvol hk hw hpos p hp fs valid).src = a.out := rfl

/-- Exact wire equation for a reblocked action: its wire is the new
factors and prefix together with the previous action's output records.
This is the identity needed to chain two actions. -/
theorem Action.reblock_wire (a : Action) {j : Shape}
    (hvol : a.i.P * a.i.b * a.i.S = j.P * j.b * j.S)
    (hk : j.k = a.i.k) (hw : j.w = a.i.w) (hpos : 0 < j.P)
    (p : Word) (hp : p.length ≤ j.w)
    (fs : List Factor) (valid : ∀ f ∈ fs, legal j f) :
    (a.reblock hvol hk hw hpos p hp fs valid).wire =
      (fs, (p, ((tally j.P, tally j.b, tally j.S), a.out))) := rfl

theorem Action.reblock_stock_val (a : Action) {j : Shape}
    (hvol : a.i.P * a.i.b * a.i.S = j.P * j.b * j.S)
    (hk : j.k = a.i.k) (hw : j.w = a.i.w) (hpos : 0 < j.P)
    (p : Word) (hp : p.length ≤ j.w)
    (fs : List Factor) (valid : ∀ f ∈ fs, legal j f) :
    (a.reblock hvol hk hw hpos p hp fs valid).stock.val =
      ((tally j.P, tally j.b, tally j.S), a.out) := rfl

/-- Chaining two reblocks: the second action's source is exactly the
first action's output, and its wire exposes that output exactly. -/
theorem Action.reblock_chain_wire (a : Action) {j₁ j₂ : Shape}
    (hvol₁ : a.i.P * a.i.b * a.i.S = j₁.P * j₁.b * j₁.S)
    (hk₁ : j₁.k = a.i.k) (hw₁ : j₁.w = a.i.w) (hpos₁ : 0 < j₁.P)
    (p₁ : Word) (hp₁ : p₁.length ≤ j₁.w)
    (fs₁ : List Factor) (valid₁ : ∀ f ∈ fs₁, legal j₁ f)
    (hvol₂ : j₁.P * j₁.b * j₁.S = j₂.P * j₂.b * j₂.S)
    (hk₂ : j₂.k = j₁.k) (hw₂ : j₂.w = j₁.w) (hpos₂ : 0 < j₂.P)
    (p₂ : Word) (hp₂ : p₂.length ≤ j₂.w)
    (fs₂ : List Factor) (valid₂ : ∀ f ∈ fs₂, legal j₂ f) :
    ((a.reblock hvol₁ hk₁ hw₁ hpos₁ p₁ hp₁ fs₁ valid₁).reblock
        hvol₂ hk₂ hw₂ hpos₂ p₂ hp₂ fs₂ valid₂).src
      = (a.reblock hvol₁ hk₁ hw₁ hpos₁ p₁ hp₁ fs₁ valid₁).out ∧
    ((a.reblock hvol₁ hk₁ hw₁ hpos₁ p₁ hp₁ fs₁ valid₁).reblock
        hvol₂ hk₂ hw₂ hpos₂ p₂ hp₂ fs₂ valid₂).wire
      = (fs₂, (p₂, ((tally j₂.P, tally j₂.b, tally j₂.S),
          (a.reblock hvol₁ hk₁ hw₁ hpos₁ p₁ hp₁ fs₁ valid₁).out))) :=
  ⟨rfl, rfl⟩

#print axioms Action.out_good
#print axioms Action.reblock
#print axioms Action.reblock_wire
#print axioms Action.reblock_chain_wire

end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
