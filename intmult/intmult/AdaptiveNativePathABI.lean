/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatRun
import AdaptiveNativeFlatReblock

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section

abbrev Buffer := List (List Word)
abbrev Control := List Factor × Word × Tally × Tally × Tally

/-- Bounds that hold along a complete term, independent of the current
split into prefix/digit/suffix. Only `n` is a long dimension. -/
structure Limits where
  n : ℕ
  k : ℕ
  w : ℕ
  b : ℕ
  steps : ℕ
  p : Word
  hp : p.length ≤ w

structure Legal (l : Limits) (c : Control) : Prop where
  primeWord : c.2.1 = l.p
  posP : 0 < c.2.2.1.length
  posB : 0 < c.2.2.2.1.length
  posS : 0 < c.2.2.2.2.length
  count : c.2.2.1.length * c.2.2.2.1.length * c.2.2.2.2.length = l.n
  small : c.2.2.2.1.length ≤ l.b
  short : c.1.length ≤ l.steps
  pairs : ∀ f ∈ c.1, f.1.length ≤ l.w ∧ f.2.1.length < c.2.2.2.1.length ∧ f.2.2.length < c.2.2.2.1.length

structure Full (l : Limits) (x : Buffer) : Prop where
  len : x.length = l.n
  bound : ∀ r ∈ x, RecordBound l.k l.w r
  full : ∀ r ∈ x, r.length = l.k

abbrev Request := {q : Limits × Control × Buffer // Legal q.1 q.2.1 ∧ Full q.1 q.2.2}

def shape {l : Limits} {c : Control} (h : Legal l c) : Shape :=
  ⟨c.2.2.1.length,c.2.2.2.1.length,c.2.2.2.2.length,l.k,l.w,h.posB,h.posS⟩

def action (q : Request) : Action :=
  ⟨shape q.2.1,q.2.1.posP,q.1.1.p,q.1.1.hp,q.1.2.1.1,q.2.1.pairs,q.1.2.2,
    q.2.2.len.trans q.2.1.count.symm,q.2.2.bound,q.2.2.full⟩

def tick (z : Control × Buffer) : Buffer :=
  let dims := z.1.2.2
  let blocks := (Piecework.segment (List.replicate (dims.1.length*dims.2.1.length) dims.2.2) z.2).1
  let tiles := (Piecework.segment (List.replicate dims.1.length dims.2.1) blocks).1
  (runStages stepFun z.1.1 (init (z.1.2.1,tiles))).2

def price (d : ℕ) (l : Limits) := (l.steps+1)^2 * ((l.n+1)*(l.b+l.k+l.w+2)^d)

theorem control_eq (q : Request) : compactControls (action q) = q.1.2.1 := by
  have h (x : Tally) : tally x.length = x := by
    induction x with
    | nil => rfl
    | cons u xs ih => cases u; simp [ih]
  exact Prod.ext rfl (Prod.ext q.2.1.primeWord.symm (Prod.ext (h _) (Prod.ext (h _) (h _))))

theorem tick_eq (q : Request) : tick q.1.2 = (action q).out := by
  have h (a : Action) : tick (compactControls a,a.src) = a.out := by
    simp only [tick,compactControls,tally_length,Action.out,Action.start,NativeTileStock.tileBank,
      NativeTileStock.blocksOfS,Action.stock]
  have e := h (action q)
  rw [control_eq] at e; exact e

theorem preserve (l : Limits) (c : Control) (x : Buffer) (hc : Legal l c) (hx : Full l x) :
    Full l (tick (c,x)) := by
  let q : Request := ⟨(l,c,x),hc,hx⟩
  rw [show tick (c,x) = (action q).out from tick_eq q]
  exact ⟨(action q).out_good.hd.trans hc.count,(action q).out_good.hdst,(action q).out_good.full⟩

#print axioms tick_eq
#print axioms preserve
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
