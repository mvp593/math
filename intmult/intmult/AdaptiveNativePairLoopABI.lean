/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairStage
import AdaptiveNativeTileLoop
import AdaptiveNativeTileClear

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativePairStage NativeDigitTile NativeTileBroadcast NativeTileSizes NativeLiveFieldStep
noncomputable section

structure Shape where
  P : ℕ
  b : ℕ
  S : ℕ
  k : ℕ
  w : ℕ
  hb : 0 < b
  pos : 0 < S

abbrev Factor := Word × Tally × Tally
abbrev State := (Word × List Tile) × List (List Word)
def legal (i : Shape) (f : Factor) : Prop :=
  f.1.length ≤ i.w ∧ f.2.1.length < i.b ∧ f.2.2.length < i.b
structure Good (i : Shape) (x : State) : Prop where
  hp : x.1.1.length ≤ i.w
  hd : x.2.length = i.P*i.b*i.S
  hdst : ∀ r ∈ x.2, RecordBound i.k i.w r
  full : ∀ r ∈ x.2, r.length = i.k
  htiles : BankBound i.P i.b i.S i.k i.w x.1.2
  prefixes : x.1.2.length = i.P
  digits : ∀ t ∈ x.1.2, t.length = i.b
  blocks : ∀ t ∈ x.1.2, ∀ d ∈ t, d.length = i.S

def meter (d : ℕ) (i : Shape) := (i.P*i.b*i.S+1)*(i.b+i.k+i.w+2)^d

def step (q : Factor × State) : State :=
  (q.2.1,liveFieldStream (q.2.1.1,q.1.1,q.2.2,
    (q.2.1.2.map (fun t => tile (q.1.2,t))).flatten.flatten,[]))

abbrev Enabled := {q : Shape × Factor × State // legal q.1 q.2.1 ∧ Good q.1 q.2.2}

def job (q : Enabled) : Job :=
  ⟨q.1.1.P,q.1.1.b,q.1.1.S,q.1.1.k,q.1.1.w,⟨_,q.2.1.2.1⟩,⟨_,q.2.1.2.2⟩,q.1.1.pos,
    _,_,_,_,q.2.2.hp,q.2.1.1,q.2.2.hd,q.2.2.hdst,q.2.2.htiles,q.2.2.prefixes,
    q.2.2.digits,q.2.2.blocks⟩

theorem reindex (q : Enabled) : (job q).args.1 = q.1.2.1.2 := by
  have h (x : Tally) : tally x.length = x := by
    induction x with
    | nil => rfl
    | cons a xs ih => cases a; simp [ih]
  exact Prod.ext (h _) (h _)

theorem step_eq (q : Enabled) : step q.1.2 = (q.1.2.2.1,(job q).result) := by
  unfold step Job.result Job.field Job.aligned
  rw [reindex]; rfl

#print axioms step_eq
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
