/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeScaleGeneral
import AdaptiveNativeRangeAction
import AdaptiveNativePhaseOnly
import AdaptiveNativeOperatorWrap
import AdaptiveNativeTokEval

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 1000000

structure Site (l : Limits) where
  P : ℕ
  b : ℕ
  S : ℕ
  hp : 0 < P
  hb : 0 < b
  hs : 0 < S
  count : P*b*S = l.n
  small : b ≤ l.b
  steps : b^2 ≤ l.steps

structure Block (l : Limits) where
  P : ℕ
  c : ℕ
  d : ℕ
  S : ℕ
  hp : 0 < P
  hc : 0 < c
  hd : 0 < d
  hs : 0 < S
  count : P*(c*d)*S = l.n
  small : c*d ≤ l.b
  steps : (c*d)^2 ≤ l.steps
  aw : Fin c → Fin d → Fin d → Word
  short : ∀ i j k, (aw i j k).length ≤ l.w

variable {l : Limits}

def Block.phase (a : Block l) : {c // Legal l c} := by
  letI : NeZero a.c := ⟨a.hc.ne'⟩
  exact ⟨_,phaseOnlyLegal a.hp (Nat.mul_pos a.hc a.hd) a.hs a.count a.small a.steps a.aw a.short⟩

def Site.advance (a : Site l) (hw : 1 ≤ l.w) : {c // Legal l c} :=
  ⟨_,wrapControl_legal l a.hp a.hb a.hs a.count a.small
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.steps) hw⟩

def Site.mask (a : Site l) (hw : 1 ≤ l.w) (lo hi : ℕ) : {c // Legal l c} :=
  ⟨_,rangeLegal a.hp a.hb a.hs a.count a.small a.steps hw lo hi⟩

structure Compiler (l : Limits) where
  hn : 0 < l.n
  hb : 1 ≤ l.b
  hs : 1 ≤ l.steps
  hw : 1 ≤ l.w
  site : ℕ → Bool → Site l
  block : ℕ → Block l
  coeff : ℕ → ℤ → Word
  short : ∀ q z, (coeff q z).length ≤ l.w

namespace Compiler
variable (a : Compiler l)

def one : Tok → {c // Legal l c}
  | .coeff q z => ⟨_,scalarControl_legal_gen (a.short q z) a.hn a.hb a.hs⟩
  | .clockTest id right lo hi => (a.site id right).mask a.hw lo hi
  | .phase id => (a.block id).phase
  | .advance id right => (a.site id right).advance a.hw

def emit (t : Tok) := [a.one t]

def family (f : Formula) (s q : ℕ) (x : Buffer) (hx : Full l x) : PencilFamily :=
  ⟨l,1,f,s,q,a.emit,fun _ => le_rfl,x,hx,a.hw⟩

#print axioms one
#print axioms family
end Compiler
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
