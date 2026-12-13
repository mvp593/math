/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChain

/-! All stages act on the same padded bank with the same compact header. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space Staff Carry PhysicalWalshNode PhysicalWalsh.XorSweep
open _root_.AdaptiveTape.PositionSharpRate _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 460000

def mass (a : ℕ) (s : Shape) := extent (a+1) s * (2*(s.w+1))
def tape (a : ℕ) (s : Shape) (f : Data s) := send (records (extent (a+1) s) f)
def ticks (p : InterchangeProgram) (a : ℕ) (s : Shape) := mass a s * gateRate p (spanBits a s)
def deckSize (a : ℕ) (s : Shape) := mass a s * wingRoom (spanBits a s)

variable {X : Type} (p : InterchangeProgram) (r : Regime X) (a : X → ℕ) (s : X → Shape)

def GateRun (F : (i : X) → Data (s i) → Data (s i)) :=
  ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (f : (y : Y) → Data (s (pick y))),
    (∀ y, H*(r.scale (pick y)+1)^D ≤ 2^(a (pick y)/2-2)) →
    Shared (fun y => ticks p (a (pick y)) (s (pick y))) (fun y => deckSize (a (pick y)) (s (pick y)))
      (r.header ∘ pick) (fun y => tape (a (pick y)) (s (pick y)) (f y))
      (fun y => tape (a (pick y)) (s (pick y)) (F (pick y) (f y)))

variable {p r a s}

theorem GateRun.seq {F G : (i : X) → Data (s i) → Data (s i)}
    (first : GateRun p r a s F) (next : GateRun p r a s G) :
    GateRun p r a s (fun i x => G i (F i x)) := by
  obtain ⟨d,c,u⟩ := first
  obtain ⟨e,b,v⟩ := next
  refine ⟨d+e,c+b,?_⟩
  intro Y pick f fit
  apply (u pick f (fun y => le_trans (by gcongr <;> omega) (fit y))).thenDo
    (v pick (fun y => F (pick y) (f y)) (fun y => le_trans (by gcongr <;> omega) (fit y)))
  intro y
  exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))

variable (p) (ha : ∀ i, 4 ≤ a i) (lev : ∀ i, 0 < (s i).level)
  (hw : Realizes r (fun i => (s i).w+1))
include ha lev hw

theorem centerRun (hn : Figure r (fun i => highRows (a i) (s i)))
    (hl : Realizes r (fun i => spanBits (a i) (s i))) (hs : Figure r (fun i => lowRows (a i) (s i))) :
    GateRun p r a s (fun i => PhysicalWalshNode.xor (a i) (destination (ha i),origin (ha i)) (s i)) := by
  obtain ⟨d,h,run⟩ := recordXor p hn hl hs hw (fun _ => Nat.two_pow_pos _)
    (fun _ => Nat.mul_pos (Shape.suff_pos _) (Nat.two_pow_pos _))
  refine ⟨d,h,?_⟩
  intro Y pick f fit
  have task := run pick f (fun y => (fit y).trans (reserves _ _))
  have eq i := balanced_size (ha i) (s i) (lev i)
  simp only [eq,center (ha _)] at task
  exact task.mono (fun _ => Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem axisRun (u v : (i : X) → Fin (a i+1))
    (hg : r.Has (fun i => (rectangle (u i) (v i) (s i)).header))
    (ht : Figure r (fun i => tailCount (u i) (v i) (s i))) :
    GateRun p r a s (fun i => Route.axisSwap (u i) (v i) (s i)) := by
  obtain ⟨d,run⟩ := swapOn p hg ht hw (fun _ => tail_pos _ _ _)
  refine ⟨d,1,?_⟩
  intro Y pick f fit
  have eq i := rectangle_size (u i) (v i) (s i) (lev i)
  have task := run pick f (by
    intro y
    simp only [eq]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [← balanced_size (ha (pick y)) _ (lev (pick y))]
    have bound := fit y
    rw [one_mul] at bound
    apply le_trans (bound.trans ((reserves _ (s (pick y))).trans (min_le_left ..)))
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Shape.suff_pos _) (Nat.two_pow_pos _))))
  simp only [eq,rectangle_action] at task
  exact task.mono (fun _ => Nat.mul_le_mul_left _ (swap_le p (rectangle_cap ..)))
    (fun _ => Nat.mul_le_mul_left _ (wing_mono (rectangle_cap ..)))

#print axioms centerRun
#print axioms axisRun
#print axioms GateRun.seq
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
