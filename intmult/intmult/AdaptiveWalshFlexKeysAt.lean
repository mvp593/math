/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreeKeys
import AdaptiveWalshFlexVectorParts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section
set_option maxHeartbeats 440000
variable {X : Type} {r : Regime X} {n h c s : X → ℕ}

abbrev Triple (h c s : ℕ) := Bits h × Bits c × Bits s

def TripleAt (r : Regime X) {h c s : X → ℕ} (x : (i : X) → Triple (h i) (c i) (s i)) :=
  VectorAt r (n:=h) (fun i => (x i).1) ∧ VectorAt r (n:=c) (fun i => (x i).2.1) ∧
  VectorAt r (n:=s) (fun i => (x i).2.2)

def LayoutAt (r : Regime X) {n h c s : X → ℕ}
    (u : (i : X) → Bits (n i) ≃ₗ[ZMod 2] Triple (h i) (c i) (s i)) :=
  ∀ x : (i : X) → Bits (n i), VectorAt r x ↔ TripleAt r (h:=h) (c:=c) (s:=s) (fun i => u i (x i))

structure EndAt (r : Regime X) {n h c s : X → ℕ} (u : (i : X) → FreeEnd (n i) (h i) (c i) (s i)) : Prop where
  slots : LayoutAt r (n:=n) (h:=h) (c:=c) (s:=s) (fun i => (u i).slots)
  base : LayoutAt r (n:=n) (h:=h) (c:=c) (s:=s) (fun i => (u i).base)
  alt : LayoutAt r (n:=n) (h:=h) (c:=c) (s:=s) (fun i => (u i).alt)
  phases : ∀ x y : (i : X) → Bits (n i), VectorAt r x → VectorAt r y →
    BitAt r (fun i => (u i).refPhase (x i) (y i)) ∧ BitAt r (fun i => (u i).altPhase (x i) (y i))

namespace FreeEnd
/-- Decode a key without computing the active correction: take its frequency
verbatim and get just the reference residual from the alternate decoder. -/
theorem decode {n h c s : ℕ} (E : FreeEnd n h c s) (z : Bits n) :
    E.slots z = ((E.keys z).1,(E.base (E.alt.symm (E.keys z))).2) := by
  refine Prod.ext (E.fst z).symm ((E.resid z _).mp ?_)
  rw [LinearEquiv.apply_symm_apply]
end FreeEnd

namespace EndAt
variable {u : (i : X) → FreeEnd (n i) (h i) (c i) (s i)} (a : EndAt r u)
include a

theorem wire (x : (i : X) → Bits (n i)) :
    VectorAt r x ↔ VectorAt r (n:=n) (fun i => (u i).wire (x i)) := by
  rw [a.slots,a.base]
  simp only [FreeEnd.wire_eq]

theorem keys (x : (i : X) → Bits (n i)) :
    VectorAt r x ↔ TripleAt r (h:=h) (c:=c) (s:=s) (fun i => (u i).keys (x i)) := by
  constructor
  · intro hx
    refine ⟨?_,((a.alt _).mp ((a.wire _).mp hx)).2⟩
    simp only [FreeEnd.fst]; exact ((a.slots _).mp hx).1
  · intro g
    have q : VectorAt r (n:=n) (fun i => (u i).alt.symm ((u i).keys (x i))) := by
      rw [a.alt]; simp only [LinearEquiv.apply_symm_apply]; exact g
    rw [a.slots]
    simp only [FreeEnd.decode]
    exact ⟨g.1,((a.base _).mp q).2⟩

theorem link {t : (i : X) → FreeEnd (n i) (c i) (h i) (s i)} (b : EndAt r t)
    {x : (i : X) → Bits (n i)} (hx : VectorAt r x) :
    VectorAt r (n:=n) (fun i => FreeEnd.link (t i) (u i) (x i)) := by
  have q := (b.keys x).mp hx
  rw [a.keys]; simp only [FreeEnd.linked]
  exact ⟨q.2.1,q.1,q.2.2⟩

#print axioms link
end EndAt
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
