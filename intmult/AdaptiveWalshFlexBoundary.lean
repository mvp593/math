/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSquare
import AdaptiveWalshFlexOuter
import AdaptiveWalshAstraPredictPredictor

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode PhysicalWalshGrid
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 470000

theorem Environment.pull {X : Type} {r : Regime X} {P : X → Parent} (b : Environment r P)
    (s : (k : ℕ) → Signed (A k)) (g : Generated Mint.width (k:=id) (fun k _ => s k)) :
    Generated r (k:=fun i => (P i).k) (fun i _ => s (P i).k) := by
  obtain ⟨q,hq,m⟩ := g.signs
  exact ⟨b.atWidth g.tags,fun i => q (P i).k,fun i => hq (P i).k,b.atWidth m⟩

abbrev OuterParent := {p : Parent // Route.Good p p.k}

def readyReg : Regime OuterParent :=
  ⟨fun i => i.val.k,fun i => send (Mint.wire i.val),
    Mint.wire_dom.map (fun i : OuterParent => (⟨i.val,i.property.width,i.property.high⟩,.input))⟩

theorem ready : Environment readyReg Subtype.val := ⟨fun _ => rfl,fun i => i.property,Regime.self⟩

theorem outerTask (p : InterchangeProgram) (s : (k : ℕ) → Signed (A k))
    (g : Generated Mint.width (k:=id) (fun k _ => s k)) :
    ∃ N : ℕ, ∀ {I : Type} (P : I → Parent) (_ : ∀ i, Route.Good (P i) (P i).k)
      (_ : ∀ i, N ≤ (P i).k) (x : (i : I) → (P i).Bank),
    BoundedTask (fun i => routeTime p (P i)) (fun i => stepRoom (P i))
      (fun i => send (Route.request (P i) (x i)))
      (fun i => send (Route.request (P i) (routeBank (fun _ => s (P i).k) (x i)))) := by
  obtain ⟨N,h⟩ := ready.compile p (ready.pull s g)
  refine ⟨N,?_⟩
  intro I P good big x
  have f := h (fun i => ⟨P i,good i⟩) big x
  obtain ⟨C,hc⟩ := f.endpointSize
  have read := easyWithin (fun i => stepRoom (P i)) Easy.fst (fun i => Route.request (P i) (x i)) C
    (fun i => (max_le_iff.mp (hc i)).1)
  have fit : ∀ i, stepRoom (P i) ≤ routeTime p (P i) := fun i => Nat.le_add_left _ _
  exact (read.mono fit (fun _ => le_rfl)).fan f fit

#print axioms outerTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
