/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBlend

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open Controlled.PositionProgram.FlexStream (plain records Known Index Shared ticks deckSize unpadXor safeRun)
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft
open private mark_cast from AdaptiveWalshMomentPacket
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 440000
variable {P : Parent}

private def dataOf (hw : P.s.w = componentBits P.k) (x : P.Bank) : Data P.s :=
  fun n => cast (congrArg Dusk.Grain hw.symm) (fetch (P:=P) x n)

private theorem encode (hw : P.s.w = componentBits P.k) (x : P.Bank) (f : ℕ → ℕ) :
    plain (predecessor P.k) P.s (dataOf hw x ∘ f) = bank (p:=P) (fun i => fetch (P:=P) x (f i.val)) := by
  apply congrArg send
  unfold records Parent.words
  rw [show predecessor P.k+1 = A P.k from Nat.sub_add_cancel (arity_pos _)]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro n _ _
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply,dataOf]
    exact mark_cast hw.symm (fetch (P:=P) x (f n))

private theorem input_eq (hw : P.s.w = componentBits P.k) (x : P.Bank) :
    plain (predecessor P.k) P.s (dataOf hw x) = bank x := by
  simpa only [Function.comp_id,id_eq,fetch,Fin.isLt,↓reduceDIte,Fin.eta] using encode hw x id

/-- One common program runs the physical gate on every parent bank. -/
theorem globalTask (p : InterchangeProgram) {X : Type} {r : Regime X} (P : X → Parent)
    (q : (i : X) → Gate (P i).k) (hw : ∀ i, (P i).s.w = componentBits (P i).k)
    (b : Known r (fun i => predecessor (P i).k) (fun i => (P i).s))
    (hu : Index (a:=fun i => predecessor (P i).k) r (fun i => index (q i).2.1))
    (hv : Index (a:=fun i => predecessor (P i).k) r (fun i => index (q i).2.2)) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (x : (y : Y) → (P (pick y)).Bank),
    (∀ y, H*(r.scale (pick y)+1)^D ≤ 2^(predecessor (P (pick y)).k/2-2)) →
    Shared (fun y => ticks p (predecessor (P (pick y)).k) (P (pick y)).s)
      (fun y => deckSize (predecessor (P (pick y)).k) (P (pick y)).s)
      (r.header ∘ pick) (fun y => bank (x y))
      (fun y => bank (global (b.large (pick y)) (q (pick y)) (x y))) := by
  obtain ⟨d,h,run⟩ := unpadXor b (fun i => axesFor _ (b.large i) (q i)) (safeRun p b hu hv)
  refine ⟨d,h,?_⟩
  intro Y pick x fit
  have body := run pick (fun y => dataOf (hw (pick y)) (x y)) fit
  simp only [PhysicalWalshNode.xor,encode,input_eq] at body
  exact body

#print axioms globalTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
