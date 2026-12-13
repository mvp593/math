/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossTickets

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex MultiplierWorkDraft Filter Tests
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1024
variable {k d : ℕ} {X : Type} {P : X → Parent} {r : Regime X} {f : (i : X) → Rect (P i).k} {D : Budget}

theorem fits (u : Rect k) (c : Cross k → Signed (A k)) (hd : 4 ≤ d) :
    WaveFits (wave (factor u) c) (program u) (W k^d) := by
  have h : 1 ≤ W k := (Nat.succ_pos _).trans_le (queries_le k)
  refine ⟨(length_le u).trans (Nat.pow_le_pow_right h hd),fun z _ => ⟨?_,?_⟩⟩
  · exact Nat.one_le_pow d _ h
  · intro e he; obtain rfl := List.mem_singleton.mp he
    exact factor_fits u z (by omega)

def mix {u : Parent} (g : Rect u.k) (c : Cross u.k → Signed (A u.k)) (x : u.Bank) : u.Bank :=
  waves (wave (factor g) c) (program g) x 0

theorem run (machine : InterchangeProgram) (hd : 4 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (b : Environment r P) (frame : r.Has (fun i => fixedFrame (f i)))
    (rect : r.Has (fun i => walshRectangleAtCoefficientWord (P i).k (.inr (f i))))
    (c : (i : X) → Cross (P i).k → Signed (A (P i).k))
    (gen : Generated (schedule (f:=f) b frame).item (k:=fun z => (P z.1).k) (fun z _ => c z.1 z.2)) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k)
      (x : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => D.scan (P (j i))) (fun i => min (D.scan (P (j i))) (D.store (P (j i))))
        (fun i => .fork (r.header (j i)) (send (bank (x i),bank (p:=P (j i)) 0)))
        (fun i => bank (mix (u:=P (j i)) (f (j i)) (c (j i)) (x i))) := by
  let a := schedule (f:=f) b frame
  have t := tickets (X:=Sigma (fun i => Cross (P i).k)) (P:=fun z => P z.1) (r:=a.item)
    (f:=fun z => f z.1) (z:=fun z => z.2) (a.env b) a.readTag (a.inheritHas rect) (fun z => c z.1)
  obtain ⟨n,h⟩ := waveBudget (P:=P) (r:=a.item) (A:=fun i => Cross (P i).k) machine d cost b (a.env b)
    (fun i => wave (factor (f i)) (c i)) (fun i => program (f i)) gen t a.plan
    (Eventually.of_forall fun _ i e => e ▸ fits (f i) (c i) hd)
  refine ⟨n,?_⟩
  intro I j big x
  exact h j big x (fun _ => 0)

#print axioms run
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
