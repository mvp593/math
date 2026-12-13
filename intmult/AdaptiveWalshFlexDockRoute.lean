/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFrame
import AdaptiveWalshFlexClosed
import AdaptiveWalshFlexExecute

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film MultiplierWorkDraft Filter
noncomputable section
set_option maxHeartbeats 410000
variable {X : Type} {d : Budget}

/-- Only the actual reached descriptor and the exposed bank are needed.
No precomputed chart is appended to the physical input. -/
theorem route (v : X → Frame) (p : InterchangeProgram) (cost : d.Covers (routeTime p) stepRoom)
    (s : (i : X) → Chart (v i).p.k) (gen : Generated (context v) s) :
    ∃ N : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, N ≤ (v (j i)).p.k)
      (x : (i : I) → (v (j i)).p.Bank),
      BoundedTask (fun i => d.scan (v (j i)).p) (fun i => d.scratch (v (j i)).p)
        (fun i => .fork (send (packet v (j i))) (bank (x i)))
        (fun i => bank (routeBank (s (j i)) (x i))) := by
  obtain ⟨n,run⟩ := (environment v).compile p gen
  obtain ⟨C,h⟩ := cost
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  refine ⟨n+m,?_⟩
  intro I j big x
  have cap i := hm _ (show m ≤ (v (j i)).p.k by have := big i; omega) _ (v (j i)).good
  apply (run j (fun i => by have := big i; omega) x).bound C C
  · intro i
    exact (cap i).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · intro i
    let P := (v (j i)).p
    have small : stepRoom P ≤ routeTime p P := Nat.le_add_left ..
    have scan := (Nat.succ_le_succ small).trans (cap i).1
    change stepRoom P + 1 ≤ C * (min (d.scan P) (d.store P) + 1)
    rcases le_total (d.scan P) (d.store P) with a|a
    · rw [min_eq_left a]; exact scan.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · rw [min_eq_right a]; exact (cap i).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

#print axioms route
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
