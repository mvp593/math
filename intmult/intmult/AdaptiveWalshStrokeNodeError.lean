/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeIdealSlot
import AdaptiveWalshStrokeOuterBank

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 340000
variable {p : Parent} {δ M ε : ℝ}

def Pointwise (x u : p.Bank) (d : ℝ) := ∀ y : ℕ → ℂ,
  (∀ i : Fin (extent p), y i.val = value p.k (x i)) → ∀ i : Fin (extent p),
    ‖value p.k (u i) - FlatWalshNode.idealRow (A p.k) p.s y i.val‖ ≤ d

theorem node_error (w : Wiring p) (x : p.Bank) (f : RepairCaps p ε) (hd : 0 ≤ δ)
    (h : CoreBounds (circuit w (enterCore x)) (enterCore x) M δ)
    (jobs : Job.Close ε (circuit w (enterCore x)).middle) :
    Pointwise x (normalized w x) (2 * totalNoise p δ ε) := by
  intro y hy i
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [physical_slot,two_mul]
  have gap (part : Bool) : |component part (value p.k (normalized w x (slot a b))) -
      component part (FlatWalshNode.idealRow (A p.k) p.s y (slot a b).val)| ≤ totalNoise p δ ε := by
    rw [ideal_slot a b x y hy,← rational_cast,← Real.norm_eq_abs]
    exact normalized_error w x f hd h jobs a part b a.2.1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (gap true) (gap false))

theorem Pointwise.close {x u : p.Bank} (h : Pointwise x u δ) (hd : 0 ≤ δ) :
    Node.Close ⟨p.k,p.s,p.hd,x,u⟩ (Real.sqrt (extent p) * δ) := by
  let y := fun n => if hn : n < extent p then value p.k (x ⟨n,hn⟩) else 0
  have hy (i : Fin (extent p)) : y i.val = value p.k (x i) := by simp [y,i.isLt]
  exact ⟨y,hy,norm_le_sqrt _ hd (h y hy)⟩

#print axioms node_error
#print axioms Pointwise.close
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
