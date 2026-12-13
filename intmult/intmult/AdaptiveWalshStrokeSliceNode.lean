/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobReply

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode KernelPass
open WalshGeneratedPhysical AstraPredict.Pencil.Film
noncomputable section
set_option maxHeartbeats 280000

def Node.Point (n : Node) (d : ℝ) := ∀ y : ℕ → ℂ,
  (∀ i : Fin (count (A n.k) n.s), y i.val = value n.k (n.x i)) →
  ∀ i : Fin (count (A n.k) n.s), ‖value n.k (n.y i) - FlatWalshNode.idealRow (A n.k) n.s y i.val‖ ≤ d

def Site.gain (s : Site) := Real.sqrt (Fintype.card (Addr (A s.k) (H s.k s.s)))

theorem Job.local_of_point (j : Job) {δ : ℝ} (hd : 0 ≤ δ) (h : j.node.Point δ) :
    j.LocalClose (j.p.gain * δ) := by
  let y := fun n => if hn : n < j.p.N then value j.p.k (j.node.x ⟨n,hn⟩) else 0
  have hy (i : Fin j.p.N) : y i.val = value j.p.k (j.node.x i) := by simp [y,i.isLt]; rfl
  exact ⟨y,hy,SliceBound.of_point _ hd (h y hy)⟩

theorem Job.Close.of_point {p : Parent} {δ : ℝ} (hd : 0 ≤ δ) {qs : List Job}
    (order : p.Ordered qs) (h : ∀ j ∈ qs, j.node.Point δ) :
    Job.Close (Real.sqrt (Fintype.card (AstraWeighted.Address p)) * δ) qs := by
  intro j hj
  obtain ⟨v,_,e⟩ := Parent.Ordered.child order hj
  have eq : j.p.gain = Real.sqrt (Fintype.card (AstraWeighted.Address p)) :=
    (congrArg Site.gain e).symm
  rw [← eq]; exact j.local_of_point hd (h j hj)

#print axioms Job.Close.of_point
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
