/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankCore
import AdaptiveWalshBankFence
import AdaptiveWalshBankCaps
import AdaptiveWalshStrokeScalarNode

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot FixedPoint
open AstraWeighted Recenter AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 390000
variable {p : Parent} {B z D T : ℝ}

theorem Room.checks (r : Room p.k (widthGain p) B z D T) (hk : 1 ≤ p.k)
    (lg : 4076863488 ≤ Nat.clog 2 (2+p.k)) (w : p.s.w = componentBits p.k)
    (hc : Film.CoeffCap p.k (reserve p.k)) :
    ChecksAt p B (savedScale p B) (reserve p.k) D (widthGain p * z) (panelScale p B) := by
  obtain ⟨f,h⟩ := Room.fence (p := p) r hk hc
  have hf := f.positive.2.2.2
  exact ⟨f,⟨by positivity,f.eps,f.caps,h.common,h.source,h.deliver⟩,r.repair lg w,r.stages hk,r.streams⟩

theorem checked_node (r : Room p.k (widthGain p) B z D T) (hk : 1 ≤ p.k)
    (lg : 4076863488 ≤ Nat.clog 2 (2+p.k)) (w : p.s.w = componentBits p.k)
    (hc : Film.CoeffCap p.k (reserve p.k)) (a : Casts p) (x : p.Bank) (hx : Peak x B)
    (h : ∀ j ∈ actual a x, j.Below D → j.node.Point z) :
    Node.Point ⟨p.k,p.s,p.hd,x,normalized (wired a) x⟩ T ∧ ∀ j ∈ actual a x, j.Below D := by
  have pending : Pending D (widthGain p * z) (actual a x) := by
    intro j hj hj'
    obtain ⟨v,_,e⟩ := ((circuit (wired a) (enterCore x)).sites (enterCore x)).child hj
    have eq : j.p.gain = widthGain p := (congrArg Site.gain e).symm
    rw [← eq]
    exact j.local_of_point r.seed.base (h j hj hj')
  have q := r.checks hk lg w hc
  obtain ⟨ok,b,m⟩ := checked_core q a (enterCore x) (route_peak (preChart p.k) x hx) pending
  refine ⟨?_,fun j hj => (ok j hj).1⟩
  intro y hy i
  exact (node_error (wired a) x q.repair q.stages.noise b m y hy i).trans
    (r.tol (node_errors (p := p) r.seed) le_rfl (by decide))

#print axioms checked_node
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
