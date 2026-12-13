/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexInterface
import AdaptiveWalshBankChecked

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.BankAgenda.Scale AstraWeighted Recenter
noncomputable section
set_option maxHeartbeats 420000
variable {p : Parent} {B S C D ε F z T : ℝ} {o : Ops p}

theorem Sound.core (s : Sound o) (g : ChecksAt p B S C D ε F) (a : Casts p) (x : p.Bank) (hx : Peak x B)
    (h : Pending D ε ((circuit (wire o a) x).ordered x)) :
    Cleared D ε ((circuit (wire o a) x).ordered x) ∧
    CoreBounds (circuit (wire o a) x) x D (forecastNoise p ε) ∧
    Job.Close ε (circuit (wire o a) x).middle := by
  let c := circuit (wire o a) x
  have q := g.stages
  unfold Lookup.Circuit.ordered at h
  obtain ⟨h,h4⟩ := h.split
  obtain ⟨h,h3⟩ := h.split
  obtain ⟨h,h2⟩ := h.split
  obtain ⟨h1,hm⟩ := h.split
  obtain ⟨one,p1⟩ := s g.fence g.enclosure a.input .input x hx q.first h1
  have px : Peak (c.px x) (turn p ε B) := p1.peak hx
  have hp := px.mono ((le_add_of_nonneg_left zero_le_one).trans q.pxFits)
  have hs := hx.mono (((le_add_of_nonneg_left zero_le_one).trans q.xFits).trans q.small)
  have hc := hp.mono q.small
  have m := clear_middle (wire o a) x g.repair g.streams q.px q.base hc hs px hx hm
  obtain ⟨z,fz⟩ := middle_relative (wire o a) x g.repair q.px q.base hc hs px hx m.close
  obtain ⟨two,p2⟩ := s g.fence g.enclosure a.px .px (c.px x) px q.second h2
  have ppx : Peak (c.ppx x) (turn p ε (turn p ε B)) := p2.peak px
  obtain ⟨three,p3⟩ := s g.fence g.enclosure a.ppx .ppx (c.ppx x) ppx q.third h3
  obtain ⟨four,p4⟩ := s g.fence g.enclosure a.z .z c.z z q.fourth h4
  exact ⟨((((one.append m).append two).append three).append four),
    ⟨hs,hc,p1,p2,p3,p4,hp,(p3.peak ppx).mono q.cube,(p4.peak z).mono q.pz,fz.mono q.fz,q.room⟩,m.close⟩

def agenda (o : Ops p) (a : Casts p) (x : p.Bank) := (circuit (wire o a) (enterCore x)).ordered (enterCore x)

theorem Sound.node (s : Sound o) (r : Room p.k (widthGain p) B z D T) (hk : 1 ≤ p.k)
    (lg : 4076863488 ≤ Nat.clog 2 (2+p.k)) (w : p.s.w = componentBits p.k)
    (hc : Film.CoeffCap p.k (reserve p.k)) (a : Casts p) (x : p.Bank) (hx : Peak x B)
    (h : ∀ j ∈ agenda o a x, j.Below D → j.node.Point z) :
    Node.Point ⟨p.k,p.s,p.hd,x,normalized (wire o a) x⟩ T ∧ ∀ j ∈ agenda o a x, j.Below D := by
  have pending : Pending D (widthGain p * z) (agenda o a x) := by
    intro j hj hj'
    obtain ⟨v,_,e⟩ := ((circuit (wire o a) (enterCore x)).sites (enterCore x)).child hj
    have eq : j.p.gain = widthGain p := (congrArg Site.gain e).symm
    rw [← eq]
    exact j.local_of_point r.seed.base (h j hj hj')
  have q := r.checks hk lg w hc
  obtain ⟨ok,b,m⟩ := s.core q a (enterCore x) (route_peak (preChart p.k) x hx) pending
  refine ⟨?_,fun j hj => (ok j hj).1⟩
  intro y hy i
  exact (node_error (wire o a) x q.repair q.stages.noise b m y hy i).trans
    (r.tol (node_errors (p := p) r.seed) le_rfl (by decide))

#print axioms Sound.node
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
