/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankPredict
import AdaptiveWalshBankMiddle
import AdaptiveWalshStrokeScalarCore

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.BankAgenda.Scale AstraPredict AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 390000
variable {p : Parent} {B S C D ε F : ℝ}

structure ChecksAt (p : Parent) (B S C D ε F : ℝ) : Prop where
  fence : Film.Fence p S C ε F
  enclosure : Film.Enclosed p (2*F) D ε
  repair : RepairCaps p ε
  stages : Stages p B S ε D
  streams : Streams p (turn p ε B) B ε D

theorem checked_core (g : ChecksAt p B S C D ε F) (a : Casts p) (x : p.Bank) (hx : Peak x B)
    (h : Pending D ε ((circuit (wired a) x).ordered x)) :
    Cleared D ε ((circuit (wired a) x).ordered x) ∧
    CoreBounds (circuit (wired a) x) x D (forecastNoise p ε) ∧
    Job.Close ε (circuit (wired a) x).middle := by
  let c := circuit (wired a) x
  have q := g.stages
  unfold Lookup.Circuit.ordered at h
  obtain ⟨h,h4⟩ := h.split
  obtain ⟨h,h3⟩ := h.split
  obtain ⟨h,h2⟩ := h.split
  obtain ⟨h1,hm⟩ := h.split
  obtain ⟨one,p1⟩ := predict_checked g.fence g.enclosure a.input .input x (hx.strong q.first) h1
  have px : Peak (c.px x) (turn p ε B) := p1.peak hx
  have hp := px.mono ((le_add_of_nonneg_left zero_le_one).trans q.pxFits)
  have hs := hx.mono (((le_add_of_nonneg_left zero_le_one).trans q.xFits).trans q.small)
  have hc := hp.mono q.small
  have m := clear_middle (wired a) x g.repair g.streams q.px q.base hc hs px hx hm
  obtain ⟨z,fz⟩ := middle_relative (wired a) x g.repair q.px q.base hc hs px hx m.close
  obtain ⟨two,p2⟩ := predict_checked g.fence g.enclosure a.px .px (c.px x) (px.strong q.second) h2
  have ppx : Peak (c.ppx x) (turn p ε (turn p ε B)) := p2.peak px
  obtain ⟨three,p3⟩ := predict_checked g.fence g.enclosure a.ppx .ppx (c.ppx x) (ppx.strong q.third) h3
  obtain ⟨four,p4⟩ := predict_checked g.fence g.enclosure a.z .z c.z (z.strong q.fourth) h4
  exact ⟨((((one.append m).append two).append three).append four),
    ⟨hs,hc,p1,p2,p3,p4,hp,(p3.peak ppx).mono q.cube,(p4.peak z).mono q.pz,fz.mono q.fz,q.room⟩,m.close⟩

#print axioms checked_core
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
