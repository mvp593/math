/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColSound
import Submission.Astra.ChordSlack
import Submission.Astra.ColLin
import Submission.Astra.ChordTilt

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
namespace Astra.Column
open Set CatalanMeasure.GenD.Signed.RouteI TerminalC FreeColCert FreeColCap0 CapFields CapSourceData
  ColCert ColCert.Moved RowCertMoved Measure270 T4Instance T4LeafDefs Astra.Tri

/-- The only finite checks needed in addition to the original unit validity proofs. -/
structure Evidence : Prop where
  m0 : move0.b = bPoly move0.ws
  m1 : move1.b = bPoly move1.ws
  left : finMv V0 move0 move1 cut0 cut1 cut2 = true
  right : finMv V385 move0 move1 cut0 cut1 cut2 = true
  middle : ∀ u ∈ ColCert.All.Lall, finMv u move0 move1 cut0 cut1 cut2 = true ∨ ∃ L, pass u L = true

theorem glue (ev : Evidence) (f : ℝ → ℝ) (c : ℝ) (pick : ∀ u, Caps u → MvCapU f c u) :
    ∀ s ∈ Ioo (0:ℝ) 1, capSource.colField 0 s + f s ≤ c := by
  refine moved_of_units f c V0 V385 ColCert.All.Lall 2258509194 999987067382
    (pick _ (caps_basic (UnitV'_of_V V0_V) ev.m0 ev.m1 ev.left))
    (pick _ (caps_basic (UnitV'_of_V V385_V) ev.m0 ev.m1 ev.right)) ?_
    ColCert.All.chain_true (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro u hu
  have h := UnitV'_of_V (ColCert.All.Lall_V u hu)
  apply pick
  rcases ev.middle u hu with hfin|⟨L,hpass⟩
  · exact caps_basic h ev.m0 ev.m1 hfin
  · exact caps_pass h ev.m0 ev.m1 hpass

theorem cm0 (ev : Evidence) (ι : Option Mode) : ∀ s ∈ Ioo (0:ℝ) 1,
    capSource.colField 0 s + fCm updatedV dv1S 0 s ≤ (lit ι).c0C := by
  intro s hs
  have h := glue ev term0 _ (fun _ h => h.1) s hs
  rw [show ((lit ι).c0C:ℝ) = (cut0:ℝ)/10^9 by norm_num [lit,cut0]]
  simp only [fCm,zero_mul,add_zero]
  exact h

theorem merged : (fun k => updatedV k + (1:ℝ) * dv1S k) = movSeq move1.ws move1.D := by
  funext k
  rw [one_mul]
  exact (movSeq_addL move0.ws TrialC.dv1 TrialC.D k).symm

theorem cm1 (ev : Evidence) (ι : Option Mode) : ∀ s ∈ Ioo (0:ℝ) 1,
    capSource.colField 0 s + fCm updatedV dv1S 1 s + (aeQ : ℝ) * Real.log (1 + 3/4*s) ≤ (lit ι).c1C := by
  intro s hs
  have h := glue ev term1 _ (fun _ h => h.2.1) s hs
  rw [show ((lit ι).c1C:ℝ) = (cut1:ℝ)/10^9 by norm_num [lit,cut1],
      show (aeQ:ℝ) = 1/25 by norm_num [aeQ],fCm,merged,add_assoc]
  exact h

theorem cm2 (ev : Evidence) (ι : Option Mode) : ∀ s ∈ Ioo (0:ℝ) 1,
    capSource.colField 0 s + fCm updatedV dv1S 1 s + (a1Q : ℝ) * Real.log (1 + 3/4*s) ≤ (lit ι).c2C := by
  intro s hs
  have h := glue ev term2 _ (fun _ h => h.2.2) s hs
  rw [show ((lit ι).c2C:ℝ) = (cut2:ℝ)/10^9 by norm_num [lit,cut2],
      show (a1Q:ℝ) = 51/500 by norm_num [a1Q],fCm,merged,add_assoc]
  exact h

#print axioms cm0
#print axioms cm1
#print axioms cm2
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
