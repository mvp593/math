/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRectangleLaw
import AdaptiveWalshFlexSweepSound

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
open private halfCount from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 490000
variable {P : Parent} {o : Ops P} {U D ε : ℝ}

theorem initial_bound (e : Enclosed P U D ε) (x : P.Bank) (hx : Quiet x U) :
    0 ≤ initPeak P.k U ∧ Quiet (Forecast.init P x) (initPeak P.k U) ∧
    initPeak P.k U + bodyPeak P U ε ≤ limit P.k ∧
    ∀ v, gap v (read (Forecast.init P x)) (startQ (extract v (read x))) ≤ unitError P := by
  have hu := e.hu
  have he := e.he
  have cap : initPeak P.k U + bodyPeak P U ε ≤ limit P.k := by
    unfold bodyPeak; rw [← add_assoc]; exact e.caps.total
  have hf := (peaks_nonneg P hu he).2
  have hb : 0 ≤ bodyPeak P U ε := by
    unfold bodyPeak rowPeak visitPeak massBound commonPeak amplitude lineCost sumPeak freeTotal
    positivity
  have init := (le_add_of_nonneg_right hb).trans cap
  have start (v : View P) w b z := mac_range (halfCount P.k) _ 0 le_rfl (hx v w b z)
    (le_of_eq (show ‖value P.k 0‖ = 0 by rw [value_zero,norm_zero]))
    (by rw [add_zero]; exact (le_add_of_nonneg_right zero_le_one).trans init)
  refine ⟨by unfold initPeak; positivity,?_,cap,?_⟩
  · intro v w b z
    have t := (start v w b z).2
    rw [add_zero] at t
    exact t
  · intro v
    exact start_gap v (read x) (fun z => (start v v.w v.b z).1)

theorem sweep_of_rectangles (a : ChargedLaw o) (b : FreeLaw o) : SweepLaw o := by
  intro U D ε e c src saved x n hx jobs y pending
  obtain ⟨pos,small,cap,start⟩ := initial_bound e x hx
  obtain ⟨ok,eq,peak,err⟩ := rectangles a b e c src saved x n hx _ _ pos small cap pending
  rw [bodyPeak,← add_assoc] at peak
  refine ⟨ok,eq,peak,?_⟩
  intro v
  rw [← ideal_sum]
  exact (add_gap v (read (Forecast.init P x)) (read y.1) _ _).trans (add_le_add (start v) (err v))

theorem sound_of_rectangles (a : ChargedLaw o) (b : FreeLaw o) : Sound o :=
  SweepLaw.sound (sweep_of_rectangles a b)

#print axioms sound_of_rectangles
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
