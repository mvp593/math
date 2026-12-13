/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPoolRange

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ)
    (i : Film.Index P.k) (q : Query P.k)

def poolJobs := firing c src (n,.prepare i.val q.1.val q.2) (inputBank x i q)

def fired := fire c src (n,.prepare i.val q.1.val q.2) (inputBank x i q)

theorem clear_pool (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Pending D ε (poolJobs c src x n i q)) : Cleared D ε (poolJobs c src x n i q) := by
  have hu := a.hu
  have l : ((commonAxes P.k).length : ℝ) ≤ 32 * W P.k := by exact_mod_cast common_length P.k
  have b : ∀ t, ‖value P.k (inputLane x i q t)‖ ≤ sumPeak P.k U := by
    rintro ⟨g,z,t⟩
    exact (input_range x i q a hx ⟨g,t,false,scratchLabel P.k,q.2⟩).2 z
  simp only [poolJobs,firing,Tape.visits,req,chargedCommonRequests,List.map_map,Function.comp_def,tag] at h ⊢
  exact clear_block (c (n,.prepare i.val q.1.val q.2)) src (scratchLabel P.k,q.2) _ (commonAxes P.k)
    (by unfold sumPeak; positivity) a.he l a.common b h

theorem fired_lane : selectedChart P (fired c src x n i q) (scratchLabel P.k) q.2 =
    advance (c (n,.prepare i.val q.1.val q.2)) src (commonAxes P.k) (scratchLabel P.k,q.2)
      (inputLane x i q) := by
  unfold fired
  rw [charged_fire]; rfl

theorem fire_estimate (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Cleared D ε (poolJobs c src x n i q)) (v : View P) :
    let r := selectedChart P (fired c src x n i q) (scratchLabel P.k) q.2
    (∀ z, ‖value P.k (r (v.g,z,v.t))‖ ≤ commonPeak P U ε) ∧
    ∀ z, ‖(slice v r z : ℂ) - (spineQ (commonAxes P.k) (pooled v x i q) z : ℂ)‖ ≤
      (commonAxes P.k).length * ε := by
  have hu := a.hu
  have rep := charged_jobs src (inputBank x i q) c n i.val q.1.val q.2 h.close
  obtain ⟨init,b⟩ := input_range x i q a hx v
  have l : ((commonAxes P.k).length : ℝ) ≤ 32 * W P.k := by exact_mod_cast common_length P.k
  rw [fired_lane,← init]
  exact ⟨advance_range v _ _ _ _ _ (by unfold sumPeak; positivity) a.he l rep b,
    chain_point v _ _ _ _ _ (chain_of_replies v _ _ _ _ _ rep)⟩

#print axioms clear_pool
#print axioms fire_estimate
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
