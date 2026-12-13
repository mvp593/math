/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankRepair
import AdaptiveWalshBankRoom

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale.Room
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint WalshGeneratedPhysical
open AstraWeighted Recenter Lift
noncomputable section
set_option maxHeartbeats 330000
variable {p : Parent} {B z D T x : ℝ} {r l : ℕ}
variable (a : Room p.k (widthGain p) B z D T)
include a

theorem high (h : Rel p ((2:ℝ)^(16*p.k)) x r l) (u : r ≤ 6) (v : l ≤ 80) :
    x ≤ (2:ℝ)^(18*p.k) := by
  refine (h.grow u v).le.trans ((mul_le_mul_of_nonneg_right a.static (by positivity)).trans ?_)
  rw [← pow_add,show 2*p.k + 16*p.k = 18*p.k by omega]

theorem repair (lg : 4076863488 ≤ Nat.clog 2 (2+p.k)) (w : p.s.w = componentBits p.k) :
    RepairCaps p (widthGain p * z) := by
  have seed : Rel p z (spike (60*p.k)) 0 0 := a.seed
  obtain ⟨s,i,_⟩ := repair_errors seed
  have hx : (1:ℝ) ≤ 2^(16*p.k) := one_le_pow₀ (by norm_num)
  have b := Major.start p.k a.spatial (zero_le_one.trans hx) le_rfl
  have m := b.space.batch (by positivity) (scale_reserve p.k)
  have sol : Rel p ((2:ℝ)^(16*p.k)) (solverPeak p) 1 4 := (m.plus m).response
  have sc := Major.start p.k a.spatial s.nn (((a.tol s (by decide) (by decide)).trans a.tiny).trans hx)
  have ic := Major.start p.k a.spatial i.nn (((a.tol i (by decide) (by decide)).trans a.tiny).trans hx)
  have t := Major.start p.k a.spatial (by unfold spike; positivity : 0 ≤ spike (61*p.k))
    ((spike_le _).trans hx)
  refine ⟨lg,w,(Major.start p.k a.spatial seed.base le_rfl).space.nn,?_,?_⟩
  · exact (a.high (sc.plus sol) (by decide) (by decide)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact (a.high ((ic.plus sol.twice.space).plus t.twice).lifted (by decide) (by decide)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms repair
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale.Room
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
