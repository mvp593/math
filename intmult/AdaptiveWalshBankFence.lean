/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankPeaks
import AdaptiveWalshStrokeFence

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open AstraPredict.Pencil.Film
noncomputable section
set_option maxHeartbeats 370000

def savedScale (p : Parent) (B : ℝ) := ceilingAt p.k (span p) B 4 30
def panelScale (p : Parent) (B : ℝ) := ceilingAt p.k (span p) B 4 36

variable {p : Parent} {B z D T : ℝ}

theorem Room.fence (a : Room p.k (span p) B z D T) (hk : 1 ≤ p.k)
    (h : CoeffCap p.k (reserve p.k)) :
    Fence p (savedScale p B) (reserve p.k) (span p * z) (panelScale p B) ∧
    Peaks p (2 * panelScale p B) (span p * z) D := by
  have s := a.atScale 4 30
  have f := a.atScale 4 36
  have q := a.peaks f.twice
  have e := a.seed.smaller (by positivity : (0:ℝ) ≤ 1/2^(70*p.k))
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have t := a.reset (e.space.plus (film_cost e)) (by decide) (by decide)
  have nn : 0 ≤ reserve p.k := by unfold reserve; positivity
  have b := (s.batch nn le_rfl).plus t
  have lim : (2:ℝ)^(16*p.k) ≤ limit p.k := pow_le_pow_right₀ (by norm_num) (by omega)
  have d := a.small.trans lim
  refine ⟨⟨s.nn,(Major.start p.k a.spatial e.base le_rfl).space.nn,h,?_,
    ⟨q.gather.trans d,q.middle.trans d,q.total.trans d⟩,?_,q.panel.trans d⟩,q⟩
  · rw [prefixPeak,degreeWord,scheduledDescending_length,mul_comm]
    exact ((b.batch (by positivity) (horner_reserve p.k)).grow le_rfl (by decide : 33 ≤ 36)).le
  · refine (add_le_add ((a.cap (s.twice.batch nn le_rfl) (by decide) (by decide)).trans a.small)
      (q.total.trans a.small)).trans ?_
    rw [← two_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms Room.fence
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
