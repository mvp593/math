/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTurnTrace

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 450000
variable {P : Parent} {o : Ops P} {S C D ε F : ℝ} (law : SweepLaw o)
    (f : Fence P S C ε F) (enc : Enclosed P (2*F) D ε)
    (c : Calls P) (src : CoreSource) (saved : P.Bank) (hs : Strong (read saved) S)
include law f enc hs

theorem turn_fold (l : List ℕ) (x : P.Bank) (y : View P → Sheet P) (d : ℕ) (E : ℝ)
    (len : d+l.length ≤ (degreeWord P.k).length) (hx : Strong (read x) (prefixPeak P S C ε d))
    (near : ∀ v, gap v (read x) (y v) ≤ E) (pending : Pending D ε (logs o c src saved l x)) :
    let z := l.foldl (Lookup.advance P (driver o c) src saved) x
    Cleared D ε (logs o c src saved l x) ∧ Strong (read z) F ∧
    ∀ v, gap v (read z) (l.foldl (stepQ (extract v (read saved))) (y v)) ≤
      scheduledHornerBudget (walshQueryCount P.k) (unitError P + errorPer P ε) l E := by
  induction l generalizing x y d E with
  | nil =>
    refine ⟨?_,?_,near⟩
    · change Cleared D ε []; simp [Cleared]
    · have hq : (1:ℝ) ≤ (walshQueryCount P.k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact fun v => (hx v).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (by simpa using len)) f.positive.2.2.1).trans f.peak)
  | cons n l ih =>
    rw [logs_cons] at pending ⊢
    have hq : (1:ℝ) ≤ (walshQueryCount P.k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have bound : Strong (read x) F := fun v => (hx v).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq ((Nat.le_add_right d _).trans len)) f.positive.2.2.1).trans f.peak)
    obtain ⟨ok,_,small,err⟩ := law enc c src saved x n (fun v => Strong.small v _ bound) pending.split.1
    obtain ⟨strong,localErr⟩ := turn f saved x _ n d hs hx small err
    have t := ih (Lookup.advance P (driver o c) src saved x n)
      (fun v => stepQ (extract v (read saved)) (y v) n) (d+1)
      ((walshQueryCount P.k:ℝ)*E + (unitError P + errorPer P ε)) (by simp only [List.length_cons] at len; omega)
      strong (fun v => (step_gap v _ (read x) _ (y v) n).trans (add_le_add
        (mul_le_mul_of_nonneg_left (near v) (Nat.cast_nonneg _)) (localErr v))) pending.split.2
    exact ⟨ok.append t.1,t.2⟩

def resultBank (o : Ops P) (c : Calls P) (src : CoreSource) (x : P.Bank) :=
  (degreeWord P.k).foldl (Lookup.advance P (driver o c) src x) (Forecast.seed P x)

theorem numerator_bound (pending : Pending D ε (tasks o c src saved)) :
    Cleared D ε (tasks o c src saved) ∧ Strong (read (resultBank o c src saved)) F ∧
      ∀ v, gap v (read (resultBank o c src saved))
        (numeratorQ (extract v (read saved)) (numeratorCoeff P.k) (walshWindowDegree P.k)) ≤
        rad P.k (unitError P + errorPer P ε) (unitError P) := by
  rw [tasks_eq] at pending ⊢
  obtain ⟨fits,seed⟩ := seed_strength _ hs f.coeff f.initial
  refine turn_fold law f enc c src saved hs (degreeWord P.k) (Forecast.seed P saved)
    (fun v => seedQ v (read saved)) 0 (unitError P) (by simp) ?_ (fun v => seed_gap v _ (fits v)) pending
  intro v
  refine (seed v).trans ?_
  simp only [prefixPeak,pow_zero,mul_one,intercept]
  exact add_le_add le_rfl (le_add_of_nonneg_right f.positive.2.1)

#print axioms numerator_bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
