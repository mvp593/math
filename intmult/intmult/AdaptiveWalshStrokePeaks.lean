/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeChargeSafe
import AdaptiveWalshStrokeLocalError

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private halfCount from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)

def initPeak (k : ℕ) (U : ℝ) := ‖(halfCount k : ℂ)‖ * U + 1

def rowPeak (P : Parent) (U ε : ℝ) := (scheduledChargedEntries P.k).length * visitPeak P U ε

def halfPeak (P : Parent) (U ε : ℝ) := initPeak P.k U + (chargedRectCount P.k : ℝ) * rowPeak P U ε

def sweepPeak (P : Parent) (U ε : ℝ) := halfPeak P U ε + freeTotal P U ε

structure Caps (P : Parent) (U ε : ℝ) : Prop where
  gather : sumPeak P.k U ≤ limit P.k
  middle : mixPeak P U ε ≤ limit P.k
  total : sweepPeak P U ε ≤ limit P.k

structure SweepReplies (ε : ℝ) : Prop where
  common : ∀ i q, q ∈ scheduledChargedEntries P.k → CommonReplies c src x n i q ε
  free : ∀ f ∈ freeList P.k, FreeReplies c src x n f ε

def RowOK (ε : ℝ) (a : Panel P) (i : Index P.k) :=
  ∀ p q s, scheduledChargedEntries P.k = p ++ q :: s →
    VisitOK v c src x n i q (p.foldl (visits c src x n i) a) ε

theorem half_safe {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (rep : SweepReplies c src x n ε) (cap : Caps P U ε) : StartFits v x ∧
    (∀ l i r, List.finRange (chargedRectCount P.k) = l ++ i :: r →
      RowOK v c src x n ε (l.foldl (chargeR c src x n) (startR x)) i) ∧
    Small v (halfway c src x n) (halfPeak P U ε) := by
  have hv : 0 ≤ visitPeak P U ε := by unfold visitPeak massBound commonPeak amplitude lineCost sumPeak; positivity
  have hr : 0 ≤ rowPeak P U ε := by unfold rowPeak; positivity
  have half : halfPeak P U ε ≤ limit P.k :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (peaks_nonneg P hu he).2)).trans cap.total
  have init : initPeak P.k U ≤ limit P.k :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr)).trans half
  have start w b z := mac_range (halfCount P.k) _ 0 le_rfl (hx w b z)
    (le_of_eq (show ‖value P.k 0‖ = 0 by rw [value_zero,norm_zero]))
    (by rw [add_zero]; exact (le_add_of_nonneg_right zero_le_one).trans init)
  have small : Small v (startR x) (initPeak P.k U) := by
    intro w b z; simpa only [startR,initPeak,add_zero] using (start w b z).2
  refine ⟨fun z => (start v.w v.b z).1,?_⟩
  unfold halfPeak halfway
  have bound := range_fold (List.finRange (chargedRectCount P.k)) (chargeR c src x n) (Small v)
    (RowOK v c src x n ε) _ _ _ _ hr small (show initPeak P.k U +
      (List.finRange (chargedRectCount P.k)).length * rowPeak P U ε ≤ limit P.k by
      rw [List.length_finRange]; exact half)
  rw [List.length_finRange] at bound
  refine bound ?_ (by unfold initPeak; positivity)
  intro a i _ Y hy ha fit
  rw [chargeR,addCharged,dite_eq_left i.isLt]
  exact range_fold _ (visits c src x n i) (Small v) (fun t q => VisitOK v c src x n i q t ε)
    a Y _ _ hv ha fit (fun t q hq Z _ => visit_range v c src x n i q hu he hx cap.gather
      (rep.common i q hq) t Z) hy

theorem sweep_safe {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (rep : SweepReplies c src x n ε) (cap : Caps P U ε) :
    SweepReady v c src x n (massBound P.k) (axisBound P.k) ε ∧ Small v (sweep c src x n) (sweepPeak P U ε) := by
  obtain ⟨a,b,d⟩ := half_safe v c src x n hu he hx rep cap
  have hp : 0 ≤ halfPeak P U ε := by
    unfold halfPeak initPeak rowPeak visitPeak massBound commonPeak amplitude lineCost sumPeak
    positivity
  obtain ⟨f,s⟩ := free_safe v c src x n hu he hx cap.middle rep.free hp d cap.total
  exact ⟨⟨a,b,f⟩,s⟩

#print axioms sweep_safe
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
