/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexContributions

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
open private halfCount from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 450000
variable {P : Parent} {o : Ops P} {U D ε : ℝ}

def ChargedLaw (o : Ops P) := ∀ {U D ε : ℝ}, Enclosed P U D ε →
  ∀ (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ), Quiet x U →
  ∀ (i : Film.Index P.k) (q : Query P.k),
    Adds o c src saved x D ε (common n i.val q) (chargedTerm x i q) (visitPeak P U ε)
      (chargedCost P (massBound P.k) ε)

def FreeLaw (o : Ops P) := ∀ {U D ε : ℝ}, Enclosed P U D ε →
  ∀ (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ), Quiet x U →
  ∀ g : Rect P.k, Adds o c src saved x D ε (sides n g) (freeTerm x g) (freePeak P U ε)
    (freeCost P (massBound P.k) (axisBound P.k) ε)

def bodyPeak (P : Parent) (U ε : ℝ) := (chargedRectCount P.k : ℝ)*rowPeak P U ε + freeTotal P U ε

def bodyCost (P : Parent) (ε : ℝ) := sweepCost P.k (chargedCost P (massBound P.k) ε)
    (freeCost P (massBound P.k) (axisBound P.k) ε)

theorem rectangles (a : ChargedLaw o) (b : FreeLaw o) (e : Enclosed P U D ε)
    (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ) (hx : Quiet x U) :
    Adds o c src saved x D ε (Forecast.body P.k n) (increments x) (bodyPeak P U ε) (bodyCost P ε) := by
  have hu := e.hu
  have he := e.he
  have hm : 0 ≤ visitPeak P U ε := by unfold visitPeak massBound commonPeak amplitude lineCost sumPeak; positivity
  have hr : 0 ≤ rowPeak P U ε := by unfold rowPeak; positivity
  have hf := (peaks_nonneg P hu he).2
  have rows := batch (List.finRange (chargedRectCount P.k)) (fun i => chargedAt P.k n i.val)
    (fun i v => ((scheduledChargedEntries P.k).map (fun q => chargedTerm x i q v)).sum) hr
    (fun i _ => batch (scheduledChargedEntries P.k) (common n i.val) (chargedTerm x i) hm
      (fun q _ => a e c src saved x n hx i q))
  have eq : (List.finRange (chargedRectCount P.k)).flatMap (fun i => chargedAt P.k n i.val) =
      Tape.charged P.k n := by
    have t : (List.finRange (chargedRectCount P.k)).map Fin.val = List.range (chargedRectCount P.k) := by simp
    rw [Tape.charged,← t,List.flatMap_map]
  rw [eq,List.length_finRange] at rows
  exact rows.append (batch (freeList P.k) (sides n) (freeTerm x) hf (fun g _ => b e c src saved x n hx g))
    (mul_nonneg (Nat.cast_nonneg _) hr) (mul_nonneg (Nat.cast_nonneg _) hf)

#print axioms rectangles
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
