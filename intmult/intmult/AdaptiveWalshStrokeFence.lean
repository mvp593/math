/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeStrength

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 1024

def errorPer (P : Parent) (ε : ℝ) := localCost P (massBound P.k) (axisBound P.k) ε

def intercept (P : Parent) (S C ε : ℝ) := C*S + (unitError P + errorPer P ε)

def prefixPeak (P : Parent) (S C ε : ℝ) (d : ℕ) :=
  intercept P S C ε * ((walshQueryCount P.k : ℝ)+1)^d

def degreeWord (k : ℕ) := scheduledDescending (walshWindowDegree k)

structure Fence (P : Parent) (S C ε F : ℝ) : Prop where
  saved : 0 ≤ S
  eps : 0 ≤ ε
  coeff : CoeffCap P.k C
  peak : prefixPeak P S C ε (degreeWord P.k).length ≤ F
  caps : Caps P (2*F) ε
  inject : C*(2*S) + sweepPeak P (2*F) ε ≤ limit P.k
  finish : 2*F ≤ limit P.k

variable {P : Parent} {S C ε F : ℝ} (h : Fence P S C ε F)

include h

theorem Fence.positive : 0 ≤ C ∧ 0 ≤ errorPer P ε ∧ 0 ≤ intercept P S C ε ∧ 0 ≤ F := by
  have hc := (norm_nonneg _).trans (h.coeff 0)
  have he := h.eps
  have hs := h.saved
  have hd : 0 ≤ errorPer P ε := by
    unfold errorPer localCost sweepCost chargedCost freeCost mixCost delta axisBound massBound unitError lineCost
    positivity
  have hi : 0 ≤ intercept P S C ε := by unfold intercept unitError; positivity
  exact ⟨hc,hd,hi,le_trans (by unfold prefixPeak; positivity) h.peak⟩

theorem Fence.initial : C*(2*S) ≤ limit P.k := by
  have he := h.eps
  have hf := h.positive.2.2.2
  have hh : 0 ≤ halfPeak P (2*F) ε := by
    unfold halfPeak initPeak rowPeak visitPeak massBound commonPeak amplitude lineCost sumPeak
    positivity
  have p := (peaks_nonneg P (show 0 ≤ 2*F by positivity) he).2
  exact (le_add_of_nonneg_right (show 0 ≤ sweepPeak P (2*F) ε by unfold sweepPeak freeTotal; positivity)).trans h.inject

variable (c : Calls P) (src : CoreSource) (s : Panel P)

theorem Fence.turn (hs : Strong s S) (x : Panel P) (n : ℕ) (d : ℕ) (hd : d ≤ (degreeWord P.k).length)
    (hx : Strong x (prefixPeak P S C ε d)) (r : SweepReplies c src x n ε) :
    (∀ v, Fits v s n (sweep c src x n) ∧ SweepReady v c src x n (massBound P.k) (axisBound P.k) ε) ∧
    Strong (stepR c src s x n) (prefixPeak P S C ε (d+1)) := by
  obtain ⟨hc,_,hi,hf⟩ := h.positive
  have hq : (1:ℝ) ≤ (walshQueryCount P.k : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hxf : Strong x F := fun v => (hx v).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq hd) hi).trans h.peak)
  have work v := sweep_safe v c src x n (by positivity : 0 ≤ 2*F) h.eps
    (Strong.small v x hxf) r h.caps
  have fit (v : View P) : Fits v s n (sweep c src x n) := by
    intro z
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ((work v).2 v.w v.b z)) h.inject)
    rw [norm_mul]
    exact mul_le_mul (h.coeff n) (Strong.small v s hs v.w v.b z) (norm_nonneg _) hc
  refine ⟨fun v => ⟨fit v,(work v).1⟩,?_⟩
  intro v
  have err := (one_step v s c src x n (fit v)).trans (add_le_add le_rfl
    (local_gap v c src (B := massBound P.k) (L := axisBound P.k)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg _))
      h.eps x n (work v).1))
  refine (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add err
    (affine_strength v s x hs hx h.coeff n)) ?_)
  have more : intercept P S C ε ≤ prefixPeak P S C ε d :=
    le_mul_of_one_le_right hi (one_le_pow₀ hq)
  change unitError P + errorPer P ε + ((walshQueryCount P.k : ℝ) * prefixPeak P S C ε d + C*S) ≤ _
  rw [show prefixPeak P S C ε (d+1) = prefixPeak P S C ε d * ((walshQueryCount P.k : ℝ)+1) by
    rw [prefixPeak,prefixPeak,pow_succ,mul_assoc]]
  unfold intercept at more
  linarith only [more]

#print axioms Fence.turn
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
