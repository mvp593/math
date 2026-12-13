/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictScan
import AdaptiveWalshAstraPredictRoute

/-! The actual Horner branch fits a constant number of banks. The time
invoice per such marker is O(shiftCount * volume), not an unproved O(volume).
This is amortized by the query/shift children of that very same pass. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitSpace Filter Route
open private paid from AdaptiveWalshAstraPredictOpen
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024

def Run (p : Parent) (cmd : Cmd) (K : ℕ) (x y : Tree) :=
  ∀ env r b, DeckCap b r → BoundedFits env cmd (pile 0 x r) (pile 0 y r)
    (K*(walshShiftCount p.k+1)*p.volume) (b+K*p.volume) (K*p.volume)

variable {p : Parent} {c d : Cmd} {B C : ℕ} {x y z : Tree}

theorem Run.join (h : Run p c B x y) (g : Run p d C y z) : Run p (c.join d) (B+C+2) x z := by
  intro e r b hr
  have hv := volume_pos p
  have a := h e r b hr
  have f := g e r b hr
  have h₁ : B*p.volume+1 ≤ (B+C+2)*p.volume := by simp only [Nat.add_mul]; omega
  have h₂ : C*p.volume ≤ (B+C+2)*p.volume := by simp only [Nat.add_mul]; omega
  have u := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le h₁) b) le_rfl).join
    (f.mono le_rfl (Nat.add_le_add_left h₂ b) h₂) h₁
  exact u.mono (by ring_nf; omega) le_rfl le_rfl

theorem Run.keep (h : Run p c B x y) (bound : z.count ≤ C*p.volume) :
    Run p (keep c) (B+C+7) (.fork x z) (.fork y z) := by
  intro e r b hr
  have hv := volume_pos p
  have g := keep_fit (h e _ _ (hr.pile 0 z))
  exact g.mono (by ring_nf; omega) (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)

private theorem clock {v m a s b : ℕ} (hv : 1 ≤ v) (hm : m ≤ v) (ha : a ≤ 70*v) (hb : b ≤ 6000*s) :
    m + (16384*b+8)*a + 1 ≤ 7000000000*(s+1)*v := by
  have t := Nat.mul_le_mul (show 16384*b+8 ≤ 99000000*(s+1) by omega) ha
  ring_nf at t ⊢; omega

theorem apply_task (mode : Mode) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ c : Cell, Good c.p k → Run c.p cmd K (input mode c) (out mode c) := by
  obtain ⟨d,C,cmd,A,h⟩ := scan mode
  refine ⟨cmd,A*7000000000,?_⟩
  filter_upwards [paid C d,shifts_eventual] with k hC hS c g e r b hr
  have h₁ := hC c.p g.eq g.low
  have h₂ := area_le mode c (by rw [g.eq]; exact hS)
  have hv := volume_pos c.p
  have t := clock hv h₁ h₂ (short mode c.atPin)
  have w : max (C*(c.p.k+1)^d+size (banks c)) (16392*area mode c) + 1 ≤ 7000000000*c.p.volume := by
    have := banks_le c; omega
  have a := Nat.mul_le_mul_left A t
  have s := Nat.mul_le_mul_left A w
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at a
  rw [← Nat.mul_assoc] at s
  exact (h c e r b hr).mono a (Nat.add_le_add_left s b) s

#print axioms apply_task
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
