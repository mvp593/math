/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedForm
import AdaptiveWalshStrokeSeeded
import AdaptiveWalshStrokeSetup
import AdaptiveWalshStrokeEnvelope
import AdaptiveWalshStrokeThinBits
import AdaptiveWalshStrokeEnvelopeRate

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice Filter NativeSite.AstraMint.WalshStrokeThinBits NativeSite.AstraMint.WalshStrokeEnvelopeRate
open private degree from AdaptiveWalshScheduledChecks
open private markSlice from AdaptiveWalshMomentFold
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 820000

abbrev forwardTime (p : Parent) := (walshBatchWidth p.k + 1)^9*p.volume

def forwardBudget (C d : ℕ) (p : Parent) :=
  walshSeededSweepBudget p.k (sites p) (strokeBits p.k)
    (walshShiftCount p.k) (walshRepairChecks p.k) (C*(walshWireScale p.k+1)^d)
    (size (walshPerDegreeGenerated p.k)) (walshShiftCount p.k*(sites p*(384*p.k+24)+2)+1)

theorem forward_bound (C d : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ p : Parent,
    p.k = k → 2^(p.k/2) ≤ count (A p.k) p.s →
    (forwardBudget C d p).1 ≤ walshStrokeEnvelopeRateK * forwardTime p ∧
    (forwardBudget C d p).2 ≤ walshStrokeEnvelopeRateK * p.volume := by
  filter_upwards [stroke_setup C d,strokeBits_eventually_le] with k hs hb p eq low
  subst k
  have h := hs p rfl low
  have hm := (vol_dims p).1
  have hr := (physical_positive p).2.1
  have hv := (vol_dims p).2.1
  have r := walshStrokeEnvelopeRate_repairChecks p.k (sites p) (strokeBits p.k) p.volume
    (C*(walshWireScale p.k+1)^d) (size (walshPerDegreeGenerated p.k)) hv
    ((Nat.le_add_right ..).trans h) ((Nat.le_add_left ..).trans h) (strokeBits_le_cube p.k)
  have a := StrokeEnvelope.envelope p.k (sites p) (strokeBits p.k) (walshShiftCount p.k)
    (walshRepairChecks p.k) (C*(walshWireScale p.k+1)^d) (size (walshPerDegreeGenerated p.k))
    _ p.volume hm hr (Nat.div_le_self ..) hb (site_volume p) le_rfl
  unfold forwardTime
  rw [← Nat.mul_assoc]
  exact ⟨a.1.trans r.1,a.2.trans r.2⟩

/-- Use the single generator on all parents before choosing the cutoff.
No assumption on an externally supplied coefficient bank or width. -/
theorem forward_sweep : ∃ k₀ : ℕ, ∀ {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank),
    (∀ i, k₀ ≤ (P i).k) → (∀ i, 2^((P i).k/2) ≤ count (A (P i).k) (P i).s) →
    BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
      (fun i => send (seedInput (P i),tally (P i).k,packedBank (gather (P i) (x i))))
      (fun i => send (List.ofFn fun l : Check (P i).k =>
        markSlice (gather (P i) (formed (x i)) (degree l)))) := by
  let U := Σ p : Parent, p.Bank
  obtain ⟨C,d,run⟩ := strokeSeeded (fun u : U => u.1.k) (fun u => sites u.1)
    (fun u => gather u.1 u.2)
  obtain ⟨k₀,h₀⟩ := eventually_atTop.1 (forward_bound C d)
  refine ⟨k₀,?_⟩
  intro I P x hP low
  simp only [walshMomentPackedBank_size] at run
  simp_rw [formed_packed]
  have task := run.on (fun i => (⟨P i,x i⟩ : U))
  have rate i := h₀ _ (hP i) (P i) rfl (low i)
  refine task.bound (walshStrokeEnvelopeRateK+1) (walshStrokeEnvelopeRateK+1) ?_ ?_
  · intro i
    change (forwardBudget C d (P i)).1+1 ≤ _
    rw [Nat.succ_mul,Nat.mul_succ]
    have := (rate i).1
    omega
  · intro i
    change (forwardBudget C d (P i)).2+1 ≤ _
    rw [Nat.succ_mul,Nat.mul_succ]
    have := (rate i).2
    omega

#print axioms forward_bound
#print axioms forward_sweep
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
