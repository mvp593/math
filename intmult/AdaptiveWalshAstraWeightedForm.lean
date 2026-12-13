/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedPad

/-! End-to-end uniform physical formation. No marked record, weight,
column, program index or check result is passed as auxiliary data. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 1100000
variable {p : Parent}

def sweepBudget (C d D e : ℕ) (p : Parent) :=
  walshSeededSweepBudget p.k (sites p) (D*(walshWireScale p.k+1)^e)
    (walshShiftCount p.k) (walshRepairChecks p.k) (C*(walshWireScale p.k+1)^d)
    (size (walshPerDegreeGenerated p.k))
    (walshShiftCount p.k*(sites p*(384*p.k+24)+2)+1)

abbrev routePrice (p : Parent) := (walshShiftCount p.k+1)*p.volume
abbrev padCtl (p : Parent) := (tally (padding p),seedInput p)
abbrev input₀ (x : p.Bank) := ((seedInput p,tally p.k,gatherInput x),padCtl p)
abbrev ctrl₁ (p : Parent) := tally (slabs p)
abbrev ctrl₂ (p : Parent) := (tally (walshShiftCount p.k),tally (slabs p))
abbrev ctrl₃ (p : Parent) := (tally (walshShiftCount p.k*slabs p),tally (cells p))
abbrev formInput (x : p.Bank) := (ctrl₁ p,ctrl₂ p,ctrl₃ p,input₀ x)

theorem seed_controls (p : Parent) :
    size (seedInput p) ≤ 8*p.volume ∧ size (tally p.k) ≤ 3*p.volume ∧
    size (padCtl p) ≤ 12*p.volume ∧ p.volume ≤ routePrice p := by
  obtain ⟨_,h,_,_,hk,hs⟩ := seed_size p
  have hp := (vol_dims p).2.1
  have hc : size (padCtl p) = size (tally (padding p))+size (seedInput p)+1 := size_prod _
  rw [size_tally (tally p.k),tally_length]
  exact ⟨hs,by omega, by omega, Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

theorem scatter_controls (p : Parent) :
    size (ctrl₁ p)+size (ctrl₂ p)+size (ctrl₃ p) ≤ 24*p.volume := by
  have h := scatter_size (p := p) (fun _ => 0)
  have e (x : p.Bank) : size (scatterInput x) = size (ctrl₁ p)+
      (size (ctrl₂ p)+(size (ctrl₃ p)+size (packedBank (gather p x))+1)+1)+1 := by
    simp only [scatterInput,ctrl₁,ctrl₂,ctrl₃,size_prod]
  rw [e] at h; omega

variable {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank)

theorem packed_task (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2+(P i).k)) :
    ∃ C d D e : ℕ,
      BoundedTask (fun i => routePrice (P i)+(sweepBudget C d D e (P i)).1)
        (fun i => (P i).volume+(sweepBudget C d D e (P i)).2)
        (fun i => send (input₀ (x i)))
        (fun i => send (packedBank (gather (P i) (formed (x i))))) := by
  obtain ⟨C,d,D,e,sweep⟩ := formed_sweep P x hlog
  refine ⟨C,d,D,e,?_⟩
  simp only [walshMomentPackedBank_size] at sweep
  have prep := ((gather_task P x).right (fun i => send (tally (P i).k))).right
    (fun i => send (seedInput (P i)))
  have run := (((prep.compose sweep).left (fun i => send (padCtl (P i))))).compose (pad_task P x)
  refine run.bound 16 32 ?_ ?_
  all_goals
    intro i
    obtain ⟨hs,ht,hc,hv⟩ := seed_controls (P i)
  · change size (seedInput (P i))+(size (tally (P i).k)+routePrice (P i))+
      (sweepBudget C d D e (P i)).1 + (P i).volume + 1 ≤ _
    omega
  · change max (max ((P i).volume + size (tally (P i).k) + size (seedInput (P i)))
      (sweepBudget C d D e (P i)).2 + size (padCtl (P i))) (P i).volume + 1 ≤ _
    omega

theorem form_task (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2+(P i).k)) :
    ∃ C d D e : ℕ,
      BoundedTask (fun i => routePrice (P i)+(sweepBudget C d D e (P i)).1)
        (fun i => (P i).volume+(sweepBudget C d D e (P i)).2)
        (fun i => send (formInput (x i)))
        (fun i => send ((P i).words (formed (x i)))) := by
  obtain ⟨C,d,D,e,run⟩ := packed_task P x hlog
  refine ⟨C,d,D,e,?_⟩
  have prep := ((run.right (fun i => send (ctrl₃ (P i)))).right
    (fun i => send (ctrl₂ (P i)))).right (fun i => send (ctrl₁ (P i)))
  refine (prep.compose (scatter_task P (fun i => formed (x i)))).bound 28 28 ?_ ?_
  all_goals
    intro i
    have hc := scatter_controls (P i)
    have hv := (seed_controls (P i)).2.2.2
  · change size (ctrl₁ (P i)) + (size (ctrl₂ (P i)) + (size (ctrl₃ (P i)) +
      (routePrice (P i)+(sweepBudget C d D e (P i)).1)))+routePrice (P i)+1 ≤ _
    omega
  · change max ((P i).volume+(sweepBudget C d D e (P i)).2 +
      size (ctrl₃ (P i))+size (ctrl₂ (P i))+size (ctrl₁ (P i))) (P i).volume + 1 ≤ _
    omega

#print axioms packed_task
#print axioms form_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
