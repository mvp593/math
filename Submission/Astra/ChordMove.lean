/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordLin
import Submission.Astra.ChordData
import Submission.Astra.LiftData
namespace Astra.Chord
open CatalanMeasure.GenD.Signed.RouteI AnchorE2 AnchorE2Core TerminalC T4Instance T4LeafDefs Measure270
  CompletedGas CapFields CapSourceData UnsignedInstance ShiftGNum RowCert RowCertMoved
  CatalanMeasure.Signed.ChebSquare OAI.InternalCatalan
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

abbrev amended := trialSeqOf movedA (2^40)
abbrev extra := trialSeqOf boost (2^40)

theorem support : ∀ k, 161 ≤ k → amended k = 0 := by
  intro k hk
  exact trialSeqOf_support movedA (2^40) (k := k) (by rw [mlen]; omega)

theorem amended_eq (k : ℕ) : amended k = Astra.Lift.amended k + extra k := by
  rw [show amended = movSeq movedA DH from rfl, movedA_eq, ← movSeq_addZ]; rfl

/-- Convert the reward to a signed perturbation of the trial moments. -/
theorem centered (x : ℝ) : reward x = 5748/100000000 - 2 * barrierTrialT extra x := by
  have eq : smulL (-2) (chebPoly 0 (weightsOf Lc boost)) = smulL Lc coeff := by decide +kernel
  have hlen : boost.length = 24 := by decide +kernel
  have dv : ∀ j < boost.length, ((j:ℤ)+1) ∣ Lc := by
    intro j hj
    simpa using Lc_div (j+1) (by omega) (by omega)
  have h : (Lc:ℝ) * evalZ coeff x = -2 * ((2:ℝ)^40 * Lc) * barrierTrialT extra x := by
    rw [← evalZ_smulL,← eq,evalZ_smulL,evalZ_cheb_sum _ _ dv]
    unfold barrierTrialT
    rw [tsum_eq_sum (s := Finset.range boost.length) (by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [show extra (j+1) = 0 from trialSeqOf_support _ _ (by omega),zero_mul,zero_div])]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [extra,trialSeqOf,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    push_cast; ring
  have hp : (0:ℝ) < Lc := by exact_mod_cast Lc_pos
  unfold reward
  apply mul_left_cancel₀ hp.ne'
  linarith only [h]

theorem fields (τ x : ℝ) (hx : x ∈ CapSource.rowDom) :
    fRm amended da1S dv0S dv1S τ x = fRm Astra.Lift.amended da1S dv0S dv1S τ x + reward x - 5748/100000000 := by
  have hu : |x| ≤ 1 := by
    rw [abs_le]; rcases hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith
  have eq : (fun k => amended k + τ * da1S k) =
      (fun k => (Astra.Lift.amended k + τ * da1S k) + extra k) := by
    funext k; rw [amended_eq]; ring
  have h1a : ∀ k, 161 ≤ k → da1S k = 0 := nearData.ha1
  obtain ⟨_,_,h1⟩ := finsupp_moment (w := fun k => Astra.Lift.amended k + τ * da1S k) (K := 161)
    (fun k hk => by rw [Astra.Lift.support k hk, h1a k hk, mul_zero, add_zero])
  obtain ⟨_,_,h2⟩ := finsupp_moment (w := extra) (K := 161) (fun k hk => by
    have h := amended_eq k
    rw [support k hk, Astra.Lift.support k hk] at h; linarith)
  unfold fRm
  rw [eq, T_add' h1 h2 hu, centered]; ring

#print axioms fields
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
