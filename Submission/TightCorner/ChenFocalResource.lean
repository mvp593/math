/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalCertificate
import Submission.TightCorner.ChenFocalEvent
import Submission.TightCorner.ChenResidualExcess

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- Chen's pointwise resource charge on a listed slice. The old-stream data are
parameters, equal to the realized incoming path and lower competition on the
slice. Neither of these equalities restricts the law to listed outcomes. -/
theorem chen_focal_resource {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (s : ChenDCTop n) (U Y : Finset (Fin n)) (hYU : Y ⊆ U) (hY : ∀ y ∈ Y, y ∉ M.closure ∅)
    (o : {i // i ∉ U} → ChenDCSeed) (b : Fin U.card → ChenDCSeed)
    (D C T : ℕ → Set (Fin n)) (h : ℕ) (ε : Fin 2)
    (hD : D h ⊆ (recordDMask (chenFocalSeed s U o b) ∩ U : Finset (Fin n)))
    (hC : C h ⊆ recordCMask (chenFocalSeed s U o b))
    (hAvoid : ∀ x ∈ Y, x ∈ recordDMask (chenFocalSeed s U o b) ∪
        recordCMask (chenFocalSeed s U o b) → x ∈ D h ∪ C h)
    (F : ℤ → Set (Fin n)) (L : ParityWindow (activation h) ε → Set (Fin n))
    (hF : guardedPath M hE kappa D C h = F)
    (hL : (fun b : ParityWindow (activation h) ε => lowerCompetition M hE kappa D C T b.val.val h) = L) :
    let a := activation h
    let label := groupLabel U
    let Yloc := Finset.univ.filter (fun i => label i ∈ Y)
    let Q := chenFixedRoleFamily M F L label Yloc
    let err := chenResidualExcess Q (chenFocalRoleEvent b)
    let sigma := safeLayerStatistic M hE kappa D C T h (Y : Set (Fin n)) (D h) ε
    let j₀ := natRank M (nominalPath M hE kappa D C h a)
    let z := nominalRankStatistic M hE kappa D C T h (Y : Set (Fin n)) (D h ∪ C h) ε
    (sigma : ℝ) + (j₀ : ℝ) / 4 ≤ (K : ℝ) * z + (mu : ℝ) * ((D h).ncard / (kappa : ℝ)) + err := by
  classical
  intro a label Yloc Q err sigma j₀ z
  have hU : D h ⊆ (U : Set (Fin n)) := fun x hx => (Finset.mem_inter.mp (hD hx)).2
  obtain ⟨G, r, R, hR, hgen, hw, hres, _, hbudget, hactivation, hwcard, hsafe, _⟩ :=
    chen_actual_focal_certificate M hE kappa (by norm_num [kappa]) D C T h U Y hYU hY hU
      (D h) Subset.rfl ε
  rw [hF, hL] at hR
  have hrole : chenFocalRoleEvent b r R := chenFocalRoleEvent_of_masks s U o b r R
    (fun i hi => (Finset.mem_inter.mp (hD (hgen i hi))).1)
    (fun i hi hmask => (hw i hi).2 (hAvoid _ (hw i hi).1 hmask))
    (fun i hi => by
      rcases (hres i hi).2 with hd | hc
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp (hD hd)).1
      · exact Finset.mem_union_right _ (hC hc))
  have hc := chen_residual_resource r R (sigma : ℝ) err (by exact_mod_cast hsafe)
    (chenRoleExcess_le_residualExcess (F := Q) hR hrole)
  have hcard := recordSixRoleAssignmentClass_four_card r 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (chenRoleGenerators r).card = _ at hcard
  have hb : ((chenRoleGenerators r).card : ℝ) ≤ (D h).ncard / (kappa : ℝ) := by
    apply (le_div_iff₀ (by norm_num [kappa] : 0 < (kappa : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast hbudget
  have hcharge := mul_le_mul_of_nonneg_left hb (by norm_num [mu] : 0 ≤ (mu : ℝ))
  push_cast [hcard] at hcharge
  have hj : (recordSixRoleAssignmentClass r 1).card = j₀ := hactivation
  have hz : (recordSixRoleAssignmentClass r 5).card = z := hwcard
  rw [hj, hz] at hc
  rw [hj] at hcharge
  exact hc.trans (add_le_add (add_le_add le_rfl hcharge) le_rfl)

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
