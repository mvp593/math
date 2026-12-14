/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Block
import Submission.Marked.TabMain
import Submission.Marked.Marked
import Submission.Marked.Run14
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_Moment16
namespace Distinct67.MarkedPF
theorem moment16 : MomentHyp B16.base16 D.cert :=
  Raw.momentHyp_of_raw (Raw.RawOK.of_slices Raw.jj_slice Raw.aj_slice Raw.aa_slice Raw.detJ_slice Raw.detA_slice
    Raw.detMarked_slice Raw.norm_ok)
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_Moment16
section Src_Distinct67_MarkedPF_RunOK
namespace Distinct67.MarkedPF
set_option maxHeartbeats 4000000
theorem loc_meta_ok :
    D.cert.DL % 400 = 0 ∧
    LB.lintLenOK D.cert.Lint D.cert.Gs.length = true ∧
    pwOKDiff D.cert.DL D.cert.wid = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem out_loc2_eq : blockOut D.cert (D.blocks.getD 5 default) = D.loc2Lit := by
  have hall := List.all_eq_true.mp (checkStatic_blocks D.cert bpLit eiLit cert_static_ok)
  have hmem : D.blocks.getD 5 default ∈ D.cert.blocks := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  have hblk := LB.blockOK_loc D.cert (hall _ hmem) rfl
  have hlg : ∀ g ∈ (D.blocks.getD 5 default).groups, LB.LGroupOK (D.blocks.getD 5 default).n g :=
    fun g hg => ⟨(hblk.2.2.2 g hg).2.2, (hblk.2.2.2 g hg).1⟩
  have hW := LB.slotsOK_of_pwOK_len D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs 2 hblk.2.1 loc_meta_ok.2.1
  have hgl : (D.blocks.getD 5 default).groups.length = 69 := rfl
  have hgs : (locSlots D.cert.Gs).length = 43 := rfl
  have hOV : (D.blocks.getD 5 default).groups.length ^ 2 * ((locSlots D.cert.Gs).length * 2 ^ 937) ≤ OV := by
    rw [hgl, hgs, LB.OV_pow1200]
    calc 69 ^ 2 * (43 * 2 ^ 937) = (69 ^ 2 * 43) * 2 ^ 937 := by ring
      _ ≤ 2 ^ 20 * 2 ^ 937 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 957 := by rw [← pow_add]
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by decide) (by decide)
  exact LB.locOut_eq_of_s96 D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs (D.blocks.getD 5 default) D.loc2Lit
    (by decide) (by decide) (by decide) (by decide) hlg hW (by rw [hgl, hgs]; decide) hOV out_loc2_s96
theorem out_loc3_eq : blockOut D.cert (D.blocks.getD 6 default) = D.loc3Lit := by
  have hall := List.all_eq_true.mp (checkStatic_blocks D.cert bpLit eiLit cert_static_ok)
  have hmem2 : D.blocks.getD 5 default ∈ D.cert.blocks := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  have hmem3 : D.blocks.getD 6 default ∈ D.cert.blocks := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  have hblk2 := LB.blockOK_loc D.cert (hall _ hmem2) rfl
  have hblk3 := LB.blockOK_loc D.cert (hall _ hmem3) rfl
  have hlg : ∀ g ∈ (D.blocks.getD 5 default).groups, LB.LGroupOK (D.blocks.getD 5 default).n g :=
    fun g hg => ⟨(hblk2.2.2.2 g hg).2.2, (hblk2.2.2.2 g hg).1⟩
  have hW2 := LB.slotsOK_of_pwOK_len D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs 2 hblk2.2.1 loc_meta_ok.2.1
  have hW3 := LB.slotsOK_of_pwOK_len D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs 3 hblk3.2.1 loc_meta_ok.2.1
  have hWd := LB.slotsOK_diff_of_pwOKDiff D.cert.DL D.cert.wid loc_meta_ok.2.2
  have hgl : (D.blocks.getD 5 default).groups.length = 69 := rfl
  have hgs : (locSlots D.cert.Gs).length = 43 := rfl
  have hOV : 2 * ((D.blocks.getD 5 default).groups.length ^ 2 * ((locSlots D.cert.Gs).length * 2 ^ 937)) ≤ OV := by
    rw [hgl, hgs, LB.OV_pow1200]
    calc 2 * (69 ^ 2 * (43 * 2 ^ 937)) = (2 * (69 ^ 2 * 43)) * 2 ^ 937 := by ring
      _ ≤ 2 ^ 20 * 2 ^ 937 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 957 := by rw [← pow_add]
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by decide) (by decide)
  have hstep := LB.locOut_step_mu D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs
    (D.blocks.getD 5 default) (D.blocks.getD 6 default) rfl rfl rfl rfl loc_meta_ok.1
    (by decide) (by decide) (by decide) (by decide) hlg hW2 hW3 hWd (by rw [hgl, hgs]; decide) hOV
  change locOut D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs (D.blocks.getD 6 default) = D.loc3Lit
  rw [hstep, show locOut D.cert.DL D.cert.wid D.cert.Lint D.cert.Gs (D.blocks.getD 5 default) = D.loc2Lit from out_loc2_eq]
  exact eqL_eq _ _ out_loc3_diff
theorem cert_check : check D.cert = true := by
  have hmap : D.cert.blocks.map (blockOut D.cert) = [blockOut D.cert (D.blocks.getD 0 default), blockOut D.cert (D.blocks.getD 1 default), blockOut D.cert (D.blocks.getD 2 default), blockOut D.cert (D.blocks.getD 3 default), blockOut D.cert (D.blocks.getD 4 default), blockOut D.cert (D.blocks.getD 5 default), blockOut D.cert (D.blocks.getD 6 default), blockOut D.cert (D.blocks.getD 7 default), blockOut D.cert (D.blocks.getD 8 default), blockOut D.cert (D.blocks.getD 9 default), blockOut D.cert (D.blocks.getD 10 default), blockOut D.cert (D.blocks.getD 11 default), blockOut D.cert (D.blocks.getD 12 default), blockOut D.cert (D.blocks.getD 13 default), blockOut D.cert (D.blocks.getD 14 default), blockOut D.cert (D.blocks.getD 15 default)] := rfl
  have heq_m3 : blockOut D.cert (D.blocks.getD 2 default) = blockOut D.cert (D.blocks.getD 1 default) := rfl
  have heq_Ue3 : blockOut D.cert (D.blocks.getD 10 default) = blockOut D.cert (D.blocks.getD 9 default) := rfl
  have heq_Uo3 : blockOut D.cert (D.blocks.getD 13 default) = blockOut D.cert (D.blocks.getD 12 default) := rfl
  unfold check
  rw [hmap, heq_m3, heq_Ue3, heq_Uo3, eqL_eq _ _ out_Y1M, eqL_eq _ _ out_m2, eqL_eq _ _ out_GReY1, eqL_eq _ _ out_GImY1, out_loc2_eq, out_loc3_eq, eqL_eq _ _ out_W3, eqL_eq _ _ out_Ue1, eqL_eq _ _ out_Ue2, eqL_eq _ _ out_Uo1, eqL_eq _ _ out_Uo2, eqL_eq _ _ out_Z2, eqL_eq _ _ out_Z3]
  exact final_with
theorem cert_finalOK : finalOK D.cert = true := by
  unfold finalOK finalOKWith
  exact final_ok_with
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_RunOK
section Src_Distinct67_MarkedPF_ProgCert
namespace Distinct67.MarkedPF
set_option maxRecDepth 100000
attribute [-instance] Classical.propDecidable Classical.decEq
theorem structOK16 : StructOK D.cert where
  z0 := by decide +kernel
  mom := by decide +kernel
  loc := by decide +kernel
  codes := by decide +kernel
  first := by decide +kernel
  orow := by decide +kernel
  win := by decide +kernel
  lam := by decide +kernel
  dims := by decide +kernel
  even := by decide +kernel
  lnb := by decide +kernel
  locK := by decide +kernel
  mu := by decide +kernel
  bq := by decide +kernel
  tot := by decide +kernel
theorem distinct16_verified_of_check (bd : Base) (hc : check D.cert = true) (hf : finalOK D.cert = true)
    (hm : MomentHyp bd D.cert) :
    (toProgramme bd D.cert).Verified (1715120912444453 / 2000000000000000) :=
  verified_of_check D.cert bd hc structOK16 hm hf
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_ProgCert
section Src_Distinct67_Certificate
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67
def polyOfList (l : List ℚ) : Polynomial ℚ :=
  ∑ i : Fin l.length, Polynomial.C (l.get i) * Polynomial.X ^ (i : ℕ)
def expToMono {nL : ℕ} (e : Fin nL → ℕ) : Fin nL →₀ ℕ := Finsupp.equivFunOnFinite.symm e
structure MomentEvaluator {nL : ℕ} (L : Fin nL → Letter) where
  pair : (Fin nL → ℕ) → (Fin nL → ℕ) → ℚ
  delta : List ℚ → (Fin nL → ℕ) → ℚ
  gram : List ℚ → List ℚ → ℚ
  pair_sound : ∀ A C, monoLen L (expToMono A) ≤ 1 → monoLen L (expToMono C) ≤ 1 →
    (pair A C : ℝ) = pairing (monoWord L (expToMono A)).kern (monoWord L (expToMono C)).kern
  delta_sound : ∀ P A, monoLen L (expToMono A) ≤ 1 →
    (delta P A : ℝ) = Delta ((polyOfList P).map (algebraMap ℚ ℝ)) (1 / 2) 1 (monoWord L (expToMono A)).kern
  gram_sound : ∀ P R, (gram P R : ℝ) =
    Dgram ((polyOfList P).map (algebraMap ℚ ℝ)) ((polyOfList R).map (algebraMap ℚ ℝ)) (1 / 2)
structure Checker where
  Code : Type
  check : Code → ℚ → Bool
  toProgramme : Code → Programme
  sound : ∀ c κ, check c κ = true → (toProgramme c).Verified κ
theorem Checker.verified (C : Checker) {c : C.Code} {κ : ℚ} (h : C.check c κ = true) :
    (C.toProgramme c).Verified κ := C.sound c κ h
def distinct16 : Programme := MarkedPF.toProgramme MarkedPF.B16.base16 MarkedPF.D.cert
theorem distinct16_wellFormed : distinct16.WellFormed :=
  MarkedPF.B16.base16_wellFormed
theorem distinct16_verified : distinct16.Verified (1715120912444453 / 2000000000000000) :=
  MarkedPF.distinct16_verified_of_check MarkedPF.B16.base16 MarkedPF.cert_check MarkedPF.cert_finalOK MarkedPF.moment16
end Distinct67
end
end Src_Distinct67_Certificate
section Src_Distinct67_Main
open Filter
noncomputable section
namespace Distinct67
theorem bound (hRH : RiemannHypothesis) : DistinctBound (1715120912444453 / 2000000000000000) :=
  verification_lemma (inputsM_of_RH hRH) distinct16 distinct16_wellFormed distinct16_verified
theorem record (hRH : RiemannHypothesis) :
    ShortProbe.Dyadic (1715120912444453 / 2000000000000000) ∧ ShortProbe.Cumulative (1715120912444453 / 2000000000000000) :=
  record_of_bound hRH (bound hRH)
end Distinct67
end
end Src_Distinct67_Main
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
