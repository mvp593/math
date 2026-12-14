/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Tables
import Submission.Marked.Transform
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomTCheck
namespace Distinct67.MarkedPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_lens : oLow.length = 191 ∧ oTab.length = 191 ∧ rawW.length = 191 ∧ cvD.length = 181 ∧
    rD.length = 181 ∧ lTab.length = 15 ∧ D.LN.length = 15 ∧ nTab.length = nTab.length ∧
    (∀ v ∈ cvD, v.1.length = 191) ∧ (∀ r ∈ lTab, r.length = 191) ∧ (∀ r ∈ rD, r.length = 191) := by
  decide +kernel
theorem chk_pos : 0 < D.QO ∧ 0 < oDen ∧ 0 < D.QL ∧ 0 < lDen ∧ 0 < nDen ∧
    (∀ nm ∈ D.norms, 0 < nm.qn) ∧ 0 < D.sigD.1 ∧ D.sigD.2 ≤ GQ ∧
    (∀ x ∈ D.coords.zip D.cqD, x.2.2 + EF * (fsOf x.1.code).length ≤ GQ) := by
  decide +kernel
theorem chk_nodup : nodupW rawW = true := by decide +kernel
theorem chk_low : lowOKFast oTab oLow = true := by decide +kernel
theorem chk_A : chkA D.coords D.cqD GQ D.sigD rawW D.coords cvD = true :=
  chkAFast_sound _ _ _ _ _ _ _ (by decide +kernel)
theorem chk_R : allR oLow oTab cvD rD = true := by decide +kernel
theorem chk_O0 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 0).take 11) (rD.drop 0) (cvD.drop 0) = true := by
  decide +kernel
theorem chk_O1 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 11).take 12) (rD.drop 11) (cvD.drop 11) = true := by
  decide +kernel
theorem chk_O2 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 23).take 13) (rD.drop 23) (cvD.drop 23) = true := by
  decide +kernel
theorem chk_O3 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 36).take 14) (rD.drop 36) (cvD.drop 36) = true := by
  decide +kernel
theorem chk_O4 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 50).take 15) (rD.drop 50) (cvD.drop 50) = true := by
  decide +kernel
theorem chk_O5 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 65).take 17) (rD.drop 65) (cvD.drop 65) = true := by
  decide +kernel
theorem chk_O6 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 82).take 19) (rD.drop 82) (cvD.drop 82) = true := by
  decide +kernel
theorem chk_O7 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 101).take 22) (rD.drop 101) (cvD.drop 101) = true := by
  decide +kernel
theorem chk_O8 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 123).take 26) (rD.drop 123) (cvD.drop 123) = true := by
  decide +kernel
theorem chk_O9 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 149).take 32) (rD.drop 149) (cvD.drop 149) = true := by
  decide +kernel
theorem chk_L : allL D.QL lDen cvD D.LN lTab = true := by decide +kernel
theorem chk_N : chkN nTab nTab.length nDen D.norms nHint = true :=
  chkNFast_sound nTab nTab.length le_rfl nDen D.norms nHint (by decide +kernel)
def specFactorZ (i : ℕ) : ℤ := if i < 6 then (2 : ℤ) ^ (i + 1) else 1
theorem chk_DD :
    (∀ i < 15, ∀ l < 15,
      let g := (MarkedGram.G15_ref_tbl[i]!)[l]!
      specFactorZ i * specFactorZ l * g.num * (D.QDD : ℤ) =
        (lget 0 (lget [] D.DDN i) l : ℤ) * (g.den : ℤ)) ∧ 0 < D.QDD := by
  decide +kernel
end Distinct67.MarkedPF.MT
end Src_Distinct67_MarkedPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
