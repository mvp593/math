/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2fin1
section Src_Distinct67_WPF_RunYPart15h2fin2
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_whole_len_leP : (eiPureFast bpEvs).length ≤ 2^24 := by
  have h1 := eiPureFast_len_le bpEvs
  rw [bpEvs_length] at h1
  omega

theorem ei_whole_len_leK : (eiKFast bpScalars.1 bpScalars.2.1 bpEvs).length ≤ 2^24 := by
  have h1 := eiKFast_len_le bpScalars.1 bpScalars.2.1 bpEvs
  rw [bpEvs_length] at h1
  omega

theorem ei_whole_len_leL : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).map (fun x => Nat.shiftLeft x.2 x.1)).length ≤ 2^24 := by
  rw [List.length_map]
  have h1 := eiLocFast_len_le3 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs
  rw [bpEvs_length] at h1
  omega

theorem ei_seglist_len_le : ∀ (a b : Nat), b ≤ a + 2000 → ((bpEvs.drop a).take (b - a)).length ≤ 2000 := by
  intro a b hab
  rw [List.length_take]
  have h1 : (bpEvs.drop a).length ≤ bpEvs.length := by
    rw [List.length_drop]; omega
  rw [bpEvs_length] at h1
  omega

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2fin2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
