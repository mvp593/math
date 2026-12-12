/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2finSL
section Src_Distinct67_WPF_RunYPart15h2fin3
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_sum_P : bsum 0 Nat.add (eiPureFast bpEvs) = 648465734751894725969756888297466436504070584 := by
  rw [bsumN_eq_sum _ ei_whole_len_leP, eiProd_decompP, ei_drop_tail_nilP]
  simp only [List.append_nil]
  repeat rw [sumN_append]
  simp only [sumN_append, ei_segsumP_0, ei_segsumP_2000, ei_segsumP_4000, ei_segsumP_6000, ei_segsumP_8000, ei_segsumP_10000, ei_segsumP_12000, ei_segsumP_14000, ei_segsumP_16000, ei_segsumP_18000, ei_segsumP_20000, ei_segsumP_22000, ei_segsumP_23000, ei_segsumP_24000, ei_segsumP_24500, ei_segsumP_25000, ei_segsumP_25500, ei_segsumP_26000, ei_segsumP_26500, ei_segsumP_27000, ei_segsumP_27500, ei_segsumP_28000, ei_segsumP_28500, ei_segsumP_29000, ei_segsumP_29500, ei_segsumP_30000, ei_segsumP_30500, ei_segsumP_31000, ei_segsumP_31500, ei_segsumP_32000, ei_segsumP_32500, ei_segsumP_33000, ei_segsumP_33500, ei_segsumP_34000, ei_segsumP_34500, ei_segsumP_35000, ei_segsumP_35500, ei_segsumP_36000, ei_segsumP_36500, ei_segsumP_37000, ei_segsumP_37500, ei_segsumP_38000, ei_segsumP_38500, ei_segsumP_39000, ei_segsumP_39500, ei_segsumP_40000, ei_segsumP_40500, ei_segsumP_41000, ei_segsumP_41500, ei_segsumP_42000, ei_segsumP_42225, ei_blkP_0, ei_blkP_1, ei_blkP_2, ei_blkP_3, ei_blkP_4, ei_blkP_5, ei_blkP_6, ei_blkP_7, ei_blkP_8, ei_blkP_9, ei_blkP_10, ei_blk11a_P, ei_blk11b_P, ei_blk12a_P, ei_blk12b_P, ei_blk12c_P, ei_blk12d_P, ei_blk13a_P, ei_blk13b_P, ei_blk13c_P, ei_blk13d_P, ei_blk14a_P, ei_blk14b_P, ei_blk14c_P, ei_blk14d_P, ei_blk15a_P, ei_blk15b_P, ei_blk15c_P, ei_blk15d_P, ei_blk16a_P, ei_blk16b_P, ei_blk16c_P, ei_blk16d_P, ei_blk17a_P, ei_blk17b_P, ei_blk17c_P, ei_blk17d_P, ei_blk18a_P, ei_blk18b_P, ei_blk18c_P, ei_blk18d_P, ei_blk19a_P, ei_blk19b_P, ei_blk20a_P, ei_blk20b_P, ei_blk21a_P, ei_blk21b_P, ei_blk22a_P, ei_blk22b_P, ei_blk23a_P, ei_blk23b_P]

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2fin3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
