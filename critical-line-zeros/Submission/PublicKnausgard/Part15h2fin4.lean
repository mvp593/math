/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2fin3
section Src_Distinct67_WPF_RunYPart15h2fin4
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_sum_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 bpEvs) = 21693251551374438724129819190639049370780457709019290117908835387008733429456747859823575774026692463221952758533296541481440003191269737233034275585463936681898058269322371740407644284051661880313285530884803325443356281886117806774491500259935487073442736352682298394102475466243485545761178684227584 := by
  rw [bsumN_eq_sum _ ei_whole_len_leK, eiProd_decompK, ei_drop_tail_nilK]
  simp only [List.append_nil]
  repeat rw [sumN_append]
  simp only [sumN_append, ei_segsumK_0, ei_segsumK_2000, ei_segsumK_4000, ei_segsumK_6000, ei_segsumK_8000, ei_segsumK_10000, ei_segsumK_12000, ei_segsumK_14000, ei_segsumK_16000, ei_segsumK_18000, ei_segsumK_20000, ei_segsumK_22000, ei_segsumK_23000, ei_segsumK_24000, ei_segsumK_24500, ei_segsumK_25000, ei_segsumK_25500, ei_segsumK_26000, ei_segsumK_26500, ei_segsumK_27000, ei_segsumK_27500, ei_segsumK_28000, ei_segsumK_28500, ei_segsumK_29000, ei_segsumK_29500, ei_segsumK_30000, ei_segsumK_30500, ei_segsumK_31000, ei_segsumK_31500, ei_segsumK_32000, ei_segsumK_32500, ei_segsumK_33000, ei_segsumK_33500, ei_segsumK_34000, ei_segsumK_34500, ei_segsumK_35000, ei_segsumK_35500, ei_segsumK_36000, ei_segsumK_36500, ei_segsumK_37000, ei_segsumK_37500, ei_segsumK_38000, ei_segsumK_38500, ei_segsumK_39000, ei_segsumK_39500, ei_segsumK_40000, ei_segsumK_40500, ei_segsumK_41000, ei_segsumK_41500, ei_segsumK_42000, ei_segsumK_42225, ei_blkK_0, ei_blkK_1, ei_blkK_2, ei_blkK_3, ei_blkK_4, ei_blkK_5, ei_blkK_6, ei_blkK_7, ei_blkK_8, ei_blkK_9, ei_blkK_10, ei_blk11a_K, ei_blk11b_K, ei_blk12a_K, ei_blk12b_K, ei_blk12c_K, ei_blk12d_K, ei_blk13a_K, ei_blk13b_K, ei_blk13c_K, ei_blk13d_K, ei_blk14a_K, ei_blk14b_K, ei_blk14c_K, ei_blk14d_K, ei_blk15a_K, ei_blk15b_K, ei_blk15c_K, ei_blk15d_K, ei_blk16a_K, ei_blk16b_K, ei_blk16c_K, ei_blk16d_K, ei_blk17a_K, ei_blk17b_K, ei_blk17c_K, ei_blk17d_K, ei_blk18a_K, ei_blk18b_K, ei_blk18c_K, ei_blk18d_K, ei_blk19a_K, ei_blk19b_K, ei_blk20a_K, ei_blk20b_K, ei_blk21a_K, ei_blk21b_K, ei_blk22a_K, ei_blk22b_K, ei_blk23a_K, ei_blk23b_K]

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2fin4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
