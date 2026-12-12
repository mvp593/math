/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1b
section Src_Distinct67_WPF_RunYblk1c
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_7 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 14000).take 2000)) = 12136751076087898979478128497397949269947360 := by decide +kernel
theorem ei_blkK_7 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 14000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_7 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 14000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 234337880580495849967819135819522229819412034756275346629299190625287522245820261888198794051388811812445701340468061289923939327537916204710896764475883116908873790251333718217283692112427960102257776083257200861753107781475209288612417314997829540756543480738949557766108801642882512 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1c
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
