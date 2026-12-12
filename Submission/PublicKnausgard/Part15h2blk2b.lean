/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk2
section Src_Distinct67_WPF_RunYblk2b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_9 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 18000).take 2000)) = 22084843049611642230489838602566446980502720 := by decide +kernel
theorem ei_blkK_9 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 18000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_9 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 18000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 444816673707946553573349251720540724352406581933895435068964109121529083210398464964828669431602288435220460683086546307034970843583166313291953052296156755564313579820295087167198836605245505069985952937044822864400458716982591286167398129552764338002769517131528927088487465427664896 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk2b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
