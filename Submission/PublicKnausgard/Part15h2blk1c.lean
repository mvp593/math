/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1b
section Src_Distinct67_WPF_RunYblk1c
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_7 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 14000).take 2000)) = 21003477261759539278791017986663824643359360 := by decide +kernel
theorem ei_blkK_7 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 14000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_7 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 14000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 592873843735881795873075784913544082555637721853638222113359487841714593412583685595030102035298218813666769166694176430188587454485841684906480886302370845312146146703135745266775885911029523776056215068547996976030004868255926707770832392494515800379181669961616769939689424857064768 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1c
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
