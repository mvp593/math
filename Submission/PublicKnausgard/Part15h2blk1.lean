/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk0
section Src_Distinct67_WPF_RunYblk1
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_4 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 8000).take 2000)) = 36001789980838584369099256242433946010052176 := by decide +kernel
theorem ei_blkK_4 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 8000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_4 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 8000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 634005831597385051859063338882209763562527955999774355522232284778394516438913112147658057501250914824055937757040706526635408204958759609365316659333498128654679074313330680685089859563577643557953648910892347099930186251391057310151925819421053203928542554736656925267025635021721728 := by decide +kernel
theorem ei_blkP_5 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 10000).take 2000)) = 20601427522601579630737775814362168286890120 := by decide +kernel
theorem ei_blkK_5 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 10000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_5 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 10000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 584919881603972773501062011287105532620430374195184954178521821421540804469581710692268196211518556045011866239666210201617580139739414448233780396450737062878870781234863271557251006637496436051365944102392476573129718555240213844378268515855712170980687876436978551299917894383566848 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
