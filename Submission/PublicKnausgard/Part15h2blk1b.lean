/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1
section Src_Distinct67_WPF_RunYblk1b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_6 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 12000).take 2000)) = 14429675358480111569226183264683096921048608 := by decide +kernel
theorem ei_blkK_6 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 12000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_6 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 12000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 259715201959915205454674952354756411514019277175998472874493001421345362841197862585745460578050459535878772235393566854226787970381692488925286925453621190298066296074003192558786795154676186876161547695534733317855028030837385479679226964915676432432876310118319794135784815341247280 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
