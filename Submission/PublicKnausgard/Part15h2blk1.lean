/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk0
section Src_Distinct67_WPF_RunYblk1
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_4 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 8000).take 2000)) = 16895430986229478362205884311700686907805072 := by decide +kernel
theorem ei_blkK_4 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 8000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_4 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 8000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 301669426124862185596706586538224972584248125679202452800579171569560724379775171411494993442475922984469569250099926385807339602558918739478063529413657989697135728662134230312161395276099762595255625586616643382098784158829932802326583028019558976597607221294289363100490734409328648 := by decide +kernel
theorem ei_blkP_5 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 10000).take 2000)) = 13170201947160963412694348134334192266243464 := by decide +kernel
theorem ei_blkK_5 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 10000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_5 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 10000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 258654583398939660882558479582725234279913447937521021356322849276486599581803575317573425544970674771766191098458823180370287185907553360970715618227374822896144373227036917365891524214666435451502918930568230426910508213826661414730384736583875284853947722082668054084137692696674304 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
