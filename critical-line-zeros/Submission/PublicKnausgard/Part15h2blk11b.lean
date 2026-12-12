/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk11a
section Src_Distinct67_WPF_RunYPart15h2blk11b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk11b_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 23000).take 1000)) = 10170140321039440838986961856843652719869600 := by decide +kernel
theorem ei_blk11b_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 23000).take 1000)) = 0 := by decide +kernel
theorem ei_blk11b_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 23000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 111001877119547760327203869726738643894329043943246362114801612652478236543195211795390032280905722561952209089521874629180930406363576853272838339803224180054481533378007984578300315695710190674731014101853446208611073638358946375860969858057408048965115873284384849278665457742989944 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk11b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
