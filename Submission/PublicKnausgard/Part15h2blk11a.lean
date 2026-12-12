/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk3
section Src_Distinct67_WPF_RunYPart15h2blk11a
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk11a_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 22000).take 1000)) = 6124391923737623643238059968133064734801200 := by decide +kernel
theorem ei_blk11a_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 22000).take 1000)) = 0 := by decide +kernel
theorem ei_blk11a_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 22000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 26268288440911583478700550254876968660962548087808095946694091653693098225601993551073024842286328419911294353611833036371753434668898897527325796715552344104036920999357312216755890640534862187740024938313893777064206516740832549353066858520360271144566488170179696710615282346885120 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk11a
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
