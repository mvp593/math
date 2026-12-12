/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2fin5b
section Src_Distinct67_WPF_RunYPart15h2fin5
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_sum_L : bsum 0 Nat.add (((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).map (fun x => Nat.shiftLeft x.2 x.1))) = 23839790922626643359271125375352230820661629980173588581276801857500652814872054934012541105652699308995037698654478594776795770938298128608092265005004409224046014718217097847599836210366830235813193482475545537217408080019146431643075955321588371752702847097488566794857655081025005248 := by
  rw [bsumN_eq_sum _ ei_whole_len_leL, eiProd_decompL, ei_drop_tail_nilL]
  simp only [List.append_nil]
  rw [show ((((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 0).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 2000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 4000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 6000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 8000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 10000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 12000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 14000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 16000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 18000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 20000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 22000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 23000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42000).take 225)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42225).take 226)).map (fun x => Nat.shiftLeft x.2 x.1)))) = ((((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 0).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 2000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 4000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 6000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 8000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 10000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 12000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 14000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 16000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 18000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 20000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 22000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 23000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1))) ++ (((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42000).take 225)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42225).take 226)).map (fun x => Nat.shiftLeft x.2 x.1)))) by simp only [List.append_assoc]]
  rw [sumN_append, ei_sum_L1, ei_sum_L2]
def lensAddL (ls : List (List Item)) : Nat := (ls.map List.length).sum

theorem lensAddL_cons (l : List Item) (ls : List (List Item)) :
    lensAddL (l :: ls) = l.length + lensAddL ls := by simp [lensAddL]

theorem mergeAdd_len_le : ∀ (xs ys : List Item),
    (mergeAdd xs ys).length ≤ xs.length + ys.length := by
  intro xs
  induction xs with
  | nil => intro ys; simp [mergeAdd]
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil => simp [mergeAdd]
    | cons y ys ihy =>
      rw [mergeAdd_cons_cons]
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq_true_of_le hle, Bool.cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from by rw [heq]; exact Nat.beq_refl _, Bool.cond_true]
          simp only [List.length_cons]
          have h := ihx ys
          omega
        · rw [show Nat.beq x.1 y.1 = false from by
              cases h : Nat.beq x.1 y.1 with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true h) heq, Bool.cond_false]
          simp only [List.length_cons]
          have h := ihx (y :: ys)
          simp only [List.length_cons] at h
          omega
      · rw [show Nat.ble x.1 y.1 = false from by
            cases h : Nat.ble x.1 y.1 with
            | false => rfl
            | true => exact absurd (Nat.le_of_ble_eq_true h) hle, Bool.cond_false]
        simp only [List.length_cons]
        have h := ihy
        simp only [List.length_cons] at h
        omega

theorem mpAddL_len_le : ∀ (ls : List (List Item)) (o : Option (List Item)),
    lensAddL (mpAddL ls o) ≤ (match o with | none => 0 | some a => a.length) + lensAddL ls
  | [], none => by simp [mpAddL, lensAddL]
  | [], some a => by simp [mpAddL, lensAddL]
  | l :: ls, none => by
      have h := mpAddL_len_le ls (some l)
      have e : mpAddL (l :: ls) none = mpAddL ls (some l) := rfl
      rw [e]
      simp only [lensAddL_cons] at h ⊢
      omega
  | l :: ls, some a => by
      have h3 := mpAddL_len_le ls none
      have hmerge : (mergeAdd a l).length ≤ a.length + l.length := mergeAdd_len_le a l
      have e : mpAddL (l :: ls) (some a) = mergeAdd a l :: mpAddL ls none := rfl
      rw [e]
      simp only [lensAddL_cons] at h3 ⊢
      omega

theorem iterAddL_len_le : ∀ (k : Nat) (ls : List (List Item)),
    lensAddL (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAddL ls none) k) ≤ lensAddL ls
  | 0, _ => Nat.le_refl _
  | k + 1, ls => by
      have h1 := iterAddL_len_le k ls
      have h2 := mpAddL_len_le (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAddL ls none) k) none
      simp only [] at h2
      show lensAddL (mpAddL (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAddL ls none) k) none) ≤ lensAddL ls
      omega

theorem singles_lensAddL : ∀ l : List Item, lensAddL (singles l) = l.length
  | [] => by simp [singles, lensAddL]
  | x :: l => by
      have h := singles_lensAddL l
      have e : singles (x :: l) = [x] :: singles l := rfl
      rw [e, lensAddL_cons, h]
      simp only [List.length_cons, List.length_nil, Nat.zero_add]
      omega

theorem flat_lensAddL : ∀ ls : List (List Item), (flat ls).length = lensAddL ls := by
  intro ls
  induction ls with
  | nil => simp [flat, lensAddL]
  | cons l ls ih =>
      have e : flat (l :: ls) = l ++ flat ls := rfl
      rw [e, List.length_append, ih, lensAddL_cons]

theorem msortAdd_len_le (l : List Item) : (msortAdd l).length ≤ l.length := by
  have e : msortAdd l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpAddL ls none) 20) := rfl
  rw [e, flat_lensAddL]
  have h1 := iterAddL_len_le 20 (singles l)
  rw [singles_lensAddL] at h1
  exact h1

theorem eiL_bsum_sorted : bsum 0 Nat.add (((msortAdd (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs)).map (fun x => Nat.shiftLeft x.2 x.1))) = valAddL (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs) := by
  have hlen : ((msortAdd (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs)).map (fun x => Nat.shiftLeft x.2 x.1)).length ≤ 2^24 := by
    have h1 : (msortAdd (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs)).length ≤ (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).length := msortAdd_len_le _
    have h2 := eiLocFast_len_le3 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs
    rw [bpEvs_length] at h2
    rw [List.length_map]; omega
  rw [bsumN_eq_sum _ hlen]
  exact eiL_sorted_eq_valAddL _

theorem ei_valAddL_eq_sum : valAddL (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs) = ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).map (fun x => Nat.shiftLeft x.2 x.1)).sum := by
  simp only [valAddL, ← shl_eq_mul_pow]

theorem ei_EI_eq : Nat.add (bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 bpEvs)) (Nat.add (Nat.mul (bsum 0 Nat.add (((msortAdd (eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs)).map (fun x => Nat.shiftLeft x.2 x.1)))) bpScalars.1) (Nat.mul (bsum 0 Nat.add (eiPureFast bpEvs)) (Nat.mul bpScalars.1 bpScalars.2.1))) = eiLit := by
  rw [ei_sum_K, ei_sum_P, eiL_bsum_sorted, ei_valAddL_eq_sum]
  -- goal: Ktot + (Ltot * cl + Ptot * cm) = eiLit with ei_sum_L form
  have hL : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 23839790922626643359271125375352230820661629980173588581276801857500652814872054934012541105652699308995037698654478594776795770938298128608092265005004409224046014718217097847599836210366830235813193482475545537217408080019146431643075955321588371752702847097488566794857655081025005248 := by
    rw [← bsumN_eq_sum _ ei_whole_len_leL]; exact ei_sum_L
  rw [hL]
  have hcl : bpScalars.1 = 4503599627370496 := by decide +kernel
  have hcm : Nat.mul bpScalars.1 bpScalars.2.1 = 154178530295807320541422456761074920415962291541486138230528526780549092466633298256251206983970078787956838225134453330971146440735537318538875332854496487619434438964060557158299385000428319001671931670650978679850712564633895028220195221384065323316019200 := by decide +kernel
  rw [hcm, hcl]
  have hlit : 21693251551374438724129819190639049370780457709019290117908835387008733429456747859823575774026692463221952758533296541481440003191269737233034275585463936681898058269322371740407644284051661880313285530884803325443356281886117806774491500259935487073442736352682298394102475466243485545761178684227584 + (23839790922626643359271125375352230820661629980173588581276801857500652814872054934012541105652699308995037698654478594776795770938298128608092265005004409224046014718217097847599836210366830235813193482475545537217408080019146431643075955321588371752702847097488566794857655081025005248 * 4503599627370496 + 648465734751894725969756888297466436504070584 * 154178530295807320541422456761074920415962291541486138230528526780549092466633298256251206983970078787956838225134453330971146440735537318538875332854496487619434438964060557158299385000428319001671931670650978679850712564633895028220195221384065323316019200) = eiLit := by decide +kernel
  exact hlit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
