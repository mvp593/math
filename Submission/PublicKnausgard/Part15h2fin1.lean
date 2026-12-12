/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk23bqL
section Src_Distinct67_WPF_RunYPart15h2fin1
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem eiEvs_decompP : bpEvs = ((bpEvs.drop 0).take 2000) ++ ((bpEvs.drop 2000).take 2000) ++ ((bpEvs.drop 4000).take 2000) ++ ((bpEvs.drop 6000).take 2000) ++ ((bpEvs.drop 8000).take 2000) ++ ((bpEvs.drop 10000).take 2000) ++ ((bpEvs.drop 12000).take 2000) ++ ((bpEvs.drop 14000).take 2000) ++ ((bpEvs.drop 16000).take 2000) ++ ((bpEvs.drop 18000).take 2000) ++ ((bpEvs.drop 20000).take 2000) ++ ((bpEvs.drop 22000).take 1000) ++ ((bpEvs.drop 23000).take 1000) ++ ((bpEvs.drop 24000).take 500) ++ ((bpEvs.drop 24500).take 500) ++ ((bpEvs.drop 25000).take 500) ++ ((bpEvs.drop 25500).take 500) ++ ((bpEvs.drop 26000).take 500) ++ ((bpEvs.drop 26500).take 500) ++ ((bpEvs.drop 27000).take 500) ++ ((bpEvs.drop 27500).take 500) ++ ((bpEvs.drop 28000).take 500) ++ ((bpEvs.drop 28500).take 500) ++ ((bpEvs.drop 29000).take 500) ++ ((bpEvs.drop 29500).take 500) ++ ((bpEvs.drop 30000).take 500) ++ ((bpEvs.drop 30500).take 500) ++ ((bpEvs.drop 31000).take 500) ++ ((bpEvs.drop 31500).take 500) ++ ((bpEvs.drop 32000).take 500) ++ ((bpEvs.drop 32500).take 500) ++ ((bpEvs.drop 33000).take 500) ++ ((bpEvs.drop 33500).take 500) ++ ((bpEvs.drop 34000).take 500) ++ ((bpEvs.drop 34500).take 500) ++ ((bpEvs.drop 35000).take 500) ++ ((bpEvs.drop 35500).take 500) ++ ((bpEvs.drop 36000).take 500) ++ ((bpEvs.drop 36500).take 500) ++ ((bpEvs.drop 37000).take 500) ++ ((bpEvs.drop 37500).take 500) ++ ((bpEvs.drop 38000).take 500) ++ ((bpEvs.drop 38500).take 500) ++ ((bpEvs.drop 39000).take 500) ++ ((bpEvs.drop 39500).take 500) ++ ((bpEvs.drop 40000).take 500) ++ ((bpEvs.drop 40500).take 500) ++ ((bpEvs.drop 41000).take 500) ++ ((bpEvs.drop 41500).take 500) ++ ((bpEvs.drop 42000).take 225) ++ ((bpEvs.drop 42225).take 226) ++ (bpEvs.drop 42451) := by
  have hstep : ∀ a b : Nat, a ≤ b → ((bpEvs.drop a).take (b - a)) ++ (bpEvs.drop b) = bpEvs.drop a := by
    intro a b hab
    have h := take_drop_appendN bpEvs a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  conv_lhs => rw [← List.drop_zero (l := bpEvs)]
  conv_lhs => rw [← hstep 0 2000 (by norm_num)]
  conv_lhs => rw [← hstep 2000 4000 (by norm_num)]
  conv_lhs => rw [← hstep 4000 6000 (by norm_num)]
  conv_lhs => rw [← hstep 6000 8000 (by norm_num)]
  conv_lhs => rw [← hstep 8000 10000 (by norm_num)]
  conv_lhs => rw [← hstep 10000 12000 (by norm_num)]
  conv_lhs => rw [← hstep 12000 14000 (by norm_num)]
  conv_lhs => rw [← hstep 14000 16000 (by norm_num)]
  conv_lhs => rw [← hstep 16000 18000 (by norm_num)]
  conv_lhs => rw [← hstep 18000 20000 (by norm_num)]
  conv_lhs => rw [← hstep 20000 22000 (by norm_num)]
  conv_lhs => rw [← hstep 22000 23000 (by norm_num)]
  conv_lhs => rw [← hstep 23000 24000 (by norm_num)]
  conv_lhs => rw [← hstep 24000 24500 (by norm_num)]
  conv_lhs => rw [← hstep 24500 25000 (by norm_num)]
  conv_lhs => rw [← hstep 25000 25500 (by norm_num)]
  conv_lhs => rw [← hstep 25500 26000 (by norm_num)]
  conv_lhs => rw [← hstep 26000 26500 (by norm_num)]
  conv_lhs => rw [← hstep 26500 27000 (by norm_num)]
  conv_lhs => rw [← hstep 27000 27500 (by norm_num)]
  conv_lhs => rw [← hstep 27500 28000 (by norm_num)]
  conv_lhs => rw [← hstep 28000 28500 (by norm_num)]
  conv_lhs => rw [← hstep 28500 29000 (by norm_num)]
  conv_lhs => rw [← hstep 29000 29500 (by norm_num)]
  conv_lhs => rw [← hstep 29500 30000 (by norm_num)]
  conv_lhs => rw [← hstep 30000 30500 (by norm_num)]
  conv_lhs => rw [← hstep 30500 31000 (by norm_num)]
  conv_lhs => rw [← hstep 31000 31500 (by norm_num)]
  conv_lhs => rw [← hstep 31500 32000 (by norm_num)]
  conv_lhs => rw [← hstep 32000 32500 (by norm_num)]
  conv_lhs => rw [← hstep 32500 33000 (by norm_num)]
  conv_lhs => rw [← hstep 33000 33500 (by norm_num)]
  conv_lhs => rw [← hstep 33500 34000 (by norm_num)]
  conv_lhs => rw [← hstep 34000 34500 (by norm_num)]
  conv_lhs => rw [← hstep 34500 35000 (by norm_num)]
  conv_lhs => rw [← hstep 35000 35500 (by norm_num)]
  conv_lhs => rw [← hstep 35500 36000 (by norm_num)]
  conv_lhs => rw [← hstep 36000 36500 (by norm_num)]
  conv_lhs => rw [← hstep 36500 37000 (by norm_num)]
  conv_lhs => rw [← hstep 37000 37500 (by norm_num)]
  conv_lhs => rw [← hstep 37500 38000 (by norm_num)]
  conv_lhs => rw [← hstep 38000 38500 (by norm_num)]
  conv_lhs => rw [← hstep 38500 39000 (by norm_num)]
  conv_lhs => rw [← hstep 39000 39500 (by norm_num)]
  conv_lhs => rw [← hstep 39500 40000 (by norm_num)]
  conv_lhs => rw [← hstep 40000 40500 (by norm_num)]
  conv_lhs => rw [← hstep 40500 41000 (by norm_num)]
  conv_lhs => rw [← hstep 41000 41500 (by norm_num)]
  conv_lhs => rw [← hstep 41500 42000 (by norm_num)]
  conv_lhs => rw [← hstep 42000 42225 (by norm_num)]
  conv_lhs => rw [← hstep 42225 42451 (by norm_num)]
  simp only [List.append_assoc]

theorem eiEvs_decompL : bpEvs = ((bpEvs.drop 0).take 2000) ++ ((bpEvs.drop 2000).take 2000) ++ ((bpEvs.drop 4000).take 2000) ++ ((bpEvs.drop 6000).take 2000) ++ ((bpEvs.drop 8000).take 2000) ++ ((bpEvs.drop 10000).take 2000) ++ ((bpEvs.drop 12000).take 2000) ++ ((bpEvs.drop 14000).take 2000) ++ ((bpEvs.drop 16000).take 2000) ++ ((bpEvs.drop 18000).take 2000) ++ ((bpEvs.drop 20000).take 2000) ++ ((bpEvs.drop 22000).take 1000) ++ ((bpEvs.drop 23000).take 1000) ++ ((bpEvs.drop 24000).take 500) ++ ((bpEvs.drop 24500).take 500) ++ ((bpEvs.drop 25000).take 500) ++ ((bpEvs.drop 25500).take 500) ++ ((bpEvs.drop 26000).take 500) ++ ((bpEvs.drop 26500).take 500) ++ ((bpEvs.drop 27000).take 500) ++ ((bpEvs.drop 27500).take 500) ++ ((bpEvs.drop 28000).take 500) ++ ((bpEvs.drop 28500).take 500) ++ ((bpEvs.drop 29000).take 500) ++ ((bpEvs.drop 29500).take 500) ++ ((bpEvs.drop 30000).take 500) ++ ((bpEvs.drop 30500).take 500) ++ ((bpEvs.drop 31000).take 500) ++ ((bpEvs.drop 31500).take 250) ++ ((bpEvs.drop 31750).take 250) ++ ((bpEvs.drop 32000).take 500) ++ ((bpEvs.drop 32500).take 500) ++ ((bpEvs.drop 33000).take 500) ++ ((bpEvs.drop 33500).take 500) ++ ((bpEvs.drop 34000).take 500) ++ ((bpEvs.drop 34500).take 500) ++ ((bpEvs.drop 35000).take 500) ++ ((bpEvs.drop 35500).take 500) ++ ((bpEvs.drop 36000).take 500) ++ ((bpEvs.drop 36500).take 500) ++ ((bpEvs.drop 37000).take 500) ++ ((bpEvs.drop 37500).take 500) ++ ((bpEvs.drop 38000).take 500) ++ ((bpEvs.drop 38500).take 500) ++ ((bpEvs.drop 39000).take 500) ++ ((bpEvs.drop 39500).take 500) ++ ((bpEvs.drop 40000).take 500) ++ ((bpEvs.drop 40500).take 250) ++ ((bpEvs.drop 40750).take 250) ++ ((bpEvs.drop 41000).take 500) ++ ((bpEvs.drop 41500).take 500) ++ ((bpEvs.drop 42000).take 225) ++ ((bpEvs.drop 42225).take 226) ++ (bpEvs.drop 42451) := by
  have hstep : ∀ a b : Nat, a ≤ b → ((bpEvs.drop a).take (b - a)) ++ (bpEvs.drop b) = bpEvs.drop a := by
    intro a b hab
    have h := take_drop_appendN bpEvs a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  conv_lhs => rw [← List.drop_zero (l := bpEvs)]
  conv_lhs => rw [← hstep 0 2000 (by norm_num)]
  conv_lhs => rw [← hstep 2000 4000 (by norm_num)]
  conv_lhs => rw [← hstep 4000 6000 (by norm_num)]
  conv_lhs => rw [← hstep 6000 8000 (by norm_num)]
  conv_lhs => rw [← hstep 8000 10000 (by norm_num)]
  conv_lhs => rw [← hstep 10000 12000 (by norm_num)]
  conv_lhs => rw [← hstep 12000 14000 (by norm_num)]
  conv_lhs => rw [← hstep 14000 16000 (by norm_num)]
  conv_lhs => rw [← hstep 16000 18000 (by norm_num)]
  conv_lhs => rw [← hstep 18000 20000 (by norm_num)]
  conv_lhs => rw [← hstep 20000 22000 (by norm_num)]
  conv_lhs => rw [← hstep 22000 23000 (by norm_num)]
  conv_lhs => rw [← hstep 23000 24000 (by norm_num)]
  conv_lhs => rw [← hstep 24000 24500 (by norm_num)]
  conv_lhs => rw [← hstep 24500 25000 (by norm_num)]
  conv_lhs => rw [← hstep 25000 25500 (by norm_num)]
  conv_lhs => rw [← hstep 25500 26000 (by norm_num)]
  conv_lhs => rw [← hstep 26000 26500 (by norm_num)]
  conv_lhs => rw [← hstep 26500 27000 (by norm_num)]
  conv_lhs => rw [← hstep 27000 27500 (by norm_num)]
  conv_lhs => rw [← hstep 27500 28000 (by norm_num)]
  conv_lhs => rw [← hstep 28000 28500 (by norm_num)]
  conv_lhs => rw [← hstep 28500 29000 (by norm_num)]
  conv_lhs => rw [← hstep 29000 29500 (by norm_num)]
  conv_lhs => rw [← hstep 29500 30000 (by norm_num)]
  conv_lhs => rw [← hstep 30000 30500 (by norm_num)]
  conv_lhs => rw [← hstep 30500 31000 (by norm_num)]
  conv_lhs => rw [← hstep 31000 31500 (by norm_num)]
  conv_lhs => rw [← hstep 31500 31750 (by norm_num)]
  conv_lhs => rw [← hstep 31750 32000 (by norm_num)]
  conv_lhs => rw [← hstep 32000 32500 (by norm_num)]
  conv_lhs => rw [← hstep 32500 33000 (by norm_num)]
  conv_lhs => rw [← hstep 33000 33500 (by norm_num)]
  conv_lhs => rw [← hstep 33500 34000 (by norm_num)]
  conv_lhs => rw [← hstep 34000 34500 (by norm_num)]
  conv_lhs => rw [← hstep 34500 35000 (by norm_num)]
  conv_lhs => rw [← hstep 35000 35500 (by norm_num)]
  conv_lhs => rw [← hstep 35500 36000 (by norm_num)]
  conv_lhs => rw [← hstep 36000 36500 (by norm_num)]
  conv_lhs => rw [← hstep 36500 37000 (by norm_num)]
  conv_lhs => rw [← hstep 37000 37500 (by norm_num)]
  conv_lhs => rw [← hstep 37500 38000 (by norm_num)]
  conv_lhs => rw [← hstep 38000 38500 (by norm_num)]
  conv_lhs => rw [← hstep 38500 39000 (by norm_num)]
  conv_lhs => rw [← hstep 39000 39500 (by norm_num)]
  conv_lhs => rw [← hstep 39500 40000 (by norm_num)]
  conv_lhs => rw [← hstep 40000 40500 (by norm_num)]
  conv_lhs => rw [← hstep 40500 40750 (by norm_num)]
  conv_lhs => rw [← hstep 40750 41000 (by norm_num)]
  conv_lhs => rw [← hstep 41000 41500 (by norm_num)]
  conv_lhs => rw [← hstep 41500 42000 (by norm_num)]
  conv_lhs => rw [← hstep 42000 42225 (by norm_num)]
  conv_lhs => rw [← hstep 42225 42451 (by norm_num)]
  simp only [List.append_assoc]

theorem ei_drop_tail_nilP : eiPureFast (bpEvs.drop 42451) = [] := by
  have hlen : (bpEvs.drop 42451).length = 0 := by rw [List.length_drop, bpEvs_length]
  have hnil : bpEvs.drop 42451 = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil]; rfl

theorem ei_drop_tail_nilK : eiKFast bpScalars.1 bpScalars.2.1 (bpEvs.drop 42451) = [] := by
  have hlen : (bpEvs.drop 42451).length = 0 := by rw [List.length_drop, bpEvs_length]
  have hnil : bpEvs.drop 42451 = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil]; rfl

theorem ei_drop_tail_nilL : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 (bpEvs.drop 42451)).map (fun x => Nat.shiftLeft x.2 x.1)) = [] := by
  have hlen : (bpEvs.drop 42451).length = 0 := by rw [List.length_drop, bpEvs_length]
  have hnil : bpEvs.drop 42451 = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil]; rfl

theorem eiProd_decompP : eiPureFast bpEvs = (eiPureFast ((bpEvs.drop 0).take 2000)) ++ (eiPureFast ((bpEvs.drop 2000).take 2000)) ++ (eiPureFast ((bpEvs.drop 4000).take 2000)) ++ (eiPureFast ((bpEvs.drop 6000).take 2000)) ++ (eiPureFast ((bpEvs.drop 8000).take 2000)) ++ (eiPureFast ((bpEvs.drop 10000).take 2000)) ++ (eiPureFast ((bpEvs.drop 12000).take 2000)) ++ (eiPureFast ((bpEvs.drop 14000).take 2000)) ++ (eiPureFast ((bpEvs.drop 16000).take 2000)) ++ (eiPureFast ((bpEvs.drop 18000).take 2000)) ++ (eiPureFast ((bpEvs.drop 20000).take 2000)) ++ (eiPureFast ((bpEvs.drop 22000).take 1000)) ++ (eiPureFast ((bpEvs.drop 23000).take 1000)) ++ (eiPureFast ((bpEvs.drop 24000).take 500)) ++ (eiPureFast ((bpEvs.drop 24500).take 500)) ++ (eiPureFast ((bpEvs.drop 25000).take 500)) ++ (eiPureFast ((bpEvs.drop 25500).take 500)) ++ (eiPureFast ((bpEvs.drop 26000).take 500)) ++ (eiPureFast ((bpEvs.drop 26500).take 500)) ++ (eiPureFast ((bpEvs.drop 27000).take 500)) ++ (eiPureFast ((bpEvs.drop 27500).take 500)) ++ (eiPureFast ((bpEvs.drop 28000).take 500)) ++ (eiPureFast ((bpEvs.drop 28500).take 500)) ++ (eiPureFast ((bpEvs.drop 29000).take 500)) ++ (eiPureFast ((bpEvs.drop 29500).take 500)) ++ (eiPureFast ((bpEvs.drop 30000).take 500)) ++ (eiPureFast ((bpEvs.drop 30500).take 500)) ++ (eiPureFast ((bpEvs.drop 31000).take 500)) ++ (eiPureFast ((bpEvs.drop 31500).take 500)) ++ (eiPureFast ((bpEvs.drop 32000).take 500)) ++ (eiPureFast ((bpEvs.drop 32500).take 500)) ++ (eiPureFast ((bpEvs.drop 33000).take 500)) ++ (eiPureFast ((bpEvs.drop 33500).take 500)) ++ (eiPureFast ((bpEvs.drop 34000).take 500)) ++ (eiPureFast ((bpEvs.drop 34500).take 500)) ++ (eiPureFast ((bpEvs.drop 35000).take 500)) ++ (eiPureFast ((bpEvs.drop 35500).take 500)) ++ (eiPureFast ((bpEvs.drop 36000).take 500)) ++ (eiPureFast ((bpEvs.drop 36500).take 500)) ++ (eiPureFast ((bpEvs.drop 37000).take 500)) ++ (eiPureFast ((bpEvs.drop 37500).take 500)) ++ (eiPureFast ((bpEvs.drop 38000).take 500)) ++ (eiPureFast ((bpEvs.drop 38500).take 500)) ++ (eiPureFast ((bpEvs.drop 39000).take 500)) ++ (eiPureFast ((bpEvs.drop 39500).take 500)) ++ (eiPureFast ((bpEvs.drop 40000).take 500)) ++ (eiPureFast ((bpEvs.drop 40500).take 500)) ++ (eiPureFast ((bpEvs.drop 41000).take 500)) ++ (eiPureFast ((bpEvs.drop 41500).take 500)) ++ (eiPureFast ((bpEvs.drop 42000).take 225)) ++ (eiPureFast ((bpEvs.drop 42225).take 226)) ++ eiPureFast (bpEvs.drop 42451) := by
  conv_lhs => rw [eiEvs_decompP]
  repeat rw [eiPureFast_append]

theorem eiProd_decompK : eiKFast bpScalars.1 bpScalars.2.1 bpEvs = (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 0).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 2000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 4000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 6000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 8000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 10000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 12000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 14000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 16000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 18000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 20000).take 2000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 22000).take 1000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 23000).take 1000)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 25000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 25500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 26000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 26500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 27000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 27500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 28000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 28500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 29000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 29500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 30000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 30500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 31000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 31500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 32000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 32500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 33000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 33500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 34000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 34500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 35000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 35500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 36000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 36500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 37000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 37500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 38000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 38500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 39000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 39500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 40000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 40500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 41000).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 41500).take 500)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 42000).take 225)) ++ (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 42225).take 226)) ++ eiKFast bpScalars.1 bpScalars.2.1 (bpEvs.drop 42451) := by
  conv_lhs => rw [eiEvs_decompP]
  repeat rw [eiKFast_append]

theorem eiProd_decompL : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpEvs).map (fun x => Nat.shiftLeft x.2 x.1)) = ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 0).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 2000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 4000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 6000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 8000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 10000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 12000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 14000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 16000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 18000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 20000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 22000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 23000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 25500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 26500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 27500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 28500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 29500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 30500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 32500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 33500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 34500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 35500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 36500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 37500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 38500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 39500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40500).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 40750).take 250)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 41500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42000).take 225)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 42225).take 226)).map (fun x => Nat.shiftLeft x.2 x.1)) ++ ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 (bpEvs.drop 42451)).map (fun x => Nat.shiftLeft x.2 x.1)) := by
  conv_lhs => rw [eiEvs_decompL]
  rw [eiLocFast_append, List.map_append]
  repeat rw [eiLocFast_append, List.map_append]

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2fin1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
