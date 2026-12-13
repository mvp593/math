/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartBulk
import AdaptiveNativeAstraChartSetup

/-! An actual batch of at most `2*N` recursive exchanges costs polylog
width times *one* parent volume, with no arity or clock factor. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Carry
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open Layout InterchangeFrameExec InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 760000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter) (i : WidePacket cutoff)

abbrev N := labels (D.job i)

theorem positive : 0 < N D i := (D.job i).1.labelsPositive

theorem weight : N D i * total (D.job i) ≤ 2 * packetVolume i.val :=
  (absorb (job_slack D i)).trans ((Nat.le_add_right _ _).trans (pad_vol_le D i))

theorem rate_le : N D i * rate (D.job i) ≤ 2 * Entry.scale parameter i 100000 := by
  unfold rate; rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul_right _ (weight D i)).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine Nat.mul_le_mul (Nat.le_succ _) ?_
  rw [Nat.add_comm]
  exact (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))

private theorem word_log {m : ℕ} {p : Packet} (hm : m ≤ p.n) :
    (wordCap m : ℝ) ≤ 3 + 2*packetLogWidth p := by
  let n := (born (m+2)).length
  have hp : 0 < n := by unfold n; rw [birth (show 0 < m+2 by omega)]; simp
  have hs : 2^(n-1) ≤ 2 + p.n :=
    (AdaptiveNativeStagePrime.pow_length_sub_one_le_born (show 0 < m+2 by omega)).trans (by omega)
  have hs' : (2:ℝ)^(n-1) ≤ 2 + p.n := by exact_mod_cast hs
  have hh := (Real.log_le_log (by positivity) hs').trans
    (le_max_right (1:ℝ) (Real.log (2 + p.n)))
  rw [Real.log_pow,Nat.cast_sub hp,Nat.cast_one] at hh
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hl₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : ((n:ℝ)-1) * (1/2) ≤ packetLogWidth p :=
    (mul_le_mul_of_nonneg_left hl₂ (by linarith)).trans hh
  change ((n + 2 : ℕ) : ℝ) ≤ _; push_cast; linarith

theorem charge : ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : WidePacket cutoff) (a : Demand (D.job i)),
    (N D i : ℝ)*(packetVolume (a.child (job_slack D i)) : ℝ) ≤
      K * (2 + packetLogWidth i.val) * (packetVolume i.val : ℝ) := by
  obtain ⟨C,hC⟩ := Slice.childVolume
  refine ⟨60*((C:ℝ)+1),by linarith [Nat.cast_nonneg (α := ℝ) C],fun i a => ?_⟩
  let v := a.leaf (job_slack D i)
  have h : packetVolume (a.child (job_slack D i)) ≤ C * ((4*v.cap+38)*v.T) :=
    (Nat.le_succ _).trans ((hC v.sheet.cut).trans (Nat.mul_le_mul_left _ v.cost))
  have hh : N D i * packetVolume (a.child (job_slack D i)) ≤ C * ((4*v.cap+38)*(2*packetVolume i.val)) :=
    (Nat.mul_le_mul_left _ h).trans ((le_of_eq (by ac_rfl)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight D i))))
  have ht : (N D i : ℝ)*(packetVolume (a.child (job_slack D i)) : ℝ) ≤
      C * ((4*(v.cap:ℝ)+38)*(2*(packetVolume i.val:ℝ))) := by exact_mod_cast hh
  have hm : m (D.job i) ≤ i.val.n :=
    (Nat.le_mul_of_pos_left _ (width_pos _)).trans (width_drop _)
  have hw : (v.cap:ℝ) ≤ 3 + 2*packetLogWidth i.val := word_log hm
  have hb : (0:ℝ) ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
  calc (N D i : ℝ) * _ ≤ _ := ht
    _ ≤ ((C:ℝ)+1) * ((30*(2+packetLogWidth i.val))*(2*(packetVolume i.val:ℝ))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem guarded {X : Type} (l : List X) (w : X → ℝ) (n : ℕ) (K : ℝ)
    (h : ∀ x ∈ l, (n:ℝ)*w x ≤ K) : (n:ℝ)*(l.map w).sum ≤ (l.length:ℝ)*K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,add_mul,one_mul]
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith [h a List.mem_cons_self]

theorem bundle : ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : WidePacket cutoff) (l : List (Demand (D.job i))),
    l.length ≤ 2*N D i →
    (((Batch.calls (job_slack D i) l).map (fun q => (packetVolume q : ℝ))).sum ≤
      2*K * (2+packetLogWidth i.val) * (packetVolume i.val : ℝ)) ∧
    (∀ q ∈ Batch.calls (job_slack D i) l, (packetVolume q : ℝ) ≤
      K * (2+packetLogWidth i.val) * (packetVolume i.val : ℝ)) := by
  obtain ⟨K,hK,h⟩ := charge D
  refine ⟨K,hK,fun i l hl => ?_⟩
  let L := Batch.calls (job_slack D i) l
  let r := K * (2+packetLogWidth i.val) * (packetVolume i.val : ℝ)
  have h₁ : (0:ℝ) < N D i := by exact_mod_cast positive D i
  have h₂ : (1:ℝ) ≤ N D i := by exact_mod_cast positive D i
  have ht : 0 ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
  have hr : 0 ≤ r := by have : 0 ≤ K := zero_le_one.trans hK; unfold r; positivity
  have hw (q : Packet) (hq : q ∈ L) : (N D i : ℝ)*(packetVolume q : ℝ) ≤ r := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq; exact h i a
  constructor
  · have hn : L.length ≤ 2*N D i := by unfold L Batch.calls; rwa [List.length_map]
    have hn' : (L.length:ℝ) ≤ 2*(N D i : ℝ) := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ h₁
    exact (guarded L _ _ _ hw).trans ((mul_le_mul_of_nonneg_right hn' hr).trans (le_of_eq (by unfold r; ring)))
  · exact fun q hq => (le_mul_of_one_le_left (Nat.cast_nonneg _) h₂).trans (hw q hq)

#print axioms rate_le
#print axioms charge
#print axioms bundle
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
