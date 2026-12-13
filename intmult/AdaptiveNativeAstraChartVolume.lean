/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartVisit
import AdaptiveNativeStagePrime

/-! Every dispatched `Slice.child`, descriptor included, costs at most a
constant times `(2+packetLogWidth)*V`.  Neither prefix count nor clock
cardinality is a setup factor in this bound. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Carry
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open NativeLiveFrame InterchangeFrameExec InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 600000
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter}

private theorem cap_log {m : ℕ} {p : Packet} (hm : m ≤ p.n) :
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

namespace Visit

theorem descriptor : ∃ K : ℝ, 1 ≤ K ∧ ∀ v : Visit D,
    (packetVolume v.sheet.child : ℝ) ≤ K * (2 + packetLogWidth v.p) * (v.V : ℝ) := by
  obtain ⟨C,hC⟩ := Slice.childVolume
  refine ⟨20*(C+1),by linarith [Nat.cast_nonneg (α := ℝ) C],fun v => ?_⟩
  have h₁ : v.arity ≤ v.p.n := (Nat.le_mul_of_pos_left _ v.smaller.1).trans v.contract
  have h₂ : v.sheet.packetCost + 1 ≤ (4*v.cap+10) * v.V := by
    have h := v.payload_rate; have hp : 1 ≤ v.V := packetVolume_pos _
    rw [Nat.add_mul] at h ⊢; omega
  have h₃ : packetVolume v.sheet.child ≤ C * ((4*v.cap+10)*v.V) :=
    (Nat.le_succ _).trans ((hC v.sheet.cut).trans (Nat.mul_le_mul_left _ h₂))
  have h₄ : (packetVolume v.sheet.child : ℝ) ≤ C * ((4*(v.cap:ℝ)+10)*(v.V:ℝ)) := by
    exact_mod_cast h₃
  have h₅ : (4*(v.cap:ℝ)+10) ≤ 20*(2+packetLogWidth v.p) := by
    have h : (v.cap:ℝ) ≤ 3 + 2*packetLogWidth v.p := cap_log h₁
    linarith [packetLogWidth_ge_one v.p]
  have h₆ : (0:ℝ) ≤ packetLogWidth v.p := zero_le_one.trans (packetLogWidth_ge_one v.p)
  calc (packetVolume v.sheet.child : ℝ)
      ≤ C * ((4*(v.cap:ℝ)+10)*(v.V:ℝ)) := h₄
    _ ≤ ((C:ℝ)+1) * ((20*(2+packetLogWidth v.p))*(v.V:ℝ)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h₅ (by positivity)) (by positivity)
        (by positivity)
    _ = _ := by ring

#print axioms descriptor
end Visit
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
