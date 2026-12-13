/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintFinale

/-! Absorb both loop lengths in the chosen multiplier, keeping the
coefficient producer exponent independent of the growth parameter. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeAstraChart NativeFourier
open InterchangeFrameExec NativeLarge
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

private theorem tariff {r m s x : ℕ} (hm : m ≤ r) (hs : s ≤ m^10) (hr : 0 < r) (hx : 0 < x) :
    (s+1)*((m+1)*(x+1)+1) ≤ 10 * (x*r^11) := by
  have h₁ : s+1 ≤ 2*r^10 := by
    have := hs.trans (Nat.pow_le_pow_left hm _)
    have : 0 < r^10 := Nat.pow_pos hr
    omega
  have h₂ : (m+1)*(x+1) ≤ 4*(r*x) := by
    refine (Nat.mul_le_mul (by omega : m+1 ≤ 2*r) (by omega : x+1 ≤ 2*x)).trans ?_
    exact le_of_eq (by ring)
  have h₃ : (m+1)*(x+1)+1 ≤ 5*(r*x) := by have := Nat.mul_pos hr hx; omega
  exact (Nat.mul_le_mul h₁ h₃).trans (le_of_eq (by ring))

theorem mono {d e : ℕ} (h : d ≤ e) (i : WidePacket cutoff) :
    budget parameter d i ≤ budget parameter e i :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) h)

theorem absorbed {d : ℕ} (h : d+11 ≤ parameter) :
    NativeAstraChart.Fits (Entry.allowance parameter) ((score H).outer (budget parameter d)) := by
  refine ⟨10,fun i => ?_⟩
  have b := (plan H i).B.arity
  have hr : 0 < W parameter i := Nat.two_pow_pos _
  have hx : 0 < budget parameter d i :=
    (show 0 < Entry.scale parameter i 100000 from Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))).trans_le
      (grow d i)
  have hc : (score H).outer (budget parameter d) i ≤ 10*(budget parameter d i * W parameter i ^ 11) :=
    tariff (NativePrice.le_largeR b) (height_bound b) hr hx
  refine hc.trans (Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_succ _)))
  have g : budget parameter d i * W parameter i ^ 11 = budget parameter (d+11) i := by
    unfold budget; rw [pow_add,Nat.mul_assoc]
  exact g.le.trans (ceiling h i)

#print axioms absorbed
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
