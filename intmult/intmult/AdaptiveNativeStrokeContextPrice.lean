/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRequest

namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open NativeAstraChart.Slab.Setup NativeAstraChart NativeFourier InterchangeFrameExec NativeLarge
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

/-- The context may be long. Charge its actual size, not a polynomial
in the small packet metadata, on each traversal. -/
def workingVolume (i : WidePacket cutoff) :=
  (destBits H.clock i).length + Code.size (H.clock.radices.context i)

theorem workingPaid (d : ℕ) : NativeAstraChart.Fits (budget parameter d)
    (bill (W parameter) (workingVolume H) d) := by
  have bits : NativeAstraChart.Fits (scale (parameter := parameter))
      (fun i => (destBits H.clock i).length) :=
    (sizePaid H).mono (fun i => (plan H i).size.ge)
  obtain ⟨K,h⟩ := (bits.add (meta_paid H.clock.radices)).succ
  refine ⟨K*2*(2^d),fun i => ?_⟩
  let a := Entry.scale parameter i 100000
  let r := W parameter i
  have ha : 1 ≤ a := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hr : 1 ≤ r := Nat.two_pow_pos _
  have hx : workingVolume H i + 1 ≤ K*(2*a) :=
    (h i).trans (Nat.mul_le_mul_left _ (show a+1 ≤ 2*a by omega))
  have hy : (r+1)^d ≤ (2*r)^d := Nat.pow_le_pow_left (by omega) _
  refine (Nat.mul_le_mul hx hy).trans (le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  change _ ≤ K*2*2^d*(a*r^d)
  rw [mul_pow]; exact le_of_eq (by ac_rfl)

variable {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y} {R N : I → ℕ}

theorem workingRequest (run : Fast R N x y) : ∃ d, ∀ {c t : ℕ} (L : Ready c t)
    {J : Type} (i : J → WidePacket c) (a : J → I),
    (∀ j, R (a j) ≤ W t (i j)) → (∀ j, N (a j) ≤ workingVolume L (i j)) →
    Pass (fun j => budget t d (i j)) (fun j => x (a j)) (fun j => y (a j)) := by
  obtain ⟨d,h⟩ := run
  refine ⟨d,?_⟩
  intro c t L J i a hr hn
  have price : NativeAstraChart.Fits (fun j => budget t d (i j)) (fun j => bill R N d (a j)) := by
    obtain ⟨K,hK⟩ := workingPaid L d
    refine ⟨K,fun j => le_trans ?_ (hK (i j))⟩
    exact Nat.mul_le_mul (Nat.succ_le_succ (hn j)) (Nat.pow_le_pow_left (Nat.succ_le_succ (hr j)) _)
  exact Pass.ofTask (h.on a) price price

#print axioms workingPaid
#print axioms workingRequest
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
