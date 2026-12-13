/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDisplay
import AdaptiveNativeAstraGatesSingle

namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Wing.Group
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {I : Type} (w : I → WidePacket cutoff)

private theorem reorderPrice (c u v w z : ℕ) :
    c * (u*v) * (2 * (w*z)) = c*u*2*(w*(v*z)) := by
  rw [← mul_assoc c, mul_mul_mul_comm (c*u) v, mul_left_comm v w z]

/-- Multiplying the full one-letter allowance by a polynomial in the
number of physical pencil rows costs only a fixed increase of exponent. -/
theorem loopPrice {d C : ℕ} (e : ℕ) {n : I → ℕ}
    (hn : ∀ j, n j ≤ C * (W parameter (w j)+1)^d) :
    NativeAstraChart.Fits (fun j => budget parameter (d+e) (w j))
      (fun j => n j * (budget parameter e (w j)+1)) := by
  refine ⟨C * 2^d * 2,?_⟩
  intro j
  let r := W parameter (w j)
  let a := Entry.scale parameter (w j) 100000
  have hr : 1 ≤ r := Nat.two_pow_pos _
  have ha : 1 ≤ a := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hp : 1 ≤ a*r^e := Nat.mul_pos ha (Nat.pow_pos hr)
  have h : n j ≤ C * (2*r)^d := (hn j).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show r + 1 ≤ 2*r by omega) _))
  refine (Nat.mul_le_mul h (show a*r^e+1 ≤ 2*(a*r^e) by omega)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  change _ ≤ _ * (a*r^(d+e))
  rw [pow_add,mul_pow]
  exact (reorderPrice C (2^d) (r^d) a (r^e)).le

theorem cellPrice (e : ℕ) (x : ∀ j, Slice.Cell H (w j)) :
    NativeAstraChart.Fits (fun j => budget parameter e (w j)) (fun j => Code.size (x j).code) := by
  refine ⟨32,?_⟩
  intro j
  have h := (x j).size_le (job_slack H.clock.radices (w j))
  have r := (Nat.le_mul_of_pos_left (rate (H.clock.radices.job (w j))) (Slab.positive H.clock.radices (w j))).trans
    (Slab.rate_le H.clock.radices (w j))
  have g := grow (parameter := parameter) e (w j)
  unfold Setup.scale at g
  exact h.trans ((Nat.mul_le_mul_left 16 r).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left 32 (g.trans (Nat.le_succ _))))

#print axioms loopPrice
#print axioms cellPrice
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
