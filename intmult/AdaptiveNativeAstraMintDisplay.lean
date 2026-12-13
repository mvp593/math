/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintTitle

/-! Reprice local commands uniformly *before* choosing the production
parameter. The same degree is available for every cutoff, Ready clock,
packet, and query in the schedule. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open NativeAstraChart.Slab.Setup NativeAstraChart
open NativeFourier InterchangeFrameExec NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

abbrev W (parameter : ℕ) (i : WidePacket cutoff) := largeR (interchangeArity parameter i.val.n)

def budget (parameter d : ℕ) (i : WidePacket cutoff) :=
  Entry.scale parameter i 100000 * W parameter i ^ d

theorem ceiling {d : ℕ} (h : d ≤ parameter) (i : WidePacket cutoff) :
    budget parameter d i ≤ Entry.allowance parameter i :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) h)

theorem grow (d : ℕ) (i : WidePacket cutoff) :
    scale (parameter := parameter) i ≤ budget parameter d i :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.two_pow_pos _))

theorem paid (d : ℕ) : NativeAstraChart.Fits (budget parameter d)
    (fun i => ((page H i).N+1)*((page H i).R+1)^d) := by
  obtain ⟨K,h⟩ := (sizePaid H).succ
  refine ⟨K*2*(2^d),fun i => ?_⟩
  let a := Entry.scale parameter i 100000
  let r := W parameter i
  have ha : 1 ≤ a := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hr : 1 ≤ r := Nat.two_pow_pos _
  have hx : (page H i).N + 1 ≤ K*(2*a) :=
    (h i).trans (Nat.mul_le_mul_left K (show a+1 ≤ 2*a by omega))
  have hy : ((page H i).R+1)^d ≤ (2*r)^d :=
    Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) _
  refine (Nat.mul_le_mul hx hy).trans (le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  change _ ≤ K*2*2^d*(a*r^d)
  rw [mul_pow]; exact le_of_eq (by ac_rfl)

theorem issue : ∃ d, ∀ {cutoff parameter : ℕ} (L : Ready cutoff parameter),
    Pass (budget parameter d) L.clock.radices.context (fun i => (page L i).stages) := by
  obtain ⟨d,h⟩ := Page.schedule
  refine ⟨d,?_⟩
  intro k p L
  have h₁ : Pass (budget p d) L.clock.radices.context (fun i => (page L i).title) :=
    BoundedTask.mono (title L) (grow d) (grow d)
  have h₂ : NativeAstraChart.Fits (budget p d) (fun i => bill Page.R Page.n d (page L i)) :=
    (paid L d).mono (fun i => Nat.mul_le_mul_right _ (Nat.succ_le_succ (page L i).n_le))
  exact h₁.trans (Pass.ofTask (h.on (page L)) h₂ h₂)

#print axioms ceiling
#print axioms issue
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
