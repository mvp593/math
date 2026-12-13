/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierRoll
import AdaptiveNativeThinFormCap
import AdaptiveNativeSlimBanks

/-! End-to-end substitution of the two skinny gate loops in the spatial
solve banks. No full-width transform and no loop of 2s chart calls. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j))
    {n p : ℕ} [Fact p.Prime] (hn : (batch j hm).N = n)
    (g : Generated p (batch j hm).m) (hp : 2 < p)

def output (y x : Fin n → ZMod p) : (batch j hm).Sheet :=
  let a := (batch j hm).form hn y x
  let c := (batch j hm).decode p (enter j hm hJ p a)
  (batch j hm).deposit p (leave j hm hJ p c)

include g hp in
theorem output_eq (y x : Fin n → ZMod p) :
    output j hm hJ hn y x = (batch j hm).slim hn y x := by
  let B := batch j hm
  have h₁ : B.Rectangular (B.form hn y x) := B.form_length hn g hp y x
  have h₂ (a : B.Sheet) : B.Rectangular (B.decode p a) := B.decode_length hn g hp a
  unfold output
  dsimp only
  rw [enter_eq _ _ _ _ _ h₁,leave_eq _ _ _ _ _ (h₂ _)]
  rfl

def banks (y x : Fin n → ZMod p) :=
  let z := output j hm hJ hn y x
  ((batch j hm).unstripe hn z Prod.fst,(batch j hm).unstripe hn z Prod.snd)

theorem banks_eq (hs : p ≤ (batch j hm).m + 2) (x : Fin n → ZMod p) :
    let B := batch j hm
    let v := B.six (g.setup hp) hn x
    banks j hm hJ hn (B.predict hn x) x = (residueBuffer v.z,residueBuffer v.fz) := by
  dsimp only [banks]
  rw [output_eq j hm hJ hn g hp]
  exact (batch j hm).solveBanks_eq hn g hp hs x

#print axioms output_eq
#print axioms banks_eq
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
