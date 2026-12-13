/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictAccess
import AdaptiveWalshVisitZero

/-! Coefficient preparation and the actual two-bank read/rounded-write,
using the exact-fraction semantics but *not* its giant unary spelling. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

structure Cell where
  atPin : Address
  x : atPin.p.Bank
  y : atPin.p.Bank

abbrev Cell.p (c : Cell) := c.atPin.p

def banks (c : Cell) := (c.p.words c.x, c.p.words c.y)

variable (mode : Mode)

def result (c : Cell) : c.p.Bank := fun j =>
  walshGrainMulAdd (exactFraction (ideal mode c.atPin)) (c.x j) (c.y j)

def input (c : Cell) := send (address mode c.atPin,banks c)
def out (c : Cell) := send (c.p.words (result mode c))

def meter (c : Cell) := cost (q mode c.atPin)
def area (c : Cell) := (count (A c.p.k) c.p.s + 1)*(768*c.p.k + 2*meter mode c + 52)

theorem roundtrip (c : Cell) :
    walshMomentScan (q mode c.atPin,banks c) = c.p.words (result mode c) := by
  unfold banks Parent.words
  simp only [Function.comp_def,walshMomentScan_records,correct,result]

theorem scan : ∃ d C : ℕ, let m (c : Cell) := C*(c.p.k+1)^d
    BoundedTask (fun c => m c + (16384*meter mode c+8)*area mode c)
      (fun c => max (m c + size (banks c)) (16392*area mode c)) (input mode) (out mode) := by
  obtain ⟨d,C,h⟩ := access_bounded mode
  have first := (h.on Cell.atPin).left (fun c => send (banks c))
  have last := walshMomentScan_volume (fun c : Cell => c.p.k) (fun c => count (A c.p.k) c.p.s)
    (fun c => q mode c.atPin) Cell.x Cell.y
  refine ⟨d,C,first.compose (last.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_)⟩
  exact fun c => congrArg send (roundtrip mode c)

theorem area_le (c : Cell) (h : walshShiftCount c.p.k ≤ c.p.k) : area mode c ≤ 70*c.p.volume := by
  let n := count (A c.p.k) c.p.s
  have hn : 0 < n := by
    unfold n count PhysicalWalshNode.inner
    exact Nat.mul_pos c.p.s.pref_pos (Nat.mul_pos (by positivity) c.p.s.suff_pos)
  have b : meter mode c ≤ 6000*c.p.k := (short mode c.atPin).trans (Nat.mul_le_mul_left _ h)
  apply (Nat.mul_le_mul (show n+1 ≤ 2*n by omega)
    (show 768*c.p.k+2*meter mode c+52 ≤ 35*(384*c.p.k+24) by omega)).trans
  change 2*n* _ ≤ 70*(n*(384*c.p.k+24)+1)
  ring_nf; omega

theorem banks_le (c : Cell) : size (banks c) ≤ 2*c.p.volume+1 := by
  rw [banks,size_prod]
  dsimp only
  have h := c.p.words_le c.x
  have g := c.p.words_le c.y
  omega

#print axioms roundtrip
#print axioms scan
#print axioms area_le
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
