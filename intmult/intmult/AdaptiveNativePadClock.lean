/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePadFigure
import AdaptiveNativePadDom
import AdaptiveNativePadBits
import AdaptiveNativeGateHeader
import AdaptiveNativeLargeShape
import AdaptiveNativePadGrade
import AdaptiveNativePadProduct
import AdaptiveNativePadQuotient

namespace AdaptiveTape.NativeLarge
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot.AdaptiveTape
open InterchangeFrameExec InterchangePivotHeader NativeShiftFigure NativePairLoop.Path
noncomputable section
set_option maxHeartbeats 1200000

/-- A single arity-dependent factorial multiple, rather than a different
packet layout for each shift row. Its unused factor is a spectator. -/
def capacity (m : ℕ) := Nat.factorial (m ^ 10) ^ (3 * (largeR m)^12)

theorem capacity_pos (m : ℕ) : 0 < capacity m := Nat.pow_pos (Nat.factorial_pos _)

theorem capacity_split {m : ℕ} (hm : 2 ≤ m) (β : Fin m → ZMod 2) (start : ℤ)
    {ph : ℕ → ℕ} (hs : PhaseRadixSpec ph) :
    let f := Formula.predictor β start (largeG m)
    let a := largeRadixProd ph f
    0 < padSpectator m a ∧ padSpectator m a * a = capacity m := by
  obtain ⟨hv,hg,ht⟩ := large_predictor_bounds hm β start
  have hd := largeRadixProd_dvd_factorial_pow hs _ hv hg
  have H := padSpectator_pos_mul_clog hm (largeG_le_pow_ten hm) ht
    (large_predictor_radix hm β start hs).1 hd
  exact ⟨H.1,H.2.1⟩

variable {cutoff parameter : ℕ}

def Width (parameter n : ℕ) :=
  stageReserve parameter n + interchangeArity parameter n + stageReserve parameter n +
    (2 + interchangeArity parameter n)^100000 * shiftR parameter n ^ parameter ≤ n

theorem capacity_mint (hpar : 40000 ≤ parameter)
    (hw : ∀ i : WidePacket cutoff, Width parameter i.val.n) :
    Carry.Figure (descRegime cutoff)
      (fun i => capacity (interchangeArity parameter i.val.n)) := by
  apply padFigure_figure cutoff parameter
  apply shiftR_realizes_of_le_width
  intro i
  have h := hw i
  unfold Width at h
  have ha : shiftR parameter i.val.n ≤ shiftR parameter i.val.n ^ parameter :=
    Nat.le_self_pow (by omega) _
  exact ha.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega :
    0 < 2 + interchangeArity parameter i.val.n))).trans ((Nat.le_add_left _ _).trans h))

theorem capacity_header (hpar : 40000 ≤ parameter) (n : ℕ) :
    Nat.clog 2 (shiftR parameter n * capacity (interchangeArity parameter n)) ≤
      (2 + interchangeArity parameter n)^90000 * shiftR parameter n ^ parameter :=
  clog_shiftR_mul_le (capacity_pos _) (large_factorial_clog_le (m := interchangeArity parameter n)
    (NativeLedger.frameArity_ge_two _ _) (by omega : 12 ≤ parameter))

#print axioms capacity_split
#print axioms capacity_mint
#print axioms capacity_header
end
end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
