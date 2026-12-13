/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGoodTail
import AdaptiveNativeGoodSign
import AdaptiveNativeGoodOrder
import AdaptiveNativeGoodCover
import AdaptiveNativeGoodChecks
import AdaptiveNativeRepairSpectrum

namespace AdaptiveTape.NativeGood
open OAI.LinearAlgebra.FiniteFourier
open NativeLabelWire.Repair.Data
noncomputable section
set_option maxHeartbeats 1000000

abbrev rows (m : ℕ) := 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))

variable {F K : Type} [Field F] [Fintype F] [Field K] {m : ℕ}

/-- Index the exceptional set by the coefficient tuple, not its projection:
distinct rows that generate equal shifts remain distinct solve variables. -/
def compactSlice (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : K) 2)
    (digit : F ≃ Fin (2 ^ Nat.clog 2 m))
    (project : F →+ ZMod 2) (hp : Function.Surjective project)
    (node : Fin m → F) (hn : Function.Injective node)
    (sign : Fin m → ZMod 2) (points : Fin (rows m) → K) (hd : Function.Injective points)
    (x : Fin (rows m) → K) : Slice K (rows m) := by
  let e := rowOrderEquiv (v := 6 * Nat.clog 2 m) digit
  let S := compactExceptionalShifts (v := 6 * Nat.clog 2 m) project node sign
    (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1)
  have hf : Fintype.card F = 2 ^ Nat.clog 2 m := (Fintype.card_congr digit).trans (Fintype.card_fin _)
  exact {
    nodes := points
    distinct := hd
    pred := fun i => (compactValue project node sign (e.symm i) : K)
    sign := countQueryProduct hζ sign
    sq := countQueryProduct_pow hζ sign
    x := x
    j := S.card
    s := rows m / m^3
    bad := badEmbedding e S
    room := nativeGood_compactExceptionalShifts_card hm hf project hp node hn sign
    good := fun i hi => compactValue_good hζ project node sign (e.symm i)
      ((badEmbedding_not_mem_range_iff e S i).mp hi) }

#print axioms compactSlice
end
end AdaptiveTape.NativeGood
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
