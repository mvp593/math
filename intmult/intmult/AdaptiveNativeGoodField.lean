/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGoodSlice
import AdaptiveNativeGoodNodes
import AdaptiveWalshTapeShift

namespace AdaptiveTape.NativeGood
open OAI.LinearAlgebra.FiniteFourier Polynomial NativeLabelWire.Repair.Data
noncomputable section
variable {p m : ℕ} [Fact p.Prime]

abbrev Extension (p m : ℕ) [Fact p.Prime] := GaloisField p (Nat.clog p (rows m))

theorem rows_ge_two (hm : 2 ≤ m) : 2 ≤ rows m := by
  have hd : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  exact Nat.le_self_pow (by positivity : Nat.clog 2 m * (6 * Nat.clog 2 m) ≠ 0) 2

/-- Use the exact monic binary-polynomial field of the shift tape, and the
first R coefficient tuples in the odd-characteristic extension for checks.
Both coordinate systems are shared by all frequencies. -/
def fieldSlice (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    {g : (ZMod 2)[X]} [Fact (Irreducible g)] (hg : g.Monic)
    (hd : g.natDegree = Nat.clog 2 m)
    (sign : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) :
    Slice (Extension p m) (rows m) := by
  letI := shiftFieldFintype hg
  have hpos : 0 < g.natDegree := hd.symm ▸ Nat.clog_pos (by decide : 1 < 2) hm
  have hfit : m ≤ 2 ^ g.natDegree := by rw [hd]; exact Nat.le_pow_clog (by decide) _
  let digit := (shiftFieldIndex hg).trans (finCongr (congrArg (fun a : ℕ => 2 ^ a) hd))
  exact compactSlice hm hζ digit (shiftFieldProject hg ⟨0,hpos⟩)
    (shiftFieldProject_surjective hg _) (shiftFieldNodes hg hfit)
    (shiftFieldNodes_injective hg hfit) sign (goodNode (p := p) (rows_ge_two hm))
    (goodNode_injective (p := p) (rows_ge_two hm)) x

#print axioms fieldSlice
end
end AdaptiveTape.NativeGood
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
