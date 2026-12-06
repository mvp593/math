/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicLogs
import ToTuring.Lib.Int
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

theorem floorDivNat_polyT : PolyT (fun p : ℤ × ℕ => floorDivNat p.1 p.2) := by
  have hx := PolyT.fst (PolyT.id' (α := Int × Nat))
  have hd := PolyT.snd (PolyT.id' (α := Int × Nat))
  have ha := PolyT.natAbs hx
  have hnonnegative := PolyT.natCast (PolyT.div ha hd)
  have hnegative := PolyT.negZ (PolyT.natCast
    (PolyT.add (PolyT.div (PolyT.sub ha (PolyT.const 1)) hd) (PolyT.const 1)))
  exact PolyT.ite' (PolyT.decide_eq hd (PolyT.const 0)) (PolyT.const 0)
    (PolyT.ite' (PolyT.decide_ltZ hx (PolyT.const 0)) hnegative hnonnegative)

theorem signedRemainder_polyT : PolyT (fun p : Int × Nat => p.1 % Int.ofNat p.2) := by
  have hp := PolyT.id' (α := Int × Nat)
  have h : PolyT (fun p : Int × Nat => p.1 - (p.2 : Int) * floorDivNat p.1 p.2) := by
    exact PolyT.subZ (PolyT.fst hp) (PolyT.mulZ (PolyT.natCast (PolyT.snd hp)) floorDivNat_polyT)
  exact h.congr (fun p => by simp only [floorDivNat_spec, Int.emod_def, Int.ofNat_eq_natCast])

theorem signedRemainderToNat_polyT : PolyT (fun p : Int × Nat => (p.1 % Int.ofNat p.2).toNat) :=
  PolyT.toNat signedRemainder_polyT

private abbrev RoundingInput := Int × Nat × List Bool

private def dyadicRoundWeight (p : RoundingInput) : Nat := 2 ^ p.2.2.length

private def dyadicRoundArgs (p : RoundingInput) : Int × Nat :=
  (2 * p.1 * Int.ofNat (dyadicRoundWeight p) + Int.ofNat p.2.1, 2 * p.2.1)

private theorem dyadicRoundWeight_polyT : PolyT dyadicRoundWeight :=
  PolyT.two_pow (Unary.of_length (PolyT.snd (PolyT.snd (PolyT.id' (α := RoundingInput)))))

private theorem dyadicRoundArgs_polyT : PolyT dyadicRoundArgs := by
  have input := PolyT.id' (α := RoundingInput)
  have hd := PolyT.fst (PolyT.snd input)
  have hx := PolyT.fst input
  have hnum := PolyT.addZ
    (PolyT.mulZ (PolyT.mulZ (PolyT.const 2) hx) (PolyT.natCast dyadicRoundWeight_polyT)) (PolyT.natCast hd)
  exact PolyT.prodMk hnum (PolyT.mul (PolyT.const 2) hd)

private theorem dyadicRoundArgs_spec (p : RoundingInput) :
    floorDivNat (dyadicRoundArgs p).1 (dyadicRoundArgs p).2 = roundDyadic p.1 p.2.1 p.2.2.length := by
  rw [floorDivNat_spec]
  change (2 * p.1 * ((2 ^ p.2.2.length : Nat) : Int) + (p.2.1 : Int)) / ((2 * p.2.1 : Nat) : Int) = _
  unfold roundDyadic
  push_cast <;> rfl

theorem roundDyadic_polyT : PolyT (fun p : RoundingInput => roundDyadic p.1 p.2.1 p.2.2.length) :=
  (PolyT.comp (f := fun q : Int × Nat => floorDivNat q.1 q.2) floorDivNat_polyT dyadicRoundArgs_polyT).congr
    dyadicRoundArgs_spec

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
