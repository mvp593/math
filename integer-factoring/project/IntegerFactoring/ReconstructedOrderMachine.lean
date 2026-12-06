/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ReconstructedOrder
import IntegerFactoring.ExponentSaturationMachine
import IntegerFactoring.RationalReconstructionMachine
import IntegerFactoring.RelationEliminationMachine

namespace IntegerFactoring

open Groundwork

private abbrev OrderReconstructionInput := Nat × Nat × ScaledRelationPoint × Nat × Nat × List Bool

theorem reconstructVerifiedOrder_polyT : PolyT (fun p : OrderReconstructionInput =>
    reconstructVerifiedOrder p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := OrderReconstructionInput
  have args := PolyT.snd (PolyT.snd (PolyT.id' (α := P)))
  have point := PolyT.fst args
  have hr := PolyT.comp reconstructedExponent_polyT
    (PolyT.prodMk (PolyT.fst point) (PolyT.prodMk (PolyT.snd point) (PolyT.snd args)))
  have input := PolyT.id' (α := P × Nat)
  have ctx := PolyT.fst input
  have answer := PolyT.snd input
  have hv := PolyT.comp verifyOrder_polyT (PolyT.prodMk (PolyT.fst ctx)
    (PolyT.prodMk (PolyT.fst (PolyT.snd ctx)) answer))
  have ha := PolyT.ite' (PolyT.decide_eq_true hv) (PolyT.some' answer) (PolyT.const none)
  exact PolyT.optionElim (f := fun (p : P) e => if verifyOrder p.1 (p.2.1, e) then some e else none)
    hr (PolyT.const none) ha

private abbrev UnitOrderInput := (Nat × Nat × Nat × Nat) × ScaledRelationPoint × Nat × Nat × List Bool

theorem reconstructVerifiedUnitOrder_polyT : PolyT (fun p : UnitOrderInput =>
    reconstructVerifiedUnitOrder p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1
      p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := UnitOrderInput
  have args := PolyT.snd (PolyT.id' (α := P))
  have point := PolyT.fst args
  have hr := PolyT.comp reconstructedExponent_polyT
    (PolyT.prodMk (PolyT.fst point) (PolyT.prodMk (PolyT.snd point) (PolyT.snd args)))
  have input := PolyT.id' (α := P × Nat)
  have ctx := PolyT.fst (PolyT.fst input)
  have times := PolyT.snd (PolyT.snd ctx)
  have answer := PolyT.mul (PolyT.const 2) (PolyT.mul (PolyT.fst times) (PolyT.snd input))
  have hv := PolyT.comp verifyOrder_polyT (PolyT.prodMk (PolyT.fst ctx)
    (PolyT.prodMk (PolyT.fst (PolyT.snd ctx)) answer))
  have check := PolyT.decide_and (PolyT.decide_le answer (PolyT.snd times)) (PolyT.decide_eq_true hv)
  have ha := PolyT.ite' check (PolyT.some' answer) (PolyT.const none)
  exact PolyT.optionElim (f := fun (p : P) m =>
    let e := 2 * (p.1.2.2.1 * m)
    if e ≤ p.1.2.2.2 ∧ verifyOrder p.1.1 (p.1.2.1, e) = true then some e else none)
    hr (PolyT.const none) ha

private abbrev RoundedOrderInput := Nat × Nat × (List Bool × List RelationEquation × List Int) × Nat × Nat × List Bool

theorem solveRoundedOrderSlots_polyT : PolyT (fun p : RoundedOrderInput =>
    solveRoundedOrderSlots p.1 p.2.1 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2
      p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := RoundedOrderInput
  have data := PolyT.fst (PolyT.snd (PolyT.snd (PolyT.id' (α := P))))
  have hs := PolyT.comp solveRelationSystemSlots_polyT (PolyT.prodMk
    (PolyT.prodMk (PolyT.fst data) (PolyT.fst (PolyT.snd data))) (PolyT.snd (PolyT.snd data)))
  have input := PolyT.id' (α := P × ScaledRelationPoint)
  have ctx := PolyT.fst input
  have caps := PolyT.snd (PolyT.snd (PolyT.snd ctx))
  have hv := PolyT.comp reconstructVerifiedOrder_polyT
    (PolyT.prodMk (PolyT.fst ctx) (PolyT.prodMk (PolyT.fst (PolyT.snd ctx))
      (PolyT.prodMk (PolyT.snd input) caps)))
  exact PolyT.optionElim (f := fun (p : P) point =>
    reconstructVerifiedOrder p.1 p.2.1 point p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    hs (PolyT.const none) hv

private abbrev RoundedUnitOrderInput := (Nat × Nat × Nat × Nat) ×
  (List Bool × List RelationEquation × List Int) × Nat × Nat × List Bool

theorem solveRoundedUnitOrderSlots_polyT : PolyT (fun p : RoundedUnitOrderInput =>
    solveRoundedUnitOrderSlots p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
      p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := RoundedUnitOrderInput
  have data := PolyT.fst (PolyT.snd (PolyT.id' (α := P)))
  have hs := PolyT.comp solveRelationSystemSlots_polyT (PolyT.prodMk
    (PolyT.prodMk (PolyT.fst data) (PolyT.fst (PolyT.snd data))) (PolyT.snd (PolyT.snd data)))
  have input := PolyT.id' (α := P × ScaledRelationPoint)
  have ctx := PolyT.fst input
  have caps := PolyT.snd (PolyT.snd ctx)
  have hv := PolyT.comp reconstructVerifiedUnitOrder_polyT
    (PolyT.prodMk (PolyT.fst ctx) (PolyT.prodMk (PolyT.snd input) caps))
  exact PolyT.optionElim (f := fun (p : P) point =>
    reconstructVerifiedUnitOrder p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 point
      p.2.2.1 p.2.2.2.1 p.2.2.2.2) hs (PolyT.const none) hv

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
