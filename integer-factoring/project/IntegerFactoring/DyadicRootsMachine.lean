/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicBisectionMachine
import IntegerFactoring.DyadicLogsMachine

namespace IntegerFactoring

open Groundwork

theorem markRootDistance_polyT : PolyT (fun p : ℤ × DyadicBracket => markRootDistance p.1 p.2) := by
  have input := PolyT.id' (α := Int × DyadicBracket)
  have bracket := PolyT.snd input
  have tail := PolyT.snd bracket
  have denom := PolyT.mul (PolyT.const 2) (PolyT.snd tail)
  have distance := PolyT.subZ (PolyT.mulZ (PolyT.fst input) (PolyT.natCast denom))
    (PolyT.addZ (PolyT.fst bracket) (PolyT.fst tail))
  exact (PolyT.prodMk (PolyT.natAbs distance) denom).congr (fun ⟨_, _, _, _⟩ => rfl)

theorem rootLogObservation_polyT :
    PolyT (fun p : ℤ × DyadicBracket × List Bool × List Bool =>
      rootLogObservation p.1 p.2.1 p.2.2.1.length p.2.2.2.length) := by
  let P := ℤ × DyadicBracket × List Bool × List Bool
  have input := PolyT.id' (α := P)
  have q := PolyT.comp markRootDistance_polyT
    (PolyT.prodMk (PolyT.fst input) (PolyT.fst (PolyT.snd input)))
  have hlog := PolyT.comp (f := fun p : Nat × Nat × List Bool × List Bool =>
    dyadicLogObservation p.1 p.2.1 p.2.2.1.length p.2.2.2.length) dyadicLogObservation_polyT
    (PolyT.prodMk (PolyT.fst q) (PolyT.prodMk (PolyT.snd q) (PolyT.snd (PolyT.snd input))))
  have invalid := PolyT.decide_or (PolyT.decide_eq (PolyT.fst q) (PolyT.const 0))
    (PolyT.decide_eq (PolyT.snd q) (PolyT.const 0))
  exact (PolyT.ite' invalid (PolyT.const none) (PolyT.some' hlog)).congr (fun _ => rfl)

theorem rootLogColumn_polyT :
    PolyT (fun p : Int × List DyadicBracket × List Bool × List Bool =>
      rootLogColumn p.1 p.2.1 p.2.2.1.length p.2.2.2.length) := by
  let P := Int × List DyadicBracket × List Bool × List Bool
  have tick := PolyT.id' (α := P × DyadicBracket)
  have context := PolyT.fst tick
  have observe : PolyT (fun q : P × DyadicBracket => rootLogObservation q.1.1 q.2
      q.1.2.2.1.length q.1.2.2.2.length) :=
    (PolyT.comp rootLogObservation_polyT (PolyT.prodMk (PolyT.fst context) (PolyT.prodMk (PolyT.snd tick)
      (PolyT.snd (PolyT.snd context))))).congr (fun _ => rfl)
  exact optionMapM_polyT (f := fun (p : P) q => rootLogObservation p.1 q p.2.2.1.length p.2.2.2.length)
    observe (PolyT.fst (PolyT.snd (PolyT.id' (α := P))))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
