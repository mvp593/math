/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreeCheckVector

/-! # Polynomial producer for paired generated repair tallies -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open TapeDeck

/-- Scale/degree tally schedule generated from a block tally and a degree tally. -/
def walshRuntimeSchedule (p : Tally × Tally) : List (Tally × Tally) :=
  (walshDegreeScales p.1 p.2).zip (Iter.lineup p.2)

theorem walshRuntimeSchedule_length (p : Tally × Tally) :
    (walshDegreeScales p.1 p.2).length = (Iter.lineup p.2).length := by
  rw [walshDegreeScales_length, Iter.sizeup]

theorem walshRuntimeSchedule_poly : Poly walshRuntimeSchedule := by
  have a : Poly (fun p : Tally × Tally => walshDegreeScales p.1 p.2) :=
    walshDegreeScales_poly
  have b : Poly (fun p : Tally × Tally => Iter.lineup p.2) := by
    have snd : Poly (fun p : Tally × Tally => p.2) := Easy.snd.poly
    exact snd.compose Iter.poly_line
  let pair (p : Tally × Tally) := (walshDegreeScales p.1 p.2, Iter.lineup p.2)
  have prep : Poly pair := a.pair b
  let z (p : Tally × Tally) : {q : List Tally × List Tally // q.1.length = q.2.length} :=
    ⟨pair p, walshRuntimeSchedule_length p⟩
  have sizeBound : Dom size (fun p => size (pair p)) := prep.length
  obtain ⟨t, hdom, hprep⟩ := prep
  refine ⟨fun p => t p + size (pair p), hdom.add sizeBound, ?_⟩
  exact hprep.compose (zip_spec.on z)

theorem walshRuntimeSchedule_task : ∃ t : (Tally × Tally) → ℕ,
    Dom size t ∧ Code.Task t (fun p => send p) (fun p => send (walshRuntimeSchedule p)) :=
  walshRuntimeSchedule_poly

#print axioms walshRuntimeSchedule
#print axioms walshRuntimeSchedule_length
#print axioms walshRuntimeSchedule_poly
#print axioms walshRuntimeSchedule_task

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
