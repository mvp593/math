/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRepairTail

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
open private Holds combine leaf tailPx tailP3x tailPl tailL2 fracNegOne fracOne fracNegHalf
  fracNegOne_width fracOne_width fracNegHalf_width enc_neg_half from AdaptiveWalshVisitRepairTail
noncomputable section
set_option maxHeartbeats 360000

/-- The grid primitive takes the scaled source *before* the accumulator. -/
def correctedCell {k : ℕ} (px cube pl fz : Record k) :=
  let d := walshGrainMulAdd (encFraction (-1)) px cube
  let c := walshGrainMulAdd (encFraction (-1)) pl fz
  let r := walshGrainMulAdd (encFraction (-(2:ℚ)⁻¹)) d c
  walshGrainMulAdd (encFraction 1) r px

def correctedTail (i : TailInput) : i.1.Bank := fun j =>
  correctedCell (tailPx i j) (tailP3x i j) (tailPl i j) (tailL2 i j)

theorem corrected_bounded :
    BoundedTask (fun i : TailInput => i.1.volume) (fun i : TailInput => i.1.volume)
      (fun i : TailInput => send ((i.1.words i.2.1, i.1.words i.2.2.1),
        (i.1.words i.2.2.2.1, i.1.words i.2.2.2.2)))
      (fun i : TailInput => send (i.1.words (correctedTail i))) := by
  have a := leaf (fun z => z.1.1) (by fun_prop) tailP3x (fun _ => rfl)
  have b := leaf (fun z => z.1.2) (by fun_prop) tailPx (fun _ => rfl)
  have c := leaf (fun z => z.2.1) (by fun_prop) tailL2 (fun _ => rfl)
  have d := leaf (fun z => z.2.2) (by fun_prop) tailPl (fun _ => rfl)
  have h : coeffWidth fracNegOne ≤ 6 := by rw [fracNegOne_width]; omega
  unfold correctedTail correctedCell
  rw [enc_neg_half]
  exact combine fracOne (by rw [fracOne_width]; omega)
    (combine fracNegHalf fracNegHalf_width.le (combine fracNegOne h b a) (combine fracNegOne h d c)) b

#print axioms corrected_bounded
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
