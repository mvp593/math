/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInversePreScaleMachine
import AdaptiveWalshFinalDynamic

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

def walshInversePreScaleExec (p : Tally × HermiteFraction) : HermiteFraction :=
  (p.2.1, walshPreScaleDen p.1 p.2.2)

theorem walshInversePreScaleExec_easy : Easy walshInversePreScaleExec := by
  unfold walshInversePreScaleExec walshPreScaleDen
  have h : Easy (fun p : Tally × HermiteFraction => fill false p.1) := easy_fill false Easy.fst
  have d : Easy (fun p : Tally × HermiteFraction => p.2.2) := by fun_prop
  exact (by fun_prop : Easy (fun p : Tally × HermiteFraction => p.2.1)).pair
    ((h.pair d).compose Easy.append)

/-- The live unary prescale feeds the actual quotient encoder. -/
def walshInverseEncodeExec (p : Tally × (Tally × (Tally × HermiteFraction))) : Grid.S :=
  walshRecordEncode (p.1,p.2.1,walshInversePreScaleExec p.2.2)

theorem walshInverseEncodeExec_poly : Poly walshInverseEncodeExec := by
  have a : Poly (fun p : Tally × (Tally × (Tally × HermiteFraction)) => (p.1,p.2.1)) := by fun_prop
  have b : Easy (fun p : Tally × (Tally × (Tally × HermiteFraction)) => p.2.2) := by fun_prop
  have c : Easy (fun p : (Tally × Tally) × HermiteFraction => (p.1.1,p.1.2,p.2)) := by fun_prop
  exact ((a.pair (b.compose walshInversePreScaleExec_easy).poly).compose c.poly).compose walshRecordEncode_poly

theorem walshInverseEncodeExec_bounded :
    ∃ C e : ℕ, let b (p : Tally × (Tally × (Tally × HermiteFraction))) := C*(size p+1)^e
    BoundedTask b (fun p => size p+b p) send (fun p => send (walshInverseEncodeExec p)) := by
  obtain ⟨_,⟨e,C,h⟩,run⟩ := walshInverseEncodeExec_poly
  exact ⟨C,e,BoundedTask.of_time (run.mono h)⟩

open OAI.Computability.NearSquareRoot.FixedPoint in
theorem walshInverseEncodeExec_at (k : ℕ) (q : HermiteFraction) :
    walshInverseEncodeExec (tally (componentBits k),tally (fractionBits k),tally (9*k),q) =
    walshRecordEncode (tally (componentBits k),tally (fractionBits k),walshInverseScaledFraction k q) := rfl

#print axioms walshInverseEncodeExec_bounded
#print axioms walshInverseEncodeExec_at
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
