/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrderDrive
import AdaptiveNativeStrokeBankPass

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication.Code
open StrokeMinor.Control ReadyMint StrokeMinor.FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 570000
variable {A D : BankJob → Type} [∀ u, Fintype (A u)]

theorem orderPass (xs : ∀ u, List (A u)) (hx : ∀ u, (xs u).Perm Finset.univ.toList)
    (width : Dom R (fun u => (xs u).length))
    (ys : ∀ u, List (D u)) (len : Dom R (fun u => (ys u).length))
    (s : ∀ u, D u → A u) (f : ∀ u, D u → u.op)
    {g : Tally × Tally × Core → List (Tally × List (List (Tally × Tally) × List StrokeMinor.Shape.Header))}
    (hg : Poly g) (eq : ∀ u : BankJob, g (planHeader (fullJob u.H u.i)) =
      (ys u).map fun d => (tally ((posEquiv (hx u)).symm (s u d)).val,(u.script (f u d)).map u.controlOf)) :
    canOrder ys (fun u d => tally ((posEquiv (hx u)).symm (s u d)).val) f := by
  unfold canOrder
  refine bankPass ys (fun u d => tally ((posEquiv (hx u)).symm (s u d)).val) f len ?_ hg eq
  have sz := width.map (Sigma.fst : Sigma D → BankJob)
  exact (Cost.small _ (sz.mono (b := fun z => ((posEquiv (hx z.1)).symm (s z.1 z.2)).val)
    (fun z => ((posEquiv (hx z.1)).symm (s z.1 z.2)).isLt.le))).unary

#print axioms orderPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
