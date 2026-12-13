/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePickChannel
import AdaptiveNativeStrokeFunctionOrder

namespace AdaptiveTape.StrokeMinor.LinearRows
open OAI.Computability.IntegerMultiplication Code
open NativeLiveFrame.Radices NativeLabelWire FunctionOrder NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 540000
variable {A : Type} [Fintype A] {xs : List A} (h : xs.Perm Finset.univ.toList)

theorem pickBank (f : A → Buffer) (a : A) :
    Iter.pick [] (xs.map f,tally ((posEquiv h).symm a).val) = f a := by
  let j := (posEquiv h).symm a
  rw [Iter.search _ _ _ (by rw [List.length_map]; exact j.isLt),List.getElem_map]
  exact congrArg f ((posEquiv h).apply_symm_apply a)

include h in
theorem zeroBank [Nonempty A] {p len : ℕ} [NeZero p] (f : A → Fin len → ZMod p) :
    zeroSeed (xs.map (fun a => residueBuffer (f a))) = residueBuffer (0 : Fin len → ZMod p) := by
  have pos : 0 < xs.length := by
    rw [h.length_eq,Finset.length_toList,Finset.card_univ]
    exact Fintype.card_pos
  have tab : xs.map (fun a => residueBuffer (f a)) =
      List.ofFn (fun j => residueBuffer (f (posEquiv h j))) := by
    change _ = List.ofFn ((fun a => residueBuffer (f a)) ∘ xs.get)
    rw [← List.map_ofFn,List.ofFn_get]
  rw [tab]
  exact zeroSeed_eq (fun j => f (posEquiv h j)) pos

#print axioms pickBank
#print axioms zeroBank
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
