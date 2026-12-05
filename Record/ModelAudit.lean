import FrozenModel
import Record.Target

namespace OAI.QuantitativeVanDerWaerden

-- The independent frozen model is generated mechanically from the pinned
-- challenge source, without its `sorry` theorem. These are definitional
-- equality checks, not implications involving a change in model.
universe u
example {α : Type u} : @MonoAP α = @Frozen.QuantitativeVanDerWaerden.MonoAP α := rfl
example {α : Type u} : @HasMonoAP α = @Frozen.QuantitativeVanDerWaerden.HasMonoAP α := rfl
example {α : Type u} : IsRamsey α = Frozen.QuantitativeVanDerWaerden.IsRamsey α := rfl
example : W = Frozen.QuantitativeVanDerWaerden.W := rfl
example (c : ℝ) : UniformTarget c = Frozen.QuantitativeVanDerWaerden.uniformTarget c := rfl
example : UniformTarget (1 / 9) = Frozen.QuantitativeVanDerWaerden.uniformTarget (1 / 9) := rfl

end OAI.QuantitativeVanDerWaerden
