import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.ChartMap

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec


open scoped RellichChart

variable {F : Type} [Field F] [NumberField F]

-- Neither generated lemma family is used by the downstream localization proof.
set_option genSizeOf false
set_option genInjectivity false

/-- A supported real/imaginary test localization, including its actual gradient representatives.
The gradient fields rule out arbitrary uncalibrated H¹ maps with the same mass component. -/
structure RellichTestChart (Γ : Subgroup SL(2,𝓞 F)) (ψ : X F → ℝ) where
  support : Set (RellichCoord F)
  compact : IsCompact support
  re : RellichChartMap Γ support compact
  im : RellichChartMap Γ support compact
  re_rep : rellichChartMassRep (hK := compact) ψ Complex.re re
  im_rep : rellichChartMassRep (hK := compact) ψ Complex.im im
  re_grad_rep : rellichChartGradRep (hK := compact) ψ Complex.re re
  im_grad_rep : rellichChartGradRep (hK := compact) ψ Complex.im im
  re_I : rellichChartReI (hK := compact) re im
  im_I : rellichChartImI (hK := compact) re im

end ArtinPrimitiveRoots.A1.Spec
