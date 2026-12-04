import ArtinPrimitiveRoots.A2.CoherenceMellin
import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.PuncturedHalfPlane
import ArtinPrimitiveRoots.A2.ZeroFree.Missing
import ArtinPrimitiveRoots.A2.Proofs.A2_PRINCIPAL_INPUTS.LSeries
import ArtinPrimitiveRoots.Hecke.Defs

set_option autoImplicit false
set_option maxHeartbeats 800000
 open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
 open scoped Classical Topology
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section EulerProductDictionary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
  (η : HeckeChar F) (U : FrequencyData S D η) (HA : HeckeAnalysis F)
  (HC : EulerCorrection R η U)

/-- `prop:euler-product` with the canonical complete/incomplete continuation dictionary supplied
explicitly; its analytic proof remains an obligation (05:407–433; 06:165–185). -/
def eulerProductWithDictionaryStatement
    (K : IncompleteDictionary η U HA) : Prop :=
  (∀ u h s, 997 / 1000 < s.re →
    (K.incomplete u h).value s = HA.LS S (η * (U.kummer u)⁻¹) s) ∧
  EulerHypotheses R η → HasPoHProduct R η U HC ∧
    (∀ u ξ w z, initialRegion ξ w z →
      calF R η U u ξ w z = HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w *
        HC.H u ![ξ, w, z] / HA.LS S (η * (U.kummer u)⁻¹) ξ) ∧
    ((∀ v hv p, eulerNeighborhood p →
      ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) →
        ∀ p, eulerNeighborhood p → HC.H U.one p ≠ 0)

/-- Explicit dictionary-consuming producer for the §5 Euler product; this is the coherence edge
from `HeckeAnalysis` to the stored incomplete continuation values. -/
theorem prop_euler_product_with_dictionary (K : IncompleteDictionary η U HA) :
    eulerProductWithDictionaryStatement R η U HA HC K := by
  unfold eulerProductWithDictionaryStatement
  intro hInputs
  exact prop_euler_product R η U HC HA hInputs.2

end EulerProductDictionary

/-! ## §5–6 endpoint inputs and the frozen boundary adapter -/

/-- Signal endpoint contract with the split Gauss input required by the corrected
`prop:probe-low` consumer (`sol-gate-a2b`, 06:682–707). -/
def signalBoundsStatement
    {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
    {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
    {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
    {v0 : InfinitePlace F} (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (sd : S.SelfDualMeasure A) (W : PoissonWeights (S := S)) (η : HeckeChar F)
    (U : FrequencyData S D η) (HA : HeckeAnalysis F) (HC : EulerCorrection R η U) : Prop :=
  GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η →
    EulerHypotheses R η →
    (∀ v hv p, eulerNeighborhood p →
      ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) →
    WeightSpec R sd W →
      ContinuousOn (principalSignal R η U HA HC) (Set.Ioi 0) ∧
      (∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z, Z0 ≤ Z →
        ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ ((7 / 15 - 1 / 20000 : ℝ))) ∧
      ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∀ Z, 0 < Z → Z ≤ 1 →
        ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ A0

/-- Producer obligation for the actual §5 `Hη` and §6 signal endpoints to supply MellinInputs.
The premises are the outputs of `po:H-eta` and `zf:f-bounds` (06:682–752). -/
def principalMellinInputsStatement
    {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
    {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
    {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
    {v0 : InfinitePlace F} (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (sd : S.SelfDualMeasure A) (W : PoissonWeights (S := S)) (η : HeckeChar F)
    (U : FrequencyData S D η) (HA : HeckeAnalysis F) (HC : EulerCorrection R η U) : Prop :=
  GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η →
    EulerHypotheses R η →
    (∀ v hv p, eulerNeighborhood p →
      ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) →
    WeightSpec R sd W → MellinInputs (Heta R η U HC) (HA.LS S η)

/-- The §5–6 result shapes assemble into the endpoint package by narrowing the holomorphic strip
and transferring the bound; this adapter is proved. -/
theorem mellinInputs_of_nodes
    {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
    {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
    {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
    {v0 : InfinitePlace F} (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (sd : S.SelfDualMeasure A) (W : PoissonWeights (S := S)) (η : HeckeChar F)
    (U : FrequencyData S D η) (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)
    (hH : DifferentiableOn ℂ (Heta R η U HC)
        {s | 998 / 1000 - 1 / 100000 < s.re} ∧
      (∀ s, 998 / 1000 - 1 / 100000 < s.re → Heta R η U HC s ≠ 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s, 998 / 1000 - 1 / 100000 < s.re →
        ‖Heta R η U HC s‖ ≤ C)
    (hL : DifferentiableOn ℂ (HA.LS S η) {s : ℂ | 1 < s.re})
    (hL0 : ∀ s : ℂ, 1 < s.re → HA.LS S η s ≠ 0)
    (hLb : ∃ B : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖(HA.LS S η s)⁻¹‖ ≤ B)
    (hends : ContinuousOn (principalSignal R η U HA HC) (Set.Ioi 0) ∧
      (∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z, Z0 ≤ Z →
        ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ ((7 / 15 - 1 / 20000 : ℝ))) ∧
      ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∀ Z, 0 < Z → Z ≤ 1 →
        ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ A0) :
    MellinInputs (Heta R η U HC) (HA.LS S η) := by
  refine ⟨hH.1.mono (by intro s hs; dsimp at hs ⊢; linarith), ?_, ?_, hL, hL0, hLb,
    hends.2.2, hends.2.1⟩
  · intro s hs
    exact hH.2.1 s (by linarith)
  · obtain ⟨C, hC, hb⟩ := hH.2.2
    exact ⟨C, fun s hs => hb s (by linarith)⟩

/-- Producer obligation for the actual principal signal to satisfy the endpoint package; it
keeps the corrected split input visible across `zf:f-bounds` (06:682–752). -/
theorem principal_mellin_inputs
    {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
    {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
    {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
    {v0 : InfinitePlace F} (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (sd : S.SelfDualMeasure A) (W : PoissonWeights (S := S)) (η : HeckeChar F)
    (U : FrequencyData S D η) (HA : HeckeAnalysis F) (HC : EulerCorrection R η U) :
    principalMellinInputsStatement R sd W η U HA HC := by
  intro hSplit hEuler hloc hWeight
  have hH := po_H_eta_properties R η U HC hEuler hloc
  have hEnds := zf_f_bounds R sd W η U HA HC hSplit hEuler hloc hWeight
  have hL := principalLS_right_half_plane_inputs (S := S) η HA hEuler.1
  obtain ⟨B, hB, hLrecip⟩ := hL.2.2
  exact mellinInputs_of_nodes R sd W η U HA HC
    hH hL.1 hL.2.1 ⟨B, hLrecip⟩ hEnds


end ArtinPrimitiveRoots.A2
