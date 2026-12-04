import ArtinPrimitiveRoots.A2.Reflection.MissingPart007

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
def reflectionAux_rf_t5_finite_cutoff (v : FinPlace F) :
    v.adicCompletion F → ℂ := fun x => if Valued.v x = 1 then 1 else 0

theorem reflectionAux_rf_t5_finite_cutoff_sheetHyp (v : FinPlace F) :
    SheetHypFin v (1 / 3) (reflectionAux_rf_t5_finite_cutoff (F := F) v) := by
  classical
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  have hO : IsClopen (O : Set K) := Valued.isClopen_valuationSubring K
  have hball : IsClopen {x : K | Valued.v x < 1} := by
    simpa only [Valuation.restrict_lt_iff_lt_embedding, map_one] using
      (Valued.isClopen_ball K 1)
  have hOmem (x : K) : x ∈ (O : Set K) ↔ Valued.v x ≤ 1 := by
    change x ∈ (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).valuationSubring ↔ _
    rw [Valuation.mem_valuationSubring_iff]
  have hshell : {x : K | Valued.v x = 1} = (O : Set K) \ {x : K | Valued.v x < 1} := by
    ext x
    rw [Set.mem_diff, Set.mem_setOf_eq, hOmem]
    constructor
    · intro hx
      exact ⟨le_of_eq hx, by simpa [hx]⟩
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm h₁ (le_of_not_gt h₂)
  have hshellOpen : IsOpen {x : K | Valued.v x = 1} := by
    rw [hshell]
    exact hO.2.inter hball.1.isOpen_compl
  have hshellClosed : IsClosed {x : K | Valued.v x = 1} := by
    rw [hshell]
    exact hO.1.inter hball.2.isClosed_compl
  have habs (x : K) (hx : Valued.v x = 1) : absFin v x = 1 := by
    rw [ArtinPrimitiveRoots.A1.Theta.absFin_eq_norm, FinitePlace.norm_def, hx]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases h : Valued.v x = 1
    · refine ⟨{y | Valued.v y = 1}, hshellOpen, by simpa using h, ?_⟩
      intro y hy
      change Valued.v y = 1 at hy
      simp [reflectionAux_rf_t5_finite_cutoff, hy, h]
    · refine ⟨{y | Valued.v y ≠ 1}, hshellClosed.isOpen_compl, by simpa using h, ?_⟩
      intro y hy
      change Valued.v y ≠ 1 at hy
      simp [reflectionAux_rf_t5_finite_cutoff, hy, h]
  · refine ⟨1, ?_⟩
    intro x hx
    by_contra hzero
    have hval : Valued.v x = 1 := by
      by_contra hval
      exact hzero (by simp [reflectionAux_rf_t5_finite_cutoff, hval])
    rw [habs x hval] at hx
    linarith
  · refine ⟨1, ?_⟩
    intro x hx hxsmall
    by_cases h : Valued.v x = 1
    · have hnorm := habs x h
      simp [reflectionAux_rf_t5_finite_cutoff, h, hnorm]
    · simp [reflectionAux_rf_t5_finite_cutoff, h]
      have hnonneg : 0 ≤ absFin v x := by
        rw [ArtinPrimitiveRoots.A1.Theta.absFin_eq_norm]
        exact norm_nonneg _
      have hp : 0 ≤ absFin v x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hnonneg _
      simpa using hp


end Reflection

end ArtinPrimitiveRoots.A2
