import ArtinPrimitiveRoots.A2.Reflection.NodesPart013
import ArtinPrimitiveRoots.A2.QuadraticSieveNarrow


/-!
# Section 4: row replacement, moving twists, S-characters, and the finite mask
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
/-- **lem:reflection-quadratic-sieve** (04-reflection.tex:941-1025): the narrow quadratic sieve
in the consumer form.  Rows and columns are squarefree exterior ideals, columns carry allowed
generators, and the symbol is A1's sextic symbol cubed. -/
theorem lem_reflection_quadratic_sieve
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ Cmax Dmax : ℝ, 1 ≤ Cmax → 1 ≤ Dmax →
        ∀ (rows cols : Finset (ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S))
          (cgen : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S → F),
          (∀ I ∈ rows, idealNorm I.1 ≤ Dmax) →
          (∀ I ∈ cols, idealNorm I.1 ≤ Cmax ∧
            ∃ c : Fˣ, (c : F) = cgen I ∧ S.IsGen (c : F) I.1 ∧ Bd.Allowed c) →
          ∀ z : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S → ℂ,
            ∑ I ∈ rows,
              ‖∑ J ∈ cols, z J *
                ArtinPrimitiveRoots.A1.chiIdealPow D (I.1) (cgen J) 3‖ ^ 2 ≤
              C * (Cmax + Dmax) * Real.rpow (Cmax * Dmax) ε *
                ∑ J ∈ cols, ‖z J‖ ^ 2 := by
  classical
  intro ε hε
  have hS : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F,
      (2 : 𝓞 F) ∈ v.asIdeal → v ∈ S.Sf := by
    intro v hv2
    apply S.over6 v
    rw [show (6 : 𝓞 F) = (3 : 𝓞 F) * 2 by norm_num]
    exact Ideal.mul_mem_left _ _ hv2
  obtain ⟨C, hC, hNarrow⟩ :=
    narrow_quadratic_large_sieve (K := F) ⟨D.ζ12, D.hζ12⟩ S.Sf hS ε hε
  refine ⟨C, hC, ?_⟩
  intro Cmax Dmax hCmax hDmax rows cols cgen hrows hcols z
  let rowSupports := rows.image reflectionNodeAux_rf_qs_support
  let colSupports := cols.image reflectionNodeAux_rf_qs_support
  have hrowinj : Set.InjOn reflectionNodeAux_rf_qs_support
      (rows : Set (ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)) := by
    intro I hI J hJ hIJ
    exact reflectionNodeAux_rf_qs_support_injective I J hIJ
  have hcolinj : Set.InjOn reflectionNodeAux_rf_qs_support
      (cols : Set (ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)) := by
    intro I hI J hJ hIJ
    exact reflectionNodeAux_rf_qs_support_injective I J hIJ
  have hrowSupportDisjoint : Disjoint (reflectionNodeAux_rf_qs_rows_support rows) S.Sf :=
    reflectionNodeAux_rf_qs_rows_support_disjoint rows
  have hrowsNarrow : ∀ T ∈ rowSupports,
      Disjoint T S.Sf ∧ (normT T : ℝ) ≤ Dmax := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨I, hI, rfl⟩
    refine ⟨reflectionNodeAux_rf_qs_support_disjoint I, ?_⟩
    rw [reflectionNodeAux_rf_qs_support_norm I]
    exact hrows I hI
  let colRep : ∀ T, T ∈ colSupports → ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S :=
    fun T hT => Classical.choose (Finset.mem_image.mp hT)
  have hcolRepSpec (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F)) (hT : T ∈ colSupports) :
      colRep T hT ∈ cols ∧ reflectionNodeAux_rf_qs_support (colRep T hT) = T := by
    exact Classical.choose_spec (Finset.mem_image.mp hT)
  let colUnit : ∀ T, (hT : T ∈ colSupports) → Fˣ := fun T hT =>
    Classical.choose (hcols (colRep T hT) (hcolRepSpec T hT).1).2
  have hcolUnitSpec (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F))
      (hT : T ∈ colSupports) :
      ((colUnit T hT : Fˣ) : F) = cgen (colRep T hT) ∧
        S.IsGen (colUnit T hT : F) (colRep T hT).1 ∧ Bd.Allowed (colUnit T hT) := by
    exact Classical.choose_spec (hcols (colRep T hT) (hcolRepSpec T hT).1).2
  have hIntegralExists (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F))
      (hT : T ∈ colSupports) :
      ∃ a : 𝓞 F, IsExteriorGenerator S.Sf T a ∧
        ∀ v ∈ reflectionNodeAux_rf_qs_rows_support rows,
          ArtinPrimitiveRoots.A1.residue v (cgen (colRep T hT)) =
            ArtinPrimitiveRoots.A1.residue v (a : F) := by
    let I := colRep T hT
    let c := colUnit T hT
    obtain ⟨a, ha, hres⟩ :=
      reflectionNodeAux_rf_qs_integral_rep D I c (hcolUnitSpec T hT).2.1
        (reflectionNodeAux_rf_qs_rows_support rows) hrowSupportDisjoint
    refine ⟨a, ?_, ?_⟩
    · rw [← (hcolRepSpec T hT).2]
      exact ha
    · intro v hv
      rw [← (hcolUnitSpec T hT).1]
      exact hres v hv
  let integralData : ∀ T, (hT : T ∈ colSupports) → 𝓞 F := fun T hT =>
    Classical.choose (hIntegralExists T hT)
  have hIntegralDataSpec (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F))
      (hT : T ∈ colSupports) :
      IsExteriorGenerator S.Sf T (integralData T hT) ∧
        ∀ v ∈ reflectionNodeAux_rf_qs_rows_support rows,
          ArtinPrimitiveRoots.A1.residue v (cgen (colRep T hT)) =
            ArtinPrimitiveRoots.A1.residue v (integralData T hT : F) := by
    exact Classical.choose_spec (hIntegralExists T hT)
  let gen : Finset (ArtinPrimitiveRoots.A1.FinPlace F) → 𝓞 F := fun T =>
    if hT : T ∈ colSupports then integralData T hT else 0
  let z' : Finset (ArtinPrimitiveRoots.A1.FinPlace F) → ℂ := fun T =>
    if hT : T ∈ colSupports then z (colRep T hT) else 0
  have hgenSpec (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F)) (hT : T ∈ colSupports) :
      IsExteriorGenerator S.Sf T (gen T) ∧
        ∀ v ∈ reflectionNodeAux_rf_qs_rows_support rows,
          ArtinPrimitiveRoots.A1.residue v (cgen (colRep T hT)) =
            ArtinPrimitiveRoots.A1.residue v (gen T : F) := by
    simpa [gen, hT] using hIntegralDataSpec T hT
  have hcolRepEq (J : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (hJ : J ∈ cols) :
      colRep (reflectionNodeAux_rf_qs_support J) (Finset.mem_image.mpr ⟨J, hJ, rfl⟩) = J := by
    have hT : reflectionNodeAux_rf_qs_support J ∈ colSupports :=
      Finset.mem_image.mpr ⟨J, hJ, rfl⟩
    apply reflectionNodeAux_rf_qs_support_injective
    exact (hcolRepSpec (reflectionNodeAux_rf_qs_support J) hT).2
  have hzRep (J : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (hJ : J ∈ cols) :
      z' (reflectionNodeAux_rf_qs_support J) = z J := by
    have hT : reflectionNodeAux_rf_qs_support J ∈ colSupports :=
      Finset.mem_image.mpr ⟨J, hJ, rfl⟩
    simp only [z', dif_pos hT]
    rw [hcolRepEq J hJ]
  have hcolsNarrow : ∀ T ∈ colSupports,
      Disjoint T S.Sf ∧ (normT T : ℝ) ≤ Cmax ∧ IsExteriorGenerator S.Sf T (gen T) := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨J, hJ, rfl⟩
    refine ⟨reflectionNodeAux_rf_qs_support_disjoint J, ?_, (hgenSpec _ hT).1⟩
    rw [reflectionNodeAux_rf_qs_support_norm J]
    exact (hcols J hJ).1
  have hNarrowApplied :=
    hNarrow Cmax Dmax hCmax hDmax gen colSupports rowSupports hcolsNarrow hrowsNarrow z'
  have hmatrix (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (hI : I ∈ rows)
      (J : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (hJ : J ∈ cols) :
      (quadSymbol (reflectionNodeAux_rf_qs_support I) (gen (reflectionNodeAux_rf_qs_support J)) : ℂ) =
        ArtinPrimitiveRoots.A1.chiIdealPow D I.1 (cgen J) 3 := by
    let T := reflectionNodeAux_rf_qs_support J
    have hT : T ∈ colSupports := Finset.mem_image.mpr ⟨J, hJ, rfl⟩
    have hrep : colRep T hT = J := by
      apply reflectionNodeAux_rf_qs_support_injective
      exact (hcolRepSpec T hT).2
    have hresData := (hIntegralDataSpec T hT).2
    rw [hrep] at hresData
    have hres : ∀ v ∈ reflectionNodeAux_rf_qs_support I,
        ArtinPrimitiveRoots.A1.residue v (cgen J) =
          ArtinPrimitiveRoots.A1.residue v (gen T : F) := by
      intro v hv
      have hvRows : v ∈ reflectionNodeAux_rf_qs_rows_support rows :=
        Finset.mem_biUnion.mpr ⟨I, hI, hv⟩
      simpa [T, gen, hT] using hresData v hvRows
    exact (reflectionNodeAux_rf_qs_chiIdealPow_quadSymbol D I (cgen J) (gen T) hres).symm
  have hinner (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (hI : I ∈ rows) :
      (∑ T ∈ colSupports,
        z' T * (quadSymbol (reflectionNodeAux_rf_qs_support I) (gen T) : ℂ)) =
        ∑ J ∈ cols, z J * ArtinPrimitiveRoots.A1.chiIdealPow D I.1 (cgen J) 3 := by
    rw [Finset.sum_image hcolinj]
    refine Finset.sum_congr rfl ?_
    intro J hJ
    rw [hzRep J hJ, hmatrix I hI J hJ]
  have hrowsum :
      (∑ T ∈ rowSupports,
        ‖∑ U ∈ colSupports, z' U * (quadSymbol T (gen U) : ℂ)‖ ^ 2) =
        ∑ I ∈ rows,
          ‖∑ J ∈ cols, z J * ArtinPrimitiveRoots.A1.chiIdealPow D I.1 (cgen J) 3‖ ^ 2 := by
    rw [Finset.sum_image hrowinj]
    refine Finset.sum_congr rfl ?_
    intro I hI
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) (hinner I hI)
  have hcoeff :
      (∑ T ∈ colSupports, ‖z' T‖ ^ 2) = ∑ J ∈ cols, ‖z J‖ ^ 2 := by
    rw [Finset.sum_image hcolinj]
    refine Finset.sum_congr rfl ?_
    intro J hJ
    rw [hzRep J hJ]
  rw [hrowsum, hcoeff] at hNarrowApplied
  exact hNarrowApplied


end ArtinPrimitiveRoots.A2
