import ArtinPrimitiveRoots.A2.Reflection.NodesPart012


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
lemma reflectionNodeAux_rf_qs_support_injective {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I J : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)
    (h : reflectionNodeAux_rf_qs_support I = reflectionNodeAux_rf_qs_support J) : I = J := by
  apply Subtype.ext
  calc
    I.1 = ∏ v ∈ reflectionNodeAux_rf_qs_support I, v.asIdeal := (reflectionNodeAux_rf_qs_support_factorization I).symm
    _ = ∏ v ∈ reflectionNodeAux_rf_qs_support J, v.asIdeal := by rw [h]
    _ = J.1 := reflectionNodeAux_rf_qs_support_factorization J

def reflectionNodeAux_rf_qs_rows_support {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (rows : Finset (ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)) :
    Finset (ArtinPrimitiveRoots.A1.FinPlace F) :=
  rows.biUnion reflectionNodeAux_rf_qs_support

lemma reflectionNodeAux_rf_qs_rows_support_disjoint {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (rows : Finset (ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)) :
    Disjoint (reflectionNodeAux_rf_qs_rows_support rows) S.Sf := by
  apply Finset.disjoint_left.mpr
  intro v hvrow hvS
  rcases Finset.mem_biUnion.mp hvrow with ⟨I, hI, hv⟩
  exact (Finset.disjoint_left.mp (reflectionNodeAux_rf_qs_support_disjoint I)) hv hvS

lemma reflectionNodeAux_rf_qs_chiIdealPow_quadSymbol (D : ArtinPrimitiveRoots.A1.FieldData F)
    {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (c : F) (a : 𝓞 F)
    (hres : ∀ v ∈ reflectionNodeAux_rf_qs_support I,
      ArtinPrimitiveRoots.A1.residue v c = ArtinPrimitiveRoots.A1.residue v (a : F)) :
    ArtinPrimitiveRoots.A1.chiIdealPow D I.1 c 3 =
      (quadSymbol (reflectionNodeAux_rf_qs_support I) a : ℂ) := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hlocal (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∈ reflectionNodeAux_rf_qs_support I) :
      ArtinPrimitiveRoots.A1.chiPow D v c 3 = (quadSymbolAt v a : ℂ) := by
    have hresA := hres v hv
    have h6 : (6 : 𝓞 F) ∉ v.asIdeal := by
      intro hv6
      have hvS : v ∈ S.Sf := S.over6 v hv6
      exact (Finset.disjoint_left.mp (reflectionNodeAux_rf_qs_support_disjoint I)) hv hvS
    by_cases hc0 : ArtinPrimitiveRoots.A1.residue v c = 0
    · rw [SB.chiPow_zero v c 3 hc0]
      have ha0 : ArtinPrimitiveRoots.A1.residue v (a : F) = 0 := by
        rw [← hresA]
        exact hc0
      have hmk : Ideal.Quotient.mk v.asIdeal a = 0 := by
        rw [← SB.residue_algebraMap v a]
        exact ha0
      have hquadZero : quadSymbolAt v a = 0 := by
        letI : v.asIdeal.IsMaximal := v.isMaximal
        letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
        letI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
        letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
        change quadraticChar (𝓞 F ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal a) = 0
        exact quadraticChar_eq_zero_iff.mpr hmk
      rw [hquadZero]
      simp
    · have hcne : ArtinPrimitiveRoots.A1.residue v c ≠ 0 := hc0
      have hane : ArtinPrimitiveRoots.A1.residue v (a : F) ≠ 0 := by
        rw [← hresA]
        exact hcne
      rw [SB.chiPow_nonzero v c 3 hcne]
      calc
        ArtinPrimitiveRoots.A1.chi D v c ^ 3 =
            ArtinPrimitiveRoots.A1.chi D v (a : F) ^ 3 :=
          congrArg (fun x : ℂ => x ^ 3) (SB.chi_congr v c (a : F) hresA)
        _ = (quadSymbolAt v a : ℂ) := by
          change ArtinPrimitiveRoots.A1.chi D v (algebraMap (𝓞 F) F a) ^ 3 = _
          exact chi_cube_eq_quadSymbolAt D v h6 a (by simpa using hane)
  calc
    ArtinPrimitiveRoots.A1.chiIdealPow D I.1 c 3 =
        ∏ v ∈ reflectionNodeAux_rf_qs_support I, ArtinPrimitiveRoots.A1.chiPow D v c 3 :=
      reflectionNodeAux_rf_chiIdealPow_support D I c 3
    _ = ∏ v ∈ reflectionNodeAux_rf_qs_support I, (quadSymbolAt v a : ℂ) := by
      apply Finset.prod_congr rfl
      intro v hv
      exact hlocal v hv
    _ = (quadSymbol (reflectionNodeAux_rf_qs_support I) a : ℂ) := by
      simp [quadSymbol, map_prod]



end ArtinPrimitiveRoots.A2
