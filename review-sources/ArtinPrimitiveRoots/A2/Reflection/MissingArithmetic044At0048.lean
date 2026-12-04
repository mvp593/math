import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0074
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0092
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0146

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
theorem reflectionAux_rf_gamma_prime_product
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (s : Finset (FinPlace F))
    (hgood : ∀ v ∈ s, v ∉ S.Sf)
    (hsquarefree : ∀ t ⊆ s, Squarefree (∏ v ∈ t, v.asIdeal)) :
    gamma D S A 2 (∏ v ∈ s, v.asIdeal) ((∏ v ∈ s, primeGen R v : Fˣ) : F) =
      (∏ v ∈ s, gamma D S A 2 v.asIdeal (primeGen R v : F)) *
        (∏ v ∈ s, chi D v
          (((∏ w ∈ s.erase v, primeGen R w : Fˣ) : F)) ^ (2 : ℤ)) := by
  classical
  let pI : Finset (FinPlace F) → Ideal (𝓞 F) := fun t => ∏ v ∈ t, v.asIdeal
  let pG : Finset (FinPlace F) → Fˣ := fun t => ∏ v ∈ t, primeGen R v
  let cross : Finset (FinPlace F) → ℂ := fun t =>
    ∏ v ∈ t, chi D v (((∏ w ∈ t.erase v, primeGen R w : Fˣ) : F)) ^ (2 : ℤ)
  have hAll : ∀ t ⊆ s,
      gamma D S A 2 (pI t) ((pG t : Fˣ) : F) =
        (∏ v ∈ t, gamma D S A 2 v.asIdeal (primeGen R v : F)) * cross t := by
    intro t hts
    induction t using Finset.induction_on with
    | empty =>
        have htop : gamma D S A 2 (⊤ : Ideal (𝓞 F)) (1 : F) = 1 := by
          simpa using reflectionAux_rf_gamma_top_US (D := D) (S := S) (A := A) (1 : S.US)
        simpa [pI, pG, cross, htop]
    | @insert v t hvt ih =>
        have htTail : t ⊆ s := Finset.Subset.trans (Finset.subset_insert v t) hts
        have hgoodV : v ∉ S.Sf := hgood v (hts (Finset.mem_insert_self v t))
        have hgoodTail : ∀ w ∈ t, w ∉ S.Sf := fun w hw => hgood w (hts (Finset.mem_insert_of_mem hw))
        have hne : ∀ w ∈ t, w ≠ v := by
          intro w hw heq
          exact hvt (heq ▸ hw)
        obtain ⟨I, hIval, hIgen, hIallow⟩ := reflectionAux_rf_prime_product_ext R t hgoodTail
        have hIext : S.IsExterior (pI t) := by simpa [pI, hIval] using I.property
        have hIgen' : S.IsGen ((pG t : Fˣ) : F) (pI t) := by
          simpa [pG, hIval] using hIgen
        have hIsq : Squarefree (pI t) := by simpa [pI] using
          (hsquarefree t htTail)
        have hIcop : IsCoprime (pI t) v.asIdeal := by
          simpa [pI] using reflectionAux_rf_prime_product_coprime v t hne
        let J := R.exterior.prime v hgoodV
        have hπ : primeGen R v = bc.gen J := by simp [primeGen, J, hgoodV]
        have hJval : J.1 = v.asIdeal := by simp [J, R.exterior.prime_val]
        have hJext : S.IsExterior v.asIdeal := by simpa [hJval] using J.property
        have hJprime : Prime v.asIdeal := (Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime
        have hJsq : Squarefree v.asIdeal := hJprime.squarefree
        have hJgen : S.IsGen (primeGen R v : F) v.asIdeal := by
          simpa [hπ, hJval] using (bc.gen_spec J).1
        have hJallow : Bd.Allowed (primeGen R v) := by
          simpa [hπ] using (bc.gen_spec J).2
        have hcrt := gamma_crt D S A H Bd 2 (pI t) v.asIdeal
          hIext hJext hIsq hJsq hIcop (pG t) (primeGen R v)
          ⟨hIgen', hIallow⟩ ⟨hJgen, hJallow⟩
        have hIprod : pI (insert v t) = pI t * v.asIdeal := by
          simp [pI, Finset.prod_insert hvt, mul_comm]
        have hGprod : pG (insert v t) = pG t * primeGen R v := by
          simp [pG, Finset.prod_insert hvt, mul_comm]
        have hvalV : HeightOneSpectrum.valuation F v ((pG t : Fˣ) : F) = 1 :=
          reflectionAux_rf_prime_product_gen_unit_at R t hgoodTail v hgoodV hvt
        have hresV : residue v ((pG t : Fˣ) : F) ≠ 0 := by
          exact ((a2_bridge_SYMBOL D S).residue_ne_zero v ((pG t : Fˣ) : F)
            (by rw [hvalV])).mpr hvalV
        have hunitJ : ∀ w ∈ ({v} : Finset (FinPlace F)), residue w ((pG t : Fˣ) : F) ≠ 0 := by
          intro w hw
          have : w = v := Finset.mem_singleton.mp hw
          subst w
          exact hresV
        have hchiJ' := reflectionAux_rf_chiIdealPow_primeProduct (D := D) ({v} : Finset (FinPlace F))
          ((pG t : Fˣ) : F) (2 : ℤ) hunitJ
        have hchiJ : chiIdealPow D v.asIdeal ((pG t : Fˣ) : F) 2 =
            chi D v ((pG t : Fˣ) : F) ^ (2 : ℤ) := by
          simpa using hchiJ'
        have hunitI : ∀ w ∈ t, residue w (primeGen R v : F) ≠ 0 := by
          intro w hw
          have hval := reflectionAux_rf_primeGen_globalVal_one_of_ne R v w hgoodV
            (hgoodTail w hw) (Ne.symm (hne w hw))
          exact ((a2_bridge_SYMBOL D S).residue_ne_zero w (primeGen R v : F)
            (by rw [hval])).mpr hval
        have hchiI' := reflectionAux_rf_chiIdealPow_primeProduct (D := D) t (primeGen R v : F) (2 : ℤ) hunitI
        have hchiI : chiIdealPow D (pI t) (primeGen R v : F) 2 =
            ∏ w ∈ t, chi D w (primeGen R v : F) ^ (2 : ℤ) := by
          simpa [pI] using hchiI'
        have hErase (w : FinPlace F) (hw : w ∈ t) :
            (insert v t).erase w = insert v (t.erase w) := by
          have hvw : v ≠ w := (hne w hw).symm
          ext z
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hzw, rfl | hz⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzw, hz⟩
          · intro hz
            rcases hz with rfl | ⟨hzw, hz⟩
            · exact ⟨hvw, Or.inl rfl⟩
            · exact ⟨hzw, Or.inr hz⟩
        have hcrossTail :
            (∏ w ∈ t, chi D w
              (((∏ z ∈ (insert v t).erase w, primeGen R z : Fˣ) : F)) ^ (2 : ℤ)) =
              (∏ w ∈ t, chi D w (primeGen R v : F) ^ (2 : ℤ)) * cross t := by
          calc
            _ = ∏ w ∈ t,
                (chi D w (primeGen R v : F) ^ (2 : ℤ) *
                  chi D w (((∏ z ∈ t.erase w, primeGen R z : Fˣ) : F)) ^ (2 : ℤ)) := by
                    apply Finset.prod_congr rfl
                    intro w hw
                    have hvw : v ∉ t.erase w := by
                      intro hmem
                      exact hvt (Finset.mem_of_mem_erase hmem)
                    have hargs : (∏ z ∈ (insert v t).erase w, primeGen R z) =
                        primeGen R v * (∏ z ∈ t.erase w, primeGen R z) := by
                      rw [hErase w hw, Finset.prod_insert hvw]
                    rw [hargs]
                    have hvalπ := reflectionAux_rf_primeGen_globalVal_one_of_ne R v w hgoodV
                      (hgoodTail w hw) (Ne.symm (hne w hw))
                    have hvalOther := reflectionAux_rf_prime_product_gen_unit_at R (t.erase w)
                      (fun z hz => hgoodTail z (Finset.mem_of_mem_erase hz))
                      w (hgoodTail w hw) (by simp)
                    have hresπ : residue w (primeGen R v : F) ≠ 0 := by
                      exact ((a2_bridge_SYMBOL D S).residue_ne_zero w
                        (primeGen R v : F) (by rw [hvalπ])).mpr hvalπ
                    have hresOther : residue w
                        ((∏ z ∈ t.erase w, primeGen R z : Fˣ) : F) ≠ 0 := by
                      exact ((a2_bridge_SYMBOL D S).residue_ne_zero w
                        ((∏ z ∈ t.erase w, primeGen R z : Fˣ) : F)
                        (by rw [hvalOther])).mpr hvalOther
                    have hmul := reflectionAux_rf_chi_zpow_mul (D := D) (S := S) w (hgoodTail w hw)
                      (primeGen R v : F) ((∏ z ∈ t.erase w, primeGen R z : Fˣ) : F)
                      hresπ hresOther (by rw [hvalπ]) (by rw [hvalOther]) 2
                    simpa only [Units.val_mul] using hmul
            _ = (∏ w ∈ t, chi D w (primeGen R v : F) ^ (2 : ℤ)) * cross t := by
                  rw [Finset.prod_mul_distrib]
        have hcrossRec : cross (insert v t) =
            (∏ w ∈ t, chi D w (primeGen R v : F) ^ (2 : ℤ)) *
              chi D v ((pG t : Fˣ) : F) ^ (2 : ℤ) * cross t := by
          change (∏ w ∈ insert v t, chi D w
            ((∏ z ∈ (insert v t).erase w, primeGen R z : Fˣ) : F) ^ (2 : ℤ)) = _
          rw [Finset.prod_insert hvt,
            show (insert v t).erase v = t by simp [hvt], hcrossTail]
          simp only [pG]
          ac_rfl
        have hGammaInsert :
            gamma D S A 2 (pI (insert v t)) ((pG (insert v t) : Fˣ) : F) =
              (∏ w ∈ insert v t, gamma D S A 2 w.asIdeal (primeGen R w : F)) *
                cross (insert v t) := by
          calc
            _ = chiIdealPow D (pI t) (primeGen R v : F) 2 *
                  chiIdealPow D v.asIdeal ((pG t : Fˣ) : F) 2 *
                    gamma D S A 2 (pI t) ((pG t : Fˣ) : F) *
                    gamma D S A 2 v.asIdeal (primeGen R v : F) := by
                    simpa [hIprod, hGprod, mul_comm, mul_left_comm, mul_assoc] using hcrt
            _ = _ := by
              rw [hchiI, hchiJ, ih htTail, hcrossRec, Finset.prod_insert hvt]
              ring
        exact hGammaInsert
  exact hAll s (Finset.Subset.refl s)


end Reflection

end ArtinPrimitiveRoots.A2
