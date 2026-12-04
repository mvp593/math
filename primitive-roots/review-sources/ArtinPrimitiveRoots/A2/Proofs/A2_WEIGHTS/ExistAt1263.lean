import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pMulHaarS_integral_prod
    (fFin : ∀ v : S.Sf, v.1.adicCompletion F → ℂ)
    (fArch : ∀ w : InfinitePlace F, ℂ → ℂ)
    (hFin : ∀ v : S.Sf, Integrable (fFin v) (Theta.mulHaarFin (μ v.1)))
    (hArch : ∀ w : InfinitePlace F, Integrable (fArch w) Theta.mulHaarC) :
    ∫ y : S.FS, (∏ v : S.Sf, fFin v (y.1 v)) *
      ∏ w : InfinitePlace F, fArch w (y.2 w) ∂Theta.mulHaarS S μ =
    (∏ v : S.Sf, ∫ z, fFin v z ∂Theta.mulHaarFin (μ v.1)) *
      ∏ w : InfinitePlace F, ∫ z, fArch w z ∂Theta.mulHaarC := by
  classical
  let μFin : Measure (∀ v : S.Sf, v.1.adicCompletion F) :=
    Measure.pi fun v : S.Sf => Theta.mulHaarFin (μ v.1)
  let μArch : Measure (InfinitePlace F → ℂ) :=
    Measure.pi fun _ : InfinitePlace F => Theta.mulHaarC
  let fFinPi : (∀ v : S.Sf, v.1.adicCompletion F) → ℂ := fun y =>
    ∏ v : S.Sf, fFin v (y v)
  let fArchPi : (InfinitePlace F → ℂ) → ℂ := fun y =>
    ∏ w : InfinitePlace F, fArch w (y w)
  letI : ∀ v : S.Sf, SigmaFinite (μ v.1).μ := fun v => by
    letI : ProperSpace (v.1.adicCompletion F) := bridgeFin_properSpace v.1
    exact inferInstance
  letI : ∀ v : S.Sf, SigmaFinite (Theta.mulHaarFin (μ v.1)) := fun v => by
    change SigmaFinite ((μ v.1).μ.withDensity fun z => ENNReal.ofReal (absFin v.1 z)⁻¹)
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  letI : SigmaFinite Theta.mulHaarC := by
    change SigmaFinite (volume.withDensity fun z : ℂ => ENNReal.ofReal (Complex.normSq z)⁻¹)
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  letI : SFinite μFin := by
    dsimp [μFin]
    infer_instance
  letI : SFinite μArch := by
    dsimp [μArch]
    infer_instance
  have hFinPi : Integrable fFinPi μFin := by
    dsimp [fFinPi, μFin]
    exact Integrable.fintype_prod_dep hFin
  have hArchPi : Integrable fArchPi μArch := by
    dsimp [fArchPi, μArch]
    exact Integrable.fintype_prod_dep hArch
  have hprod := MeasureTheory.integral_prod_mul (μ := μFin) (ν := μArch)
    fFinPi fArchPi
  have hfinFactor := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun v : S.Sf => Theta.mulHaarFin (μ v.1)) (fun v z => fFin v z)
  have harchFactor := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun w : InfinitePlace F => Theta.mulHaarC) (fun w z => fArch w z)
  change (∫ p : (∀ v : S.Sf, v.1.adicCompletion F) ×
      (InfinitePlace F → ℂ), fFinPi p.1 * fArchPi p.2 ∂(μFin.prod μArch)) = _
  calc
    _ = (∫ z, fFinPi z ∂μFin) * ∫ z, fArchPi z ∂μArch := hprod
    _ = _ := by
      simp only [fFinPi, fArchPi, μFin, μArch]
      rw [hfinFactor, harchFactor]


end ArtinPrimitiveRoots.Proofs.a2_weights_p
