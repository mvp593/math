import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart016

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

open scoped ComplexOrder
open Metric Set Complex
open scoped Topology
set_option maxHeartbeats 1000000
/-- **ext:hecke-continuation** (Tate, Main Theorem 4.4.1 and §4.5; blueprint:140).
For a primitive nonprincipal finite-order character of a totally complex number field, the Hecke
series has an entire continuation, polynomial growth on vertical strips, and the completed
functional equation with a root number of modulus one. Corrected per sol-gate-a2 to restrict the
pointwise Gamma product to arguments where both Gamma factors are regular. -/
theorem ext_hecke_continuation (hTC : IsTotallyComplex F)
    (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (hfin : IsOfFinOrder ω) (hnon : ω ≠ 1)
    (𝔣 : Ideal (𝓞 F)) (h𝔣 : IsPrimitiveConductor ω 𝔣) :
    ∃ L Ldual : ℂ → ℂ,
      Differentiable ℂ L ∧ Differentiable ℂ Ldual ∧
      (∀ s : ℂ, 1 < s.re → L s = heckeLSeries ω s) ∧
      (∀ s : ℂ, 1 < s.re → Ldual s = heckeLSeries (ω⁻¹) s) ∧
      (∀ a b : ℝ, a ≤ b → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
          ‖L s‖ ≤ C * Real.rpow (2 + |s.im|) A) ∧
      (∀ a b : ℝ, a ≤ b → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
          ‖Ldual s‖ ≤ C * Real.rpow (2 + |s.im|) A) ∧
      ∃ W : ℂ, ‖W‖ = 1 ∧ ∀ s : ℂ,
      (∀ n : ℕ, s ≠ -(n : ℂ)) →
      (∀ n : ℕ, 1 - s ≠ -(n : ℂ)) →
          completedHeckeValue L 𝔣 s =
            W * completedHeckeValue Ldual 𝔣 (1 - s) := by
  letI : IsTotallyComplex F := hTC
  obtain ⟨m, ψ, hmNorm, hψ, hp, hseries, hseriesInv⟩ :=
    ArtinPrimitiveRoots.Proofs.A2FreqP.exists_primitive_ray_bridge
      (F := F) ω hfin hnon 𝔣 h𝔣
  let L : ℂ → ℂ := ArtinPrimitiveRoots.Hecke.hkEntireL ψ
  let Ldual : ℂ → ℂ := ArtinPrimitiveRoots.Hecke.hkEntireL (ψ⁻¹)
  obtain ⟨hLd, hLdualD, hLray, hLdualRay, hCd, hCdualD,
      hCeq, hCdualEq, hW⟩ :=
    ArtinPrimitiveRoots.Hecke.hk_fe_export_to_ext_hecke_continuation ψ hψ hp
  have hAgree : ∀ s : ℂ, 1 < s.re → L s = heckeLSeries ω s := by
    intro s hs
    exact (hLray s hs).trans (hseries s hs).symm
  have hAgreeDual : ∀ s : ℂ, 1 < s.re → Ldual s = heckeLSeries (ω⁻¹) s := by
    intro s hs
    exact (hLdualRay s hs).trans (hseriesInv s hs).symm
  have hAgreeRay : ∀ s : ℂ, 1 < s.re →
      L s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s := by
    intro s hs
    simpa [L] using hLray s hs
  have hAgreeInvRay : ∀ s : ℂ, 1 < s.re →
      Ldual s = ArtinPrimitiveRoots.Hecke.LSeriesRay (ψ⁻¹) s := by
    intro s hs
    simpa [Ldual] using hLdualRay s hs
  have hCompletedEq (G : ℂ → ℂ) (s : ℂ) :
      ArtinPrimitiveRoots.Hecke.hkCompletedValue G m s = completedHeckeValue G 𝔣 s := by
    unfold ArtinPrimitiveRoots.Hecke.hkCompletedValue completedHeckeValue
    have hdisc : ((NumberField.discr F).natAbs : ℝ) = |NumberField.discr F| := by
      simp
    have hbase :
        ((NumberField.discr F).natAbs : ℝ) *
            (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ) =
          |NumberField.discr F| * (Ideal.absNorm 𝔣 : ℝ) := by
      rw [hdisc, hmNorm]
    rw [hbase]
  have hfe := hW
  rcases hfe with ⟨W, hWnorm, hWfe⟩
  have hψInv : ψ⁻¹ ≠ 1 := by
    intro hInv
    apply hψ
    calc
      ψ = (ψ⁻¹)⁻¹ := (inv_inv ψ).symm
      _ = (1 : ClassFieldTheory.RayClassGroup m →* ℂˣ)⁻¹ :=
        congrArg Inv.inv hInv
      _ = 1 := by ext C; simp
  have hpInv : ArtinPrimitiveRoots.Hecke.HKPrimitive (ψ⁻¹) := by
    simpa [ArtinPrimitiveRoots.Hecke.HKPrimitive] using
      ArtinPrimitiveRoots.Dictionary.HKDICTRay.primitive_inv ψ hp
  have hWne : W ≠ 0 := by
    intro hzero
    rw [hzero] at hWnorm
    norm_num at hWnorm
  have hWInv : ‖W⁻¹‖ = 1 := by rw [norm_inv, hWnorm]; norm_num
  have hWfeInv : ∀ s : ℂ,
      ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s =
        W⁻¹ * ArtinPrimitiveRoots.Hecke.hkCompleted ψ (1 - s) := by
    intro s
    have h := hWfe (1 - s)
    have hEq : ArtinPrimitiveRoots.Hecke.hkCompleted ψ (1 - s) =
        W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s := by simpa using h
    calc
      ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s =
          W⁻¹ * (W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s) := by
            simp [hWne]
      _ = W⁻¹ * ArtinPrimitiveRoots.Hecke.hkCompleted ψ (1 - s) := by rw [← hEq]
  refine ⟨L, Ldual, ?_, ?_, hAgree, hAgreeDual, ?_, ?_, ⟨W, hWnorm, ?_⟩⟩
  · simpa [L] using hLd
  · simpa [Ldual] using hLdualD
  · exact zeroFreeNodeAux_hk_ray_strip_growth ψ hψ hp L Ldual (by rfl) (by rfl)
      hLd hLdualD hAgreeRay hAgreeInvRay
      hCeq hCdualEq W hWnorm hWfe
  · exact zeroFreeNodeAux_hk_ray_strip_growth (ψ⁻¹) hψInv hpInv Ldual L (by rfl) (by rfl)
      hLdualD hLd
      hAgreeInvRay hAgreeRay hCdualEq hCeq W⁻¹ hWInv hWfeInv
  · intro s hs h1s
    calc
      completedHeckeValue L 𝔣 s =
          ArtinPrimitiveRoots.Hecke.hkCompletedValue L m s := (hCompletedEq L s).symm
      _ = ArtinPrimitiveRoots.Hecke.hkCompleted ψ s := (hCeq s hs).symm
      _ = W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) (1 - s) := hWfe s
      _ = W * ArtinPrimitiveRoots.Hecke.hkCompletedValue Ldual m (1 - s) := by
        rw [hCdualEq (1 - s) h1s]
      _ = W * completedHeckeValue Ldual 𝔣 (1 - s) := by
        rw [hCompletedEq Ldual (1 - s)]



end ArtinPrimitiveRoots.A2
