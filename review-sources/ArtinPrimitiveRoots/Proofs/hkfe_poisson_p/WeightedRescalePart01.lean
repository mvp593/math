import /- Local package with a quoted directory name. -/ ArtinPrimitiveRoots.Hecke.Proofs.«HK-FE».hk_point_ideal_integral
import ArtinPrimitiveRoots.Hecke.Theta.RayTheta
import DedekindResidue.CompletedZeta.ClassTheta

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

def weightedRescaleAux_hkPrincipalRayIdeal [IsTotallyComplex K]
    (m : RayClassModulus K) (hm : m.finitePart = 0) (y : Kˣ) :
    rayClassPrimeToIdeals m :=
  ⟨toPrincipalIdeal (𝓞 K) K y, by
    intro v hv
    have hfalse : False := by simpa [hm] using hv
    exact hfalse.elim⟩

theorem weightedRescaleAux_hk_principal_raySubgroup_of_finitePart_zero [IsTotallyComplex K]
    {m : RayClassModulus K} (hm : m.finitePart = 0) (y : Kˣ) :
    weightedRescaleAux_hkPrincipalRayIdeal m hm y ∈ rayPrincipalIdealSubgroupInPrimeTo m := by
  have hyRay : IsRayCongruent m y := by
    constructor
    · intro v hv
      have hfalse : False := by simpa [hm] using hv
      exact hfalse.elim
    · intro v hv
      have hfalse : False := by
        rw [rayClassModulus_infinitePart_eq_empty (K := K) m] at hv
        simpa using hv
      exact hfalse.elim
  exact (rayPrincipalIdealSubgroupInPrimeTo_mem_iff m (weightedRescaleAux_hkPrincipalRayIdeal m hm y)).2
    ⟨y, hyRay, rfl⟩

theorem weightedRescaleAux_hk_fractionalCharValue_principal_mul [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (hm : m.finitePart = 0) (I : NumberFieldFractionalIdealGroup K) (y : Kˣ) :
    hkFractionalCharValue ψ ((toPrincipalIdeal (𝓞 K) K y * I)⁻¹) =
      hkFractionalCharValue ψ (I⁻¹) := by
  classical
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K y
  let A : rayClassPrimeToIdeals m := weightedRescaleAux_hkPrincipalRayIdeal m hm y
  have hAsub : A ∈ rayPrincipalIdealSubgroupInPrimeTo m :=
    weightedRescaleAux_hk_principal_raySubgroup_of_finitePart_zero hm y
  have hprime (J : NumberFieldFractionalIdealGroup K) :
      J ∈ rayClassPrimeToIdeals m := by
    intro v hv
    have hfalse : False := by simpa [hm] using hv
    exact hfalse.elim
  let B : rayClassPrimeToIdeals m := ⟨I⁻¹, hprime _⟩
  let C : rayClassPrimeToIdeals m := ⟨(P * I)⁻¹, hprime _⟩
  have hCA : C = B * A⁻¹ := by
    apply Subtype.ext
    change (P * I)⁻¹ = I⁻¹ * P⁻¹
    rw [mul_inv_rev]
  let q : rayClassPrimeToIdeals m →* RayClassGroup m :=
    QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)
  have hqA : q A = 1 :=
    (QuotientGroup.eq_one_iff (N := rayPrincipalIdealSubgroupInPrimeTo m) A).mpr hAsub
  have hqAinv : q A⁻¹ = 1 := by simp [map_inv, hqA]
  have hqCB : q C = q B := by
    calc
      q C = q B * q A⁻¹ := by rw [hCA, map_mul]
      _ = q B := by rw [hqAinv]; exact mul_one (q B)
  change hkFractionalCharValue ψ (C : NumberFieldFractionalIdealGroup K) =
    hkFractionalCharValue ψ (B : NumberFieldFractionalIdealGroup K)
  calc
    hkFractionalCharValue ψ (C : NumberFieldFractionalIdealGroup K) =
        (ψ (q C) : ℂ) := by simp [hkFractionalCharValue, q, C.property]
    _ = (ψ (q B) : ℂ) := congrArg (fun z : RayClassGroup m => (ψ z : ℂ)) hqCB
    _ = hkFractionalCharValue ψ (B : NumberFieldFractionalIdealGroup K) := by
        simp [hkFractionalCharValue, q, B.property]

theorem weightedRescaleAux_hk_span_coprime_iff_unit_residue {m : RayClassModulus K}
    {x : 𝓞 K} (hx : x ≠ 0) :
    IsCoprimeTo m (Ideal.span {x}) ↔
      IsUnit (Ideal.Quotient.mk (modulusIdeal m) x) := by
  rw [isCoprimeTo_iff_sup]
  have hspan : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
    exact mt Ideal.span_singleton_eq_bot.mp hx
  constructor
  · rintro ⟨_, hsup⟩
    have hcop : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) (modulusIdeal m) :=
      Ideal.isCoprime_iff_sup_eq.mpr hsup
    obtain ⟨a, ha, b, hb, hab⟩ := hcop.exists
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha
    have hmk1 : Ideal.Quotient.mk (modulusIdeal m) a = 1 := by
      have h := congrArg (Ideal.Quotient.mk (modulusIdeal m)) hab
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one] at h
      exact h
    have hmul :
        Ideal.Quotient.mk (modulusIdeal m) x *
          Ideal.Quotient.mk (modulusIdeal m) z = 1 := by
      calc
        Ideal.Quotient.mk (modulusIdeal m) x *
            Ideal.Quotient.mk (modulusIdeal m) z =
            Ideal.Quotient.mk (modulusIdeal m) (z * x) := by rw [map_mul, mul_comm]
        _ = 1 := by
          calc
            Ideal.Quotient.mk (modulusIdeal m) (z * x) =
                Ideal.Quotient.mk (modulusIdeal m) (x * z) := by rw [mul_comm]
            _ = Ideal.Quotient.mk (modulusIdeal m) a := by rw [hz]
            _ = 1 := hmk1
    exact (isUnit_iff_exists).2 ⟨Ideal.Quotient.mk (modulusIdeal m) z, hmul,
      by simpa [mul_comm] using hmul⟩
  · intro hunit
    obtain ⟨z, hxz, hzx⟩ := (isUnit_iff_exists.mp hunit)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmk1 : Ideal.Quotient.mk (modulusIdeal m) (x * a) = 1 := by
      simpa [map_mul] using hxz
    have hmod : x * a - 1 ∈ modulusIdeal m :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := modulusIdeal m) _ _).mp hmk1
    have hneg : -(x * a - 1) = 1 - x * a := by ring
    have hmem : 1 - x * a ∈ modulusIdeal m := by
      have h := (modulusIdeal m).neg_mem hmod
      rw [hneg] at h
      exact h
    have hcop : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) (modulusIdeal m) :=
      (Ideal.isCoprime_iff_exists).2
        ⟨x * a, Ideal.mem_span_singleton.mpr ⟨a, by ring⟩,
          1 - x * a, hmem, by ring⟩
    have hsup := Ideal.isCoprime_iff_sup_eq.mp hcop
    exact ⟨hspan, hsup⟩

theorem weightedRescaleAux_hk_coprimeTo_principal_congruence [IsTotallyComplex K]
    {m : RayClassModulus K} (A B : Ideal (𝓞 K)) (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥)
    (q : Kˣ)
    (hAB : (A : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (q : K) *
        (B : FractionalIdeal (𝓞 K)⁰ K))
    (hcong : (q : K) - 1 ∈
      (((hkModulusUnit m * (idealUnit B hB0)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K))) :
    IsCoprimeTo m A ↔ IsCoprimeTo m B := by
  classical
  have hAiff := isCoprimeTo_iff_sup m A
  have hBiff := isCoprimeTo_iff_sup m B
  have hBcoe : (B : FractionalIdeal (𝓞 K)⁰ K) =
      (idealUnit B hB0 : FractionalIdeal (𝓞 K)⁰ K) := by
    simp [idealUnit]
  rw [hAiff, hBiff]
  constructor
  · rintro ⟨_, hAsup⟩
    have hAM : IsCoprime A (modulusIdeal m) :=
      Ideal.isCoprime_iff_sup_eq.mpr hAsup
    obtain ⟨a, ha, b, hb, hab⟩ := hAM.exists
    have haF : (algebraMap (𝓞 K) K a) ∈ (A : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) ha
    rw [hAB] at haF
    obtain ⟨x, hxF, hax⟩ := (FractionalIdeal.mem_singleton_mul).mp haF
    obtain ⟨x₀, hx₀, hxval⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hxF
    have hcrossF := FractionalIdeal.mul_mem_mul hcong
      (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hx₀)
    rw [hBcoe] at hcrossF
    have hcancel : hkModulusUnit m * (idealUnit B hB0)⁻¹ *
        idealUnit B hB0 = hkModulusUnit m := by group
    have hcross' : ((q : K) - 1) * (algebraMap (𝓞 K) K x₀) ∈
        (((hkModulusUnit m : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (𝓞 K)⁰ K)) := by
      have hcrossGroup : ((q : K) - 1) * (algebraMap (𝓞 K) K x₀) ∈
          (((hkModulusUnit m * (idealUnit B hB0)⁻¹ * idealUnit B hB0 :
            NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K)) := by
        simpa only [← Units.val_mul] using hcrossF
      rw [hcancel] at hcrossGroup
      exact hcrossGroup
    obtain ⟨d, hd, hdval⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hcross'
    have hcomb : x₀ + (b + d) = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      calc
        algebraMap (𝓞 K) K (x₀ + (b + d)) =
            (algebraMap (𝓞 K) K x₀) +
              ((algebraMap (𝓞 K) K b) + (algebraMap (𝓞 K) K d)) := by simp
        _ = (q : K) * (algebraMap (𝓞 K) K x₀) +
              algebraMap (𝓞 K) K b := by rw [hdval]; ring
        _ = algebraMap (𝓞 K) K a + algebraMap (𝓞 K) K b := by
              rw [← hxval] at hax
              rw [← hax]
        _ = 1 := by exact_mod_cast hab
    have hBM : IsCoprime B (modulusIdeal m) :=
      (Ideal.isCoprime_iff_exists).mpr
        ⟨x₀, hx₀, b + d, Ideal.add_mem _ hb hd, hcomb⟩
    exact ⟨hB0, Ideal.isCoprime_iff_sup_eq.mp hBM⟩
  · rintro ⟨_, hBsup⟩
    have hBM : IsCoprime B (modulusIdeal m) :=
      Ideal.isCoprime_iff_sup_eq.mpr hBsup
    obtain ⟨b, hb, c, hc, hbc⟩ := hBM.exists
    have hbF : (algebraMap (𝓞 K) K b) ∈ (B : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hb
    have hqbf : (q : K) * algebraMap (𝓞 K) K b ∈
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (q : K) *
          (B : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_singleton_mul).mpr ⟨algebraMap (𝓞 K) K b, hbF, rfl⟩
    rw [← hAB] at hqbf
    obtain ⟨a, ha, haval⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hqbf
    have hcrossF := FractionalIdeal.mul_mem_mul hcong hbF
    rw [hBcoe] at hcrossF
    have hcross' : ((q : K) - 1) * algebraMap (𝓞 K) K b ∈
        (((hkModulusUnit m : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (𝓞 K)⁰ K)) := by
      have hcrossGroup : ((q : K) - 1) * algebraMap (𝓞 K) K b ∈
          (((hkModulusUnit m * (idealUnit B hB0)⁻¹ * idealUnit B hB0 :
            NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K)) := by
        simpa only [← Units.val_mul] using hcrossF
      have hcancel' : hkModulusUnit m * (idealUnit B hB0)⁻¹ *
          idealUnit B hB0 = hkModulusUnit m := by group
      rw [hcancel'] at hcrossGroup
      exact hcrossGroup
    obtain ⟨d, hd, hdval⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hcross'
    have hcomb : a + (c - d) = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      calc
        algebraMap (𝓞 K) K (a + (c - d)) =
            algebraMap (𝓞 K) K a +
              (algebraMap (𝓞 K) K c - algebraMap (𝓞 K) K d) := by simp
        _ = (q : K) * algebraMap (𝓞 K) K b +
              (algebraMap (𝓞 K) K c - algebraMap (𝓞 K) K d) := by rw [haval]
        _ = algebraMap (𝓞 K) K b + algebraMap (𝓞 K) K c := by rw [hdval]; ring
        _ = 1 := by exact_mod_cast hbc
    have hAM : IsCoprime A (modulusIdeal m) :=
      (Ideal.isCoprime_iff_exists).mpr
        ⟨a, ha, c - d, Ideal.sub_mem _ hc hd, hcomb⟩
    exact ⟨hA0, Ideal.isCoprime_iff_sup_eq.mp hAM⟩


end ArtinPrimitiveRoots.Hecke

end
