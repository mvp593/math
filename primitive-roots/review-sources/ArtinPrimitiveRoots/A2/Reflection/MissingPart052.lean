import ArtinPrimitiveRoots.A2.Reflection.MissingPart031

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
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_minus_fourier
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (y : S.FSˣ) :
    let term : Fˣ → ℂ := fun ν =>
      ∑ᶠ d : Digits R r, digitAlpha R r d *
        R.T.W (R.chars.L (rowClass R r))
          (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
    Summable term ∧
      digitSum R r true false y = digitSum R r true true y + ∑' ν, term ν := by
  classical
  let V := {v : FinPlace F // v ∈ R.exterior.support r.ideal}
  letI : ∀ v : V, Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  let L := R.chars.L (rowClass R r)
  let W (d : Digits R r) (ν : Fˣ) : ℂ :=
    R.T.W L (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
  have hW (d : Digits R r) : Summable (W d) := by
    simpa only [W, mul_assoc] using
      (R.T.fourier L (R.mem_family (rowClass R r))
        (R.C.rat weylGL * digitPoint R r y d)).1
  have hA (d : Digits R r) : Summable (fun ν => digitAlpha R r d * W d ν) :=
    (hW d).mul_left _
  have hsum : Summable (fun ν => ∑ d : Digits R r, digitAlpha R r d * W d ν) :=
    summable_sum (fun d _ => hA d)
  have hθ (d : Digits R r) :
      digitAlpha R r d * R.T.θ L (R.C.rat weylGL * digitPoint R r y d) =
        digitAlpha R r d * R.T.θN L (R.C.rat weylGL * digitPoint R r y d) +
          ∑' ν, digitAlpha R r d * W d ν := by
    have h := (R.T.fourier L (R.mem_family (rowClass R r))
      (R.C.rat weylGL * digitPoint R r y d)).2
    have h' : R.T.θ L (R.C.rat weylGL * digitPoint R r y d) =
        R.T.θN L (R.C.rat weylGL * digitPoint R r y d) + ∑' ν, W d ν := by
      simpa only [W, mul_assoc] using h
    rw [h', mul_add, (hW d).tsum_mul_left]
  constructor
  · simpa only [finsum_eq_sum_of_fintype] using hsum
  · change (∑ᶠ d : Digits R r,
        digitAlpha R r d * R.T.θ L (R.C.rat weylGL * digitPoint R r y d)) =
      (∑ᶠ d : Digits R r,
        digitAlpha R r d * R.T.θN L (R.C.rat weylGL * digitPoint R r y d)) +
          ∑' ν, ∑ᶠ d : Digits R r, digitAlpha R r d * W d ν
    simp only [finsum_eq_sum_of_fintype]
    calc
      (∑ d : Digits R r,
          digitAlpha R r d * R.T.θ L (R.C.rat weylGL * digitPoint R r y d)) =
        ∑ d : Digits R r,
          (digitAlpha R r d * R.T.θN L (R.C.rat weylGL * digitPoint R r y d) +
            ∑' ν, digitAlpha R r d * W d ν) :=
        Finset.sum_congr rfl (fun d _ => hθ d)
      _ = (∑ d : Digits R r,
          digitAlpha R r d * R.T.θN L (R.C.rat weylGL * digitPoint R r y d)) +
            ∑' ν, ∑ d : Digits R r, digitAlpha R r d * W d ν := by
        rw [Finset.sum_add_distrib, Summable.tsum_finsetSum (fun d _ => hA d)]

theorem reflectionAux_rf_pairing_masked_factorization
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) (y : S.FSˣ) :
    (∑ᶠ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)) =
      sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
        rotated R (rowClass R r) (S.diagU ν / y) *
        (∏ v ∈ R.exterior.support r.ideal,
          ∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
            maskAlpha D A v (primeGen R v) (digitExponent r v) x *
              R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
                R.C.n v (Multiplicative.ofAdd (algebraMap F _
                  (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))) *
        (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal),
          R.T.Wv v (R.C.a v (toLoc v ν))) := by
  classical
  let T0 := R.exterior.support r.ideal
  let V := {v : FinPlace F // v ∈ T0}
  letI : ∀ v : V, Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  let sPart : ℂ := sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
    rotated R (rowClass R r) (S.diagU ν / y)
  let tail : ℂ :=
    ∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0),
      R.T.Wv v (R.C.a v (toLoc v ν))
  let localWeyl (v : FinPlace F) (x : 𝓞 F ⧸ v.asIdeal) : ℂ :=
    R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
      R.C.n v (Multiplicative.ofAdd (algebraMap F _
        (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))
  let masked (v : FinPlace F) (x : 𝓞 F ⧸ v.asIdeal) : ℂ :=
    maskAlpha D A v (primeGen R v) (digitExponent r v) x * localWeyl v x
  have hw : R.C.wS * R.C.aS y = R.C.aS y⁻¹ * R.C.wS := by
    calc
      R.C.wS * R.C.aS y = (R.C.wS * R.C.aS y * R.C.wS⁻¹) * R.C.wS := by group
      _ = R.C.aS y⁻¹ * R.C.wS := by rw [R.C.liftS_wa]
  have hS : R.T.WS (R.chars.L (rowClass R r))
      (R.C.aS (S.diagU ν) * R.C.wS * R.C.aS y) = sPart := by
    rw [mul_assoc, hw, ← mul_assoc, R.C.aS_mul, mul_assoc,
      R.T.WS_genuine (R.chars.L (rowClass R r)) (R.mem_family (rowClass R r))]
    simp [sPart, rotated, sCocycle, muThree, map_pow, div_eq_mul_inv]
  have hFactor (d : Digits R r) :
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d) =
      sPart * (∏ v : V, localWeyl v.1 (d v)) * tail := by
    let g : FinPlace F → R.C.G := fun v =>
      if hv : v ∈ T0 then
        R.C.n v (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F)
          (algebraMap (𝓞 F) F (d ⟨v, hv⟩).out / (primeGen R v : F))))
      else 1
    have hg : ∀ v ∈ T0, g v ∈ R.C.Gloc v := by
      intro v hv
      simp [g, hv]
      exact R.C.n_mem v _
    have hT0ext : ∀ v ∈ T0, v ∉ S.Sf :=
      fun v hv => R.exterior.support_exterior r.ideal v hv
    have hmapDigit : T0.attach.toList.map (fun v =>
        R.C.n v.1 (Multiplicative.ofAdd (algebraMap F (v.1.adicCompletion F)
          (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))))) =
        T0.attach.toList.map (fun v => g v.1) := by
      apply List.map_congr_left
      intro v hv
      simp [g, v.2]
    have hperm0 : (T0.attach.toList.map Subtype.val).Perm T0.toList := by
      apply List.perm_of_nodup_nodup_toFinset_eq
      · exact (T0.attach.nodup_toList).map Subtype.val_injective
      · exact T0.nodup_toList
      · ext v
        simp
    have hpermG :
        (T0.attach.toList.map (fun v => g v.1)).Perm (T0.toList.map g) := by
      change List.Perm (List.map (g ∘ Subtype.val) T0.attach.toList) (List.map g T0.toList)
      simpa only [List.map_map] using hperm0.map g
    have hpairNe : (T0.attach.toList).Pairwise (· ≠ ·) :=
      List.nodup_iff_pairwise_ne.mp T0.attach.nodup_toList
    have hpairG : (T0.attach.toList.map (fun v => g v.1)).Pairwise Commute := by
      exact List.Pairwise.map (fun v : {v // v ∈ T0} => g v.1)
        (by
          intro v w hne
          have hplaces : v.1 ≠ w.1 := by
            intro heq
            apply hne
            exact Subtype.ext heq
          exact R.C.comm_loc v.1 w.1 hplaces (g v.1) (hg v.1 v.2)
            (g w.1) (hg w.1 w.2))
        hpairNe
    have harg : R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d =
        (R.C.rat (diagGL ν) * R.C.rat weylGL * R.C.aS y) *
          (T0.toList.map g).prod := by
      rw [digitPoint, hmapDigit]
      calc
        (R.C.rat (diagGL ν) * R.C.rat weylGL) *
            (R.C.aS y * (T0.attach.toList.map (fun v => g v.1)).prod) =
            (R.C.rat (diagGL ν) * R.C.rat weylGL * R.C.aS y) *
              (T0.attach.toList.map (fun v => g v.1)).prod := by simp only [mul_assoc]
        _ = _ := by rw [List.Perm.prod_eq' hpermG hpairG]
    have hProduct :
        (∏ v ∈ T0, R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v * g v)) =
          ∏ v : V, localWeyl v.1 (d v) := by
      rw [← Finset.prod_coe_sort T0]
      apply Finset.prod_congr rfl
      intro v hv
      simp [g, v.2, localWeyl]
    have h := R.T.factor (R.chars.L (rowClass R r))
      (R.mem_family (rowClass R r)) ν true (R.C.aS y) (R.C.aS_mem y)
      T0 hT0ext g hg
    simp only [↓reduceIte] at h
    rw [← harg, hS, hProduct] at h
    exact h
  have hWeighted (d : Digits R r) :
      digitAlpha R r d * R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d) =
      sPart * (∏ v : V, masked v.1 (d v)) * tail := by
    rw [hFactor]
    change (∏ v : V, maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v)) *
        (sPart * (∏ v : V, localWeyl v.1 (d v)) * tail) =
      sPart * (∏ v : V,
        maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v) *
          localWeyl v.1 (d v)) * tail
    rw [Finset.prod_mul_distrib]
    ring
  have hMass : (∑ d : Digits R r, ∏ v : V, masked v.1 (d v)) =
      ∏ v ∈ T0, ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, masked v x := by
    rw [← Finset.prod_coe_sort T0]
    simp only [finsum_eq_sum_of_fintype]
    exact (Fintype.prod_sum (fun v : V => masked v.1)).symm
  change (∑ᶠ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)) =
    sPart * (∏ v ∈ T0, ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, masked v x) * tail
  calc
    (∑ᶠ d : Digits R r, digitAlpha R r d *
        R.T.W (R.chars.L (rowClass R r))
          (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)) =
      ∑ d : Digits R r, sPart * (∏ v : V, masked v.1 (d v)) * tail := by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl (fun d _ => hWeighted d)
    _ = sPart * (∑ d : Digits R r, ∏ v : V, masked v.1 (d v)) * tail := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = sPart * (∏ v ∈ T0, ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, masked v x) * tail := by
      rw [hMass]


end Reflection

end ArtinPrimitiveRoots.A2
