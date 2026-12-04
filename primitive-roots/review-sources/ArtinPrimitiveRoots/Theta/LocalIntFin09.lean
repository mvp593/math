import ArtinPrimitiveRoots.Theta.LocalIntFin08

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem localIntAux_exists_near_one_sixth_power (v : FinPlace F) :
    ∃ m : ℕ, ∀ u : (v.adicCompletion F)ˣ,
      ((u : v.adicCompletion F) - 1) ∈ ball v (m : ℤ) → ∃ a, u = a ^ 6 := by
  let K := v.adicCompletion F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  letI : NormedField K := inferInstance
  let f : K → K := fun x => x ^ 6
  have hderiv : HasStrictDerivAt f (6 : K) 1 := by
    simpa [f] using (hasStrictDerivAt_pow 6 (1 : K))
  have h6 : (6 : K) ≠ 0 := by norm_num
  let hf := hderiv.hasStrictFDerivAt_equiv h6
  let e := hf.toOpenPartialHomeomorph f
  have h1source : (1 : K) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have h1target : (1 : K) ∈ e.target := by
    have h := e.map_source h1source
    simpa [e, f] using h
  have hopen : IsOpen e.target := e.open_target
  obtain ⟨m, hm⟩ := localIntAux_exists_ballTranslate_subset hopen h1target
  refine ⟨m, ?_⟩
  intro u hu
  have htarget : (u : K) ∈ e.target := hm hu
  have hroot : f (e.symm (u : K)) = (u : K) := by
    simpa [e] using e.right_inv htarget
  have hroot_ne : e.symm (u : K) ≠ 0 := by
    intro hz
    apply u.ne_zero
    rw [← hroot]
    simp [f, hz]
  refine ⟨Units.mk0 (e.symm (u : K)) hroot_ne, ?_⟩
  apply Units.ext
  change (u : K) = f (e.symm (u : K))
  exact hroot.symm

theorem localIntAux_jacquet_ballNeg_nat_add (N : ℕ) {x y : v.adicCompletion F}
    (hx : x ∈ ball v (-(N : ℤ))) (hy : y ∈ ball v (-(N : ℤ))) :
    x + y ∈ ball v (-(N : ℤ)) := by
  simp only [ball, Int.neg_neg] at hx hy ⊢
  exact (Valued.v.map_add_le_max' x y).trans (max_le hx hy)

theorem localIntAux_jacquet_ballNeg_nat_neg (N : ℕ) {x : v.adicCompletion F}
    (hx : x ∈ ball v (-(N : ℤ))) : -x ∈ ball v (-(N : ℤ)) := by
  simp only [ball, Int.neg_neg, Set.mem_setOf_eq] at hx ⊢
  rw [Valuation.map_neg]
  exact hx

theorem localIntAux_jacquet_inv_mem_ball_of_not_mem {N : ℕ} {x : v.adicCompletion F}
    (hx : x ∉ ball v (-(N : ℤ))) : x⁻¹ ∈ ball v (N : ℤ) := by
  have hx0 : x ≠ 0 := by
    intro h
    apply hx
    simp [h, ball]
  have hvx : Valued.v x ≠ 0 := by simpa [hx0]
  have hlarge : WithZero.exp (N : ℤ) < Valued.v x := by
    apply lt_of_not_ge
    intro hle
    apply hx
    simpa only [ball, Int.neg_neg, Set.mem_setOf_eq] using hle
  have hxvpos : 0 < Valued.v x := WithZero.exp_pos.trans hlarge
  have hinv : (Valued.v x)⁻¹ < (WithZero.exp (N : ℤ))⁻¹ :=
    (inv_lt_inv₀ hxvpos WithZero.exp_pos).2 hlarge
  change Valued.v x⁻¹ ≤ WithZero.exp (-(N : ℤ))
  rw [show Valued.v x⁻¹ = (Valued.v x)⁻¹ by simp]
  exact le_of_lt (hinv.trans_eq (by simp))

theorem localIntAux_jacquet_ball_mul {m n : ℤ} {x y : v.adicCompletion F}
    (hx : x ∈ ball v m) (hy : y ∈ ball v n) : x * y ∈ ball v (m + n) := by
  simp only [ball, Set.mem_setOf_eq] at hx hy ⊢
  rw [map_mul]
  calc
    Valued.v x * Valued.v y ≤ WithZero.exp (-m) * WithZero.exp (-n) := mul_le_mul' hx hy
    _ = WithZero.exp (-(m + n)) := by rw [← WithZero.exp_add]; congr 1 <;> ring

theorem localIntAux_jacquet_integral_comp_addLeft_set (μ : LocHaar v) (b : v.adicCompletion F)
    (S : Set (v.adicCompletion F)) (hS : MeasurableSet S)
    (hpre : (MeasurableEquiv.addLeft b) ⁻¹' S = S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : v.adicCompletion F → E) :
    ∫ x in S, f (b + x) ∂μ.μ = ∫ x in S, f x ∂μ.μ := by
  let e : v.adicCompletion F ≃ᵐ v.adicCompletion F := MeasurableEquiv.addLeft b
  have hmap := e.restrict_map μ.μ S
  have htrans : Measure.map e μ.μ = μ.μ := by
    simpa [e] using Measure.IsAddLeftInvariant.map_add_left_eq_self b
  rw [htrans, hpre] at hmap
  have hpres : MeasurePreserving e (μ.μ.restrict S) (μ.μ.restrict S) :=
    ⟨e.measurable, hmap.symm⟩
  change ∫ x, f (e x) ∂(μ.μ.restrict S) = ∫ x, f x ∂(μ.μ.restrict S)
  exact MeasurePreserving.integral_comp' hpres f

theorem localIntAux_jacquet_section_w_n_formula (L : FinLocalCover D H v) (T : TorusRep D H v)
    (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f) (mf : ℕ)
    (hmf : L.m0 ≤ mf) (hK : ∀ g, ∀ k ∈ L.Kc mf, f (g * k) = f g)
    (x : v.adicCompletion F) (hx : x ≠ 0) (hxInv : x⁻¹ ∈ ball v (mf : ℤ)) :
    f (L.w * L.n (Multiplicative.ofAdd x)) =
      ((absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) (f 1) := by
  let X : (v.adicCompletion F)ˣ := Units.mk0 x hx
  let y : (v.adicCompletion F)ˣ := -(X⁻¹ * X⁻¹)
  have hBruhat : L.w * L.n (Multiplicative.ofAdd x) =
      L.n (Multiplicative.ofAdd (x⁻¹)) * L.a y *
        L.nbar (Multiplicative.ofAdd (x⁻¹)) := by
    simpa [X, y] using L.lift_wn X
  have hbarK : L.nbar (Multiplicative.ofAdd (x⁻¹)) ∈ L.Kc mf :=
    L.nbar_Kc mf hmf x⁻¹ hxInv
  have hright : f (L.nbar (Multiplicative.ofAdd (x⁻¹))) = f 1 := by
    simpa using hK 1 (L.nbar (Multiplicative.ofAdd (x⁻¹))) hbarK
  calc
    f (L.w * L.n (Multiplicative.ofAdd x)) =
        f (L.n (Multiplicative.ofAdd (x⁻¹)) * L.a y *
          L.nbar (Multiplicative.ofAdd (x⁻¹))) := by rw [hBruhat]
    _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa y (f (L.nbar (Multiplicative.ofAdd (x⁻¹)))) := hf.1 _ _ _
    _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (f 1) := by rw [hright]

set_option maxHeartbeats 5000000 in
theorem jacquet_stable (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → jacquetTrunc L A μ N f = jacquet L A μ f := by
  classical
  let K := v.adicCompletion F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  letI : NormedField K := inferInstance
  obtain ⟨d, hψ, hbad⟩ := psi_conductor A v
  obtain ⟨mf, hmf, hK⟩ := hf.2.2
  obtain ⟨m6, hsix⟩ := localIntAux_exists_near_one_sixth_power v
  let M := max mf m6
  let N0 := M + d + 1
  let B0 : Set K := ball v (-(N0 : ℤ))
  let kfun : K → T.V := fun x => A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))
  have hzeroB0 : (0 : K) ∈ B0 := by
    change (0 : K) ∈ {z : K | Valued.v z ≤ WithZero.exp (N0 : ℤ)}
    exact Set.mem_setOf_eq.mpr (by simp)
  have hmfM : mf ≤ M := le_max_left _ _
  have hm6M : m6 ≤ M := le_max_right _ _
  have hmfN0 : mf ≤ N0 := by dsimp [N0]; omega
  have hdN0 : d + 1 ≤ N0 := by dsimp [N0]; omega
  obtain ⟨b, hb, hψb⟩ := hbad
  have hb' : b ∈ ball v (-((d + 1 : ℕ) : ℤ)) := by simpa using hb
  have hb0 : b ∈ B0 := by
    dsimp [B0]
    exact localIntAux_ballNeg_nat_mono (by dsimp [N0]; omega) hb'
  have hψneg : A.ψ v (-b) ≠ 1 := by
    rw [AddChar.map_neg_eq_inv]
    exact inv_ne_one.mpr hψb
  have hB0iff (x : K) : b + x ∈ B0 ↔ x ∈ B0 := by
    constructor
    · intro hx
      have hsum := localIntAux_jacquet_ballNeg_nat_add N0
        (localIntAux_jacquet_ballNeg_nat_neg N0 hb0) hx
      simpa [add_assoc] using hsum
    · intro hx
      exact localIntAux_jacquet_ballNeg_nat_add N0 hb0 hx
  have hpreB0 : (MeasurableEquiv.addLeft b) ⁻¹' B0 = B0 := by
    ext x
    change b + x ∈ B0 ↔ x ∈ B0
    exact hB0iff x
  have hB0open : IsOpen B0 := by
    dsimp [B0]
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hB0meas : MeasurableSet B0 := hB0open.measurableSet
  have hBigInt (N : ℕ) : IntegrableOn kfun (ball v (-(N : ℤ))) μ.μ := by
    exact localIntAux_jacquetKernel_integrableOn L T A μ s f hf N
  have hAnnulusZero (N : ℕ) (hN : N0 ≤ N) :
      ∫ x in ball v (-(N : ℤ)) \ B0, kfun x ∂μ.μ = 0 := by
    let BN : Set K := ball v (-(N : ℤ))
    let S : Set K := BN \ B0
    have hbN : b ∈ BN := by
      dsimp [BN]
      exact localIntAux_ballNeg_nat_mono hN hb0
    have hpreBN : (MeasurableEquiv.addLeft b) ⁻¹' BN = BN := by
      ext x
      change b + x ∈ BN ↔ x ∈ BN
      constructor
      · intro hx
        have hsum := localIntAux_jacquet_ballNeg_nat_add N
          (localIntAux_jacquet_ballNeg_nat_neg N hbN) hx
        simpa [BN, add_assoc] using hsum
      · intro hx
        exact localIntAux_jacquet_ballNeg_nat_add N hbN hx
    have hpreS : (MeasurableEquiv.addLeft b) ⁻¹' S = S := by
      change (MeasurableEquiv.addLeft b) ⁻¹' (BN \ B0) = BN \ B0
      rw [Set.preimage_sdiff, hpreBN, hpreB0]
    have hBNopen : IsOpen BN := by
      dsimp [BN]
      exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
    have hSmeas : MeasurableSet S := hBNopen.measurableSet.diff hB0meas
    let I : T.V := ∫ x in S, kfun x ∂μ.μ
    have hsectionAdd (x : K) (hxS : x ∈ S) :
        f (L.w * L.n (Multiplicative.ofAdd (b + x))) =
          f (L.w * L.n (Multiplicative.ofAdd x)) := by
      have hxNot : x ∉ B0 := (Set.mem_sdiff x).mp hxS |>.2
      have hx'Not : b + x ∉ B0 := by
        intro hx'
        exact hxNot ((hB0iff x).mp hx')
      have hx0 : x ≠ 0 := by
        intro hx
        exact hxNot (by simpa [hx] using hzeroB0)
      have hx'0 : b + x ≠ 0 := by
        intro hx
        exact hx'Not (by simpa [hx] using hzeroB0)
      have hxInvN0 : x⁻¹ ∈ ball v (N0 : ℤ) := by
        simpa [B0] using localIntAux_jacquet_inv_mem_ball_of_not_mem hxNot
      have hx'InvN0 : (b + x)⁻¹ ∈ ball v (N0 : ℤ) := by
        simpa [B0] using localIntAux_jacquet_inv_mem_ball_of_not_mem hx'Not
      have hxInvM : x⁻¹ ∈ ball v (mf : ℤ) := localIntAux_ballNat_mono hmfN0 hxInvN0
      have hx'InvM : (b + x)⁻¹ ∈ ball v (mf : ℤ) := localIntAux_ballNat_mono hmfN0 hx'InvN0
      have hbval : Valued.v b ≤ WithZero.exp (N0 : ℤ) := by
        simpa [B0, ball, Int.neg_neg] using hb0
      have hxvalnot : ¬ Valued.v x ≤ WithZero.exp (N0 : ℤ) := by
        intro hxval
        have hxB0 : x ∈ B0 := by
          change x ∈ {z : K | Valued.v z ≤ WithZero.exp (N0 : ℤ)}
          exact Set.mem_setOf_eq.mpr hxval
        exact hxNot hxB0
      have hvalb_lt : Valued.v b < Valued.v x := lt_of_le_of_lt hbval (lt_of_not_ge hxvalnot)
      have hvalSumLe : Valued.v (b + x) ≤ Valued.v x := by
        calc
          Valued.v (b + x) ≤ max (Valued.v b) (Valued.v x) := Valued.v.map_add_le_max' b x
          _ = Valued.v x := max_eq_right (le_of_lt hvalb_lt)
      have hvalXLe : Valued.v x ≤ Valued.v (b + x) := by
        by_contra hnot
        have hlt : Valued.v (b + x) < Valued.v x := lt_of_not_ge hnot
        have htriangle : Valued.v x ≤ max (Valued.v (b + x)) (Valued.v b) := by
          calc
            Valued.v x = Valued.v ((b + x) + (-b)) := by congr 1 <;> abel
            _ ≤ max (Valued.v (b + x)) (Valued.v (-b)) := Valued.v.map_add_le_max' _ _
            _ = max (Valued.v (b + x)) (Valued.v b) := by rw [Valuation.map_neg]
        exact (not_lt_of_ge htriangle) (max_lt hlt hvalb_lt)
      have hnormSum : ‖b + x‖ = ‖x‖ := by
        apply le_antisymm
        · exact Valued.toNormedField.norm_le_iff.mpr hvalSumLe
        · exact Valued.toNormedField.norm_le_iff.mpr hvalXLe
      let X : Kˣ := Units.mk0 x hx0
      let X' : Kˣ := Units.mk0 (b + x) hx'0
      let u : Kˣ := X' * X⁻¹
      have hXnorm : ‖(X' : K)‖ = ‖(X : K)‖ := by
        change ‖b + x‖ = ‖x‖
        exact hnormSum
      have hUcast : (u : K) = (X' : K) * ((X⁻¹ : Kˣ) : K) := rfl
      have huabs : absFin v u = 1 := by
        rw [absFin_eq_norm, hUcast, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hXnorm]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr X.ne_zero)
      have hUval : (u : K) = 1 + b * x⁻¹ := by
        dsimp [u, X, X']
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp [hx0]
        ring
      have hbInvM : b * x⁻¹ ∈ ball v (M : ℤ) := by
        have hmul := localIntAux_jacquet_ball_mul hb' hxInvN0
        have hrad : -((d + 1 : ℕ) : ℤ) + (N0 : ℤ) = (M : ℤ) := by
          dsimp [N0]
          push_cast
          ring
        rw [hrad] at hmul
        exact hmul
      have huNear : (u : K) - 1 ∈ ball v (m6 : ℤ) := by
        have hdiff : (u : K) - 1 = b * x⁻¹ := by rw [hUval]; ring
        rw [hdiff]
        exact localIntAux_ballNat_mono hm6M hbInvM
      obtain ⟨a, ha⟩ := hsix u huNear
      have hX'Eq : X' = u * X := by
        dsimp [u]
        group
      let Y : Kˣ := -(X⁻¹ * X⁻¹)
      let Y' : Kˣ := -((X'⁻¹) * (X'⁻¹))
      have hYrel : Y' = Y * ((u ^ 2)⁻¹) := by
        apply Units.ext
        change -(((X'⁻¹ : Kˣ) : K) * ((X'⁻¹ : Kˣ) : K)) =
          -(((X⁻¹ : Kˣ) : K) * ((X⁻¹ : Kˣ) : K)) * (((u ^ 2)⁻¹ : Kˣ) : K)
        rw [hX'Eq]
        simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
        field_simp
      have huNorm : ‖(u : K)‖ = 1 := by
        calc
          ‖(u : K)‖ = absFin v u := (absFin_eq_norm v _).symm
          _ = 1 := huabs
      have hu2abs : absFin v (((u ^ 2)⁻¹ : Kˣ) : K) = 1 := by
        calc
          absFin v (((u ^ 2)⁻¹ : Kˣ) : K) = ‖(((u ^ 2)⁻¹ : Kˣ) : K)‖ := absFin_eq_norm v _
          _ = ‖((u ^ 2 : Kˣ) : K)‖⁻¹ := by simp [norm_inv]
          _ = (‖(u : K)‖ ^ 2)⁻¹ := by simp [norm_pow]
          _ = 1 := by rw [huNorm]; norm_num
      have hYabs : absFin v Y' = absFin v Y := by
        rw [absFin_eq_norm, absFin_eq_norm]
        simp [Y, Y', norm_neg, norm_mul, norm_inv, Units.val_neg, Units.val_mul,
          Units.val_inv_eq_inv_val, hXnorm]
      have huInvSix : ∃ c : Kˣ, ((u ^ 2)⁻¹ : Kˣ) = c ^ 6 := by
        refine ⟨(a⁻¹) ^ 2, ?_⟩
        rw [ha]
        group
      have hHilbOpp : H.hilb v ((u ^ 2)⁻¹) Y = 1 :=
        H.sixth_power v ((u ^ 2)⁻¹) Y huInvSix
      have hHilb : H.hilb v Y ((u ^ 2)⁻¹) = 1 := by
        have hskew := H.skew v Y ((u ^ 2)⁻¹)
        rw [hHilbOpp] at hskew
        simpa using hskew
      have huInvCube : (u ^ 2)⁻¹ = ((a⁻¹) ^ 4) ^ 3 := by
        rw [ha]
        group
      have hσCube : T.σa ((u ^ 2)⁻¹) = LinearMap.id := by
        rw [huInvCube]
        exact T.σa_cube ((a⁻¹) ^ 4)
      have hσ : T.σa (Y * ((u ^ 2)⁻¹)) = T.σa Y := by
        have hmul := T.σa_mul Y ((u ^ 2)⁻¹)
        rw [hσCube, hHilb] at hmul
        simpa [muThree] using hmul.symm
      have hformX := localIntAux_jacquet_section_w_n_formula L T s f hf mf hmf hK x hx0 hxInvM
      have hformX' := localIntAux_jacquet_section_w_n_formula L T s f hf mf hmf hK (b + x) hx'0 hx'InvM
      have hformXeq :
          f (L.w * L.n (Multiplicative.ofAdd x)) =
            ((absFin v Y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa Y (f 1) := by
        simpa [X, Y] using hformX
      have hformX'eq :
          f (L.w * L.n (Multiplicative.ofAdd (b + x))) =
            ((absFin v Y' : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa Y' (f 1) := by
        simpa [X', Y'] using hformX'
      calc
        f (L.w * L.n (Multiplicative.ofAdd (b + x))) =
            ((absFin v Y' : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa Y' (f 1) := hformX'eq
        _ = ((absFin v Y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa Y (f 1) := by
          rw [hYabs, hYrel, hσ]
        _ = f (L.w * L.n (Multiplicative.ofAdd x)) := hformXeq.symm
    have hphase (x : K) : A.ψ v (-(b + x)) = A.ψ v (-b) * A.ψ v (-x) := by
      have harg : -(b + x) = -b + -x := by abel
      rw [harg, AddChar.map_add_eq_mul]
    have hpoint (x : K) (hxS : x ∈ S) :
        kfun (b + x) = A.ψ v (-b) • kfun x := by
      dsimp [kfun]
      rw [hphase x, ← ofAdd_add, hsectionAdd x hxS]
      simp [smul_smul]
    have hfix : I = A.ψ v (-b) • I := by
      dsimp [I]
      calc
        ∫ x in S, kfun x ∂μ.μ = ∫ x in S, kfun (b + x) ∂μ.μ :=
          (localIntAux_jacquet_integral_comp_addLeft_set μ b S hSmeas hpreS kfun).symm
        _ = ∫ x in S, A.ψ v (-b) • kfun x ∂μ.μ := by
          apply setIntegral_congr_fun hSmeas
          intro x hxS
          exact hpoint x hxS
        _ = A.ψ v (-b) • ∫ x in S, kfun x ∂μ.μ := by rw [integral_smul]
    have hmul : (1 - A.ψ v (-b)) • I = 0 := by
      calc
        (1 - A.ψ v (-b)) • I = I - A.ψ v (-b) • I := by rw [sub_smul, one_smul]
        _ = 0 := by rw [← hfix]; simp
    have hcoef : 1 - A.ψ v (-b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hψneg)
    have hI : I = 0 := (smul_eq_zero.mp hmul).resolve_left hcoef
    simpa [I, S, BN] using hI
  have htrunc (N : ℕ) (hN : N0 ≤ N) :
      jacquetTrunc L A μ N f = jacquetTrunc L A μ N0 f := by
    let BN : Set K := ball v (-(N : ℤ))
    have hsubset : B0 ⊆ BN := by
      dsimp [B0, BN]
      exact localIntAux_ballNeg_nat_mono hN
    have hdiff : ∫ x in BN, kfun x ∂μ.μ = ∫ x in B0, kfun x ∂μ.μ := by
      have htail := hAnnulusZero N hN
      have hset := setIntegral_sdiff hB0meas (hBigInt N) hsubset
      rw [hset] at htail
      exact sub_eq_zero.mp htail
    unfold jacquetTrunc
    change ∫ x in BN, kfun x ∂μ.μ = ∫ x in B0, kfun x ∂μ.μ
    exact hdiff
  have hev :
      (fun N : ℕ => jacquetTrunc L A μ N f) =ᶠ[atTop]
        fun _ => jacquetTrunc L A μ N0 f := by
    filter_upwards [eventually_atTop.2 ⟨N0, fun N hN => hN⟩] with N hN
    exact htrunc N hN
  have hlim : Tendsto (fun N : ℕ => jacquetTrunc L A μ N f) atTop
      (𝓝 (jacquetTrunc L A μ N0 f)) := tendsto_const_nhds.congr' hev.symm
  refine ⟨N0, ?_⟩
  intro N hN
  calc
    jacquetTrunc L A μ N f = jacquetTrunc L A μ N0 f := htrunc N hN
    _ = jacquet L A μ f := by
      change jacquetTrunc L A μ N0 f =
        limUnder atTop (fun N : ℕ => jacquetTrunc L A μ N f)
      exact hlim.limUnder_eq.symm

end LocalInt

end ArtinPrimitiveRoots.A1.Theta
