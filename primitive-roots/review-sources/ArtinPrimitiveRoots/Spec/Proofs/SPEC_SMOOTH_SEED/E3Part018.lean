import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part017

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_seedBalancedHeightBounds (A B : ℝ) (hA : 0 < A)
    (y : InfinitePlace F → ℝ) (hbal : IsBalancedHeights F (2 * B) y)
    (hlo : A ≤ ∏ w : InfinitePlace F, y w)
    (hhi : (∏ w : InfinitePlace F, y w) ≤ 2 * A) :
    ∀ w, Real.exp (Real.log A / (placeCount F) - 2 * B) ≤ y w ∧
      y w ≤ Real.exp (Real.log (2 * A) / (placeCount F) + 2 * B) := by
  have hn : 0 < (placeCount F : ℝ) := by
    dsimp [placeCount]
    exact_mod_cast (Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty (InfinitePlace F)))
  have hprod : 0 < ∏ w : InfinitePlace F, y w := by
    apply Finset.prod_pos
    intro w hw
    exact hbal.1 w
  have hlogProd :
      (∑ w : InfinitePlace F, Real.log (y w)) =
        Real.log (∏ w : InfinitePlace F, y w) := by
    symm
    apply Real.log_prod
    intro w hw
    exact (hbal.1 w).ne'
  have hmean : (placeCount F : ℝ)⁻¹ *
      ∑ w : InfinitePlace F, Real.log (y w) =
        Real.log (∏ w : InfinitePlace F, y w) / (placeCount F : ℝ) := by
    rw [hlogProd]
    field_simp [ne_of_gt hn]
  have hloglo : Real.log A ≤ Real.log (∏ w : InfinitePlace F, y w) :=
    Real.log_le_log hA hlo
  have hloghi : Real.log (∏ w : InfinitePlace F, y w) ≤ Real.log (2 * A) :=
    Real.log_le_log (by positivity) hhi
  have hmeanlo : Real.log A / (placeCount F : ℝ) ≤
      (placeCount F : ℝ)⁻¹ * ∑ w : InfinitePlace F, Real.log (y w) := by
    rw [hmean]
    exact div_le_div_of_nonneg_right hloglo hn.le
  have hmeanhi : (placeCount F : ℝ)⁻¹ *
      ∑ w : InfinitePlace F, Real.log (y w) ≤
        Real.log (2 * A) / (placeCount F : ℝ) := by
    rw [hmean]
    exact div_le_div_of_nonneg_right hloghi hn.le
  intro w
  have hleft := (abs_le.mp (hbal.2 w)).1
  have hright := (abs_le.mp (hbal.2 w)).2
  have hmeanlo' : Real.log A / (Fintype.card (InfinitePlace F) : ℝ) ≤
      (Fintype.card (InfinitePlace F) : ℝ)⁻¹ *
        ∑ w : InfinitePlace F, Real.log (y w) := by
    simpa [placeCount] using hmeanlo
  have hmeanhi' : (Fintype.card (InfinitePlace F) : ℝ)⁻¹ *
      ∑ w : InfinitePlace F, Real.log (y w) ≤
        Real.log (2 * A) / (Fintype.card (InfinitePlace F) : ℝ) := by
    simpa [placeCount] using hmeanhi
  have hylo : Real.log A / (placeCount F : ℝ) - 2 * B ≤ Real.log (y w) := by
    simpa [placeCount] using (show Real.log A / (Fintype.card (InfinitePlace F) : ℝ) - 2 * B ≤
      Real.log (y w) by linarith [hleft, hmeanlo'])
  have hyhi : Real.log (y w) ≤
      Real.log (2 * A) / (placeCount F : ℝ) + 2 * B := by
    simpa [placeCount] using (show Real.log (y w) ≤
      Real.log (2 * A) / (Fintype.card (InfinitePlace F) : ℝ) + 2 * B by
        linarith [hright, hmeanhi'])
  constructor
  · rw [← Real.exp_log (hbal.1 w)]
    exact Real.exp_le_exp.mpr hylo
  · rw [← Real.exp_log (hbal.1 w)]
    exact Real.exp_le_exp.mpr hyhi

theorem seedAux_seedCompactCuspBand
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hPbounded : Bornology.IsBounded P)
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K : Set (X F), IsCompact K ∧
      ∀ x y, x ∈ closure P →
        IsBalancedHeights F (2 * B) y →
        A ≤ ∏ w : InfinitePlace F, y w →
        (∏ w : InfinitePlace F, y w) ≤ 2 * A →
        σ • ptX' F x y ∈ K := by
  classical
  let Xbar : Set (InfinitePlace F → ℂ) := closure P
  have hXbar : IsCompact Xbar := by
    exact hPbounded.isCompact_closure
  let lo : ℝ := Real.exp (Real.log A / (placeCount F) - 2 * B)
  let hi : ℝ := Real.exp (Real.log (2 * A) / (placeCount F) + 2 * B)
  have hlo : 0 < lo := by dsimp [lo]; exact Real.exp_pos _
  have hhi : 0 < hi := by dsimp [hi]; exact Real.exp_pos _
  let Ybox : Set (InfinitePlace F → ℝ) := {y | ∀ w, y w ∈ Set.Icc lo hi}
  have hYbox : IsCompact Ybox :=
    isCompact_pi_infinite (fun _ : InfinitePlace F => isCompact_Icc)
  let Base : Set ((InfinitePlace F → ℂ) × (InfinitePlace F → ℝ)) := Xbar ×ˢ Ybox
  have hBase : IsCompact Base := hXbar.prod hYbox
  let toCoord : (InfinitePlace F → ℂ) × (InfinitePlace F → ℝ) → Coord F :=
    fun v w => (v.1 w, v.2 w)
  have htoCoord : Continuous toCoord := by
    apply continuous_pi
    intro w
    fun_prop
  let C : Set (Coord F) := toCoord '' Base
  have hC : IsCompact C := hBase.image htoCoord
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩
  obtain ⟨e, he, hesym⟩ := hex
  let posCoord : C → seedAux_PosCoord (F := F) := fun p => ⟨p.1, by
    rcases p.2 with ⟨v, hvBase, hv⟩
    have hvY : v.2 ∈ Ybox := (Set.mem_prod.mp hvBase).2
    intro w
    have hy := hvY w
    have hcoord : (toCoord v w).2 = (p.1 w).2 := congrArg (fun q : Coord F => (q w).2) hv
    rw [← hcoord]
    exact lt_of_lt_of_le hlo (by simpa [toCoord] using (Set.mem_Icc.mp hy).1)⟩
  have hposCoord : Continuous posCoord :=
    Continuous.subtype_mk continuous_subtype_val (fun p => by
      rcases p.2 with ⟨v, hvBase, hv⟩
      have hvY : v.2 ∈ Ybox := (Set.mem_prod.mp hvBase).2
      intro w
      have hy := hvY w
      have hcoord : (toCoord v w).2 = (p.1 w).2 := congrArg (fun q : Coord F => (q w).2) hv
      rw [← hcoord]
      exact lt_of_lt_of_le hlo (by simpa [toCoord] using (Set.mem_Icc.mp hy).1))
  have hpt : Continuous (fun p : C => ptX F p.1) := by
    exact e.continuous.comp hposCoord |>.congr fun p => by
      simpa [posCoord] using he (posCoord p)
  have hact : Continuous (fun z : X F => σ • z) := by
    obtain ⟨eAct, hAct, _⟩ := (G2_x_action (F := F)).2.2.2.1 (toInf F σ)
    have heq : (fun z : X F => σ • z) = eAct := by
      funext z
      calc
        σ • z = actAtPlaces F (toInf F σ) z := rfl
        _ = eAct z := (hAct z).symm
    rw [heq]
    exact eAct.continuous
  let K : Set (X F) := Set.range (fun p : C => σ • ptX F p.1)
  have hK : IsCompact K := by
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    change IsCompact (Set.range (fun p : C => σ • ptX F p.1))
    exact isCompact_range (hact.comp hpt)
  refine ⟨K, hK, ?_⟩
  intro x y hx hbal hloBand hhiBand
  have hbounds := seedAux_seedBalancedHeightBounds A B hA y hbal hloBand hhiBand
  have hxbar : x ∈ Xbar := by simpa [Xbar] using hx
  have hybox : y ∈ Ybox := by
    intro w
    exact Set.mem_Icc.mpr (hbounds w)
  let v : (InfinitePlace F → ℂ) × (InfinitePlace F → ℝ) := (x, y)
  have hvBase : v ∈ Base := Set.mem_prod.mpr ⟨hxbar, hybox⟩
  refine ⟨⟨toCoord v, ⟨v, hvBase, rfl⟩⟩, ?_⟩
  change σ • ptX F (toCoord v) = σ • ptX' F x y
  apply congrArg (fun z => σ • z)
  funext w
  rfl

theorem seedNormHeight_ptX' (x : InfinitePlace F → ℂ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    normHeight F (ptX' F x y) = ∏ w : InfinitePlace F, y w := by
  unfold normHeight
  apply Finset.prod_congr rfl
  intro w hw
  exact (G1_h3_basics (F := F)).1 (x w) (y w) (hy w)

theorem seedAux_seedCuspBandReduction
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) :
    ∃ K : Set (X F), IsCompact K ∧ ∀ z : X F,
      A ≤ normHeight F (σ⁻¹ • z) → normHeight F (σ⁻¹ • z) ≤ 2 * A →
        ∃ γ : Γ, (γ : SL(2,𝓞 F)) • z ∈ K := by
  classical
  letI : (cuspUnits F Γ σ).FiniteIndex := cuspUnits_finiteIndex Γ σ
  obtain ⟨B, hB, hbalance⟩ := R4_unit_balance (cuspUnits F Γ σ)
  obtain ⟨P, hPfd, hPbounded, hPmeas, hPcover⟩ :=
    seedAux_seedCuspTranslationDomain Γ σ ((R1_cusp_lattice Γ σ).2.2.2.1.1)
  obtain ⟨K, hK, hKband⟩ := seedAux_seedCompactCuspBand Γ σ P hPbounded A B hA hB
  refine ⟨K, hK, ?_⟩
  intro z hlo hhi
  let z0 : X F := σ⁻¹ • z
  let p0 : Coord F := coordsX F z0
  let x : InfinitePlace F → ℂ := fun w => (p0 w).1
  let y : InfinitePlace F → ℝ := fun w => (p0 w).2
  have hy : ∀ w, 0 < y w := by
    intro w
    change 0 < height (z0 w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z0 w)
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, _⟩
  have hrec0 : ptX' F x y = z0 := by
    calc
      ptX' F x y = ptX F p0 := rfl
      _ = z0 := hptCoord z0
  have hnorm0 : normHeight F (ptX' F x y) = ∏ w : InfinitePlace F, y w := by
    exact seedNormHeight_ptX' x y hy
  have hheight0 : normHeight F (σ⁻¹ • z) = ∏ w : InfinitePlace F, y w := by
    rw [show σ⁻¹ • z = z0 by rfl, ← hrec0]
    exact hnorm0
  have hloBand : A ≤ ∏ w : InfinitePlace F, y w := by simpa [hheight0] using hlo
  have hhiBand : (∏ w : InfinitePlace F, y w) ≤ 2 * A := by simpa [hheight0] using hhi
  have hstart : z = σ • ptX' F x y := by
    calc
      z = σ • (σ⁻¹ • z) := by simp
      _ = σ • z0 := by rw [show σ⁻¹ • z = z0 from rfl]
      _ = σ • ptX' F x y := congrArg (fun q : X F => σ • q) hrec0.symm
  obtain ⟨ε, hε, hεbalance⟩ := hbalance (fun w => Real.sqrt (y w))
    (fun w => Real.sqrt_pos.mpr (hy w))
  have hyUpos : ∀ w, 0 < unitHeightAction F ε y w :=
    (seedAux_seedUnitAction_balanced ε y hy B hεbalance).1
  have hbalU : IsBalancedHeights F (2 * B) (unitHeightAction F ε y) :=
    seedAux_seedUnitAction_balanced ε y hy B hεbalance
  have hprodU := seedAux_seedUnitHeightAction_product ε y
  obtain ⟨μU, γU, hformU⟩ := (cuspUnits_mem_iff Γ σ ε).mp hε
  let xU : InfinitePlace F → ℂ := fun w =>
    (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μU
  let yU : InfinitePlace F → ℝ := unitHeightAction F ε y
  have hmoveU : (γU : SL(2,𝓞 F)) • z = σ • ptX' F xU yU := by
    rw [hstart]
    change (γU : SL(2,𝓞 F)) • (σ • ptX' F x y) =
      σ • ptX' F
        (fun w => (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
          w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μU)
        (fun w => Complex.normSq (w.embedding
          (algebraMap (𝓞 F) F (ε : 𝓞 F))) * y w)
    exact cusp_conjugate_affine_action
      (γU : SL(2,𝓞 F)) σ ε μU hformU x y hy
  have hloU : A ≤ ∏ w : InfinitePlace F, yU w := by
    rw [hprodU]
    exact hloBand
  have hhiU : (∏ w : InfinitePlace F, yU w) ≤ 2 * A := by
    rw [hprodU]
    exact hhiBand
  obtain ⟨t, ht, htrans⟩ := hPcover xU
  rcases AddSubgroup.mem_map.mp ht with ⟨μT, hμT, htEq⟩
  obtain ⟨γT, hfieldT⟩ := (cuspLattice_mem_iff Γ σ μT).mp hμT
  have hconjT : σ⁻¹ * toSLF F (γT : SL(2,𝓞 F)) * σ =
      upperHom F (Multiplicative.ofAdd μT) := by
    calc
      σ⁻¹ * toSLF F (γT : SL(2,𝓞 F)) * σ =
          σ⁻¹ * (σ * upperHom F (Multiplicative.ofAdd μT) * σ⁻¹) * σ := by rw [← hfieldT]
      _ = upperHom F (Multiplicative.ofAdd μT) := by group
  have hupper : upperHom F (Multiplicative.ofAdd μT) = cuspUnitMatrix F 1 μT := by
    have hsc : signedCuspTranslationMatrix F 1 μT (by simp) = cuspUnitMatrix F 1 μT := by
      apply Subtype.ext
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [signedCuspTranslationMatrix, cuspUnitMatrix]
    exact (signedTranslationMatrix_one_eq_upperHom μT).symm.trans hsc
  have hformT : σ⁻¹ * toSLF F (γT : SL(2,𝓞 F)) * σ = cuspUnitMatrix F 1 μT :=
    hconjT.trans hupper
  let xFinal : InfinitePlace F → ℂ := fun w => xU w + w.embedding μT
  have hxFinal : xFinal ∈ closure P := by
    have hxt : xU + t ∈ P := by
      have hcomm : xU + t = t + xU := by
        ext w
        exact add_comm _ _
      rw [hcomm]
      exact htrans
    have heq : xFinal = xU + t := by
      funext w
      dsimp [xFinal]
      have hcomponent := congrArg (fun f : InfinitePlace F → ℂ => xU w + f w) htEq
      simpa [infEmb] using hcomponent
    rw [heq]
    exact subset_closure hxt
  have hmoveT : (γT : SL(2,𝓞 F)) • (σ • ptX' F xU yU) =
      σ • ptX' F xFinal yU := by
    have h := cusp_conjugate_affine_action (γT : SL(2,𝓞 F)) σ 1 μT hformT
      xU yU hyUpos
    simpa [xFinal] using h
  have hfinal : ((γT * γU : Γ) : SL(2,𝓞 F)) • z =
      σ • ptX' F xFinal yU := by
    calc
      ((γT * γU : Γ) : SL(2,𝓞 F)) • z =
          (γT : SL(2,𝓞 F)) • ((γU : SL(2,𝓞 F)) • z) := by
            simp [Subgroup.coe_mul, mul_smul]
      _ = (γT : SL(2,𝓞 F)) • (σ • ptX' F xU yU) := by rw [hmoveU]
      _ = σ • ptX' F xFinal yU := hmoveT
  have hcompact := hKband xFinal yU hxFinal hbalU hloU hhiU
  refine ⟨γT * γU, ?_⟩
  rw [hfinal]
  exact hcompact



end ArtinPrimitiveRoots.Proofs.spec_seed_p
