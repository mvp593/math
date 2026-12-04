import ArtinPrimitiveRoots.Theta.LocalIntFin06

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

theorem localIntAux_ballNat_add (N : ℕ) {x y : v.adicCompletion F}
    (hx : x ∈ ball v (N : ℤ)) (hy : y ∈ ball v (N : ℤ)) :
    x + y ∈ ball v (N : ℤ) := by
  simp only [ball] at hx hy ⊢
  exact (Valued.v.map_add_le_max' x y).trans (max_le hx hy)

theorem localIntAux_ballNat_neg (N : ℕ) {x : v.adicCompletion F}
    (hx : x ∈ ball v (N : ℤ)) : -x ∈ ball v (N : ℤ) := by
  simp only [ball] at hx ⊢
  change Valued.v x ≤ WithZero.exp (-(N : ℤ)) at hx
  change Valued.v (-x) ≤ WithZero.exp (-(N : ℤ))
  rw [Valuation.map_neg]
  exact hx

theorem localIntAux_ballNat_mono {N M : ℕ} (hNM : N ≤ M) :
    ball v (M : ℤ) ⊆ ball v (N : ℤ) := by
  intro x hx
  simp only [ball] at hx ⊢
  change Valued.v x ≤ WithZero.exp (-(M : ℤ)) at hx
  change Valued.v x ≤ WithZero.exp (-(N : ℤ))
  exact hx.trans (WithZero.exp_le_exp.mpr (by omega))

theorem localIntAux_ballNat_coset_eq (N : ℕ) (a b x : v.adicCompletion F)
    (hxa : x - a ∈ ball v (N : ℤ)) (hxb : x - b ∈ ball v (N : ℤ)) :
    {z | z - a ∈ ball v (N : ℤ)} = {z | z - b ∈ ball v (N : ℤ)} := by
  have hab : a - b ∈ ball v (N : ℤ) := by
    have heq : a - b = -(x - a) + (x - b) := by abel
    rw [heq]
    exact localIntAux_ballNat_add N (localIntAux_ballNat_neg N hxa) hxb
  have hba : b - a ∈ ball v (N : ℤ) := by
    convert localIntAux_ballNat_neg N hab using 1 <;> abel
  ext z
  constructor
  · intro hza
    have hz : z - b = (z - a) + (a - b) := by abel
    change z - b ∈ ball v (N : ℤ)
    rw [hz]
    exact localIntAux_ballNat_add N hza hab
  · intro hzb
    have hz : z - a = (z - b) + (b - a) := by abel
    change z - a ∈ ball v (N : ℤ)
    rw [hz]
    exact localIntAux_ballNat_add N hzb hba

theorem localIntAux_exists_uniform_ball_translation (U : Set (v.adicCompletion F))
    (hUc : IsCompact U) (hUo : IsOpen U) :
    ∃ N : ℕ, ∀ x ∈ U, ∀ z ∈ ball v (N : ℤ), x + z ∈ U := by
  classical
  let Usub := {x : v.adicCompletion F // x ∈ U}
  choose n hn using fun x : Usub => localIntAux_exists_ballTranslate_subset hUo x.property
  let W : Usub → Set (v.adicCompletion F) := fun x =>
    {z | z - (x : v.adicCompletion F) ∈ ball v (n x : ℤ)}
  have hWo (x : Usub) : IsOpen (W x) := by
    dsimp [W]
    exact (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage
      (continuous_id.sub continuous_const)
  have hcover : U ⊆ ⋃ x : Usub, W x := by
    intro x hx
    apply Set.mem_iUnion.2
    refine ⟨⟨x, hx⟩, ?_⟩
    simp [W, ball]
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover W hWo hcover
  let N := t.sup n
  refine ⟨N, ?_⟩
  intro x hx z hz
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨a, ha, hxa⟩
  have hna : n a ≤ N := by simpa [N] using Finset.le_sup (f := n) ha
  have hz' : z ∈ ball v (n a : ℤ) := localIntAux_ballNat_mono hna hz
  have hxa' : x - (a : v.adicCompletion F) ∈ ball v (n a : ℤ) := hxa
  have hsum : (x + z) - (a : v.adicCompletion F) ∈ ball v (n a : ℤ) := by
    have heq : (x + z) - (a : v.adicCompletion F) =
        (x - (a : v.adicCompletion F)) + z := by abel
    rw [heq]
    exact localIntAux_ballNat_add (n a) hxa' hz'
  exact hn a hsum

theorem localIntAux_exists_finite_coset_cover (U : Set (v.adicCompletion F))
    (hUc : IsCompact U) (hUo : IsOpen U) :
    ∃ (N : ℕ) (C : Finset (Set (v.adicCompletion F))),
      (∀ S ∈ C, ∃ a ∈ U, S = {z | z - a ∈ ball v (N : ℤ)}) ∧
      U = ⋃ S ∈ C, S := by
  classical
  obtain ⟨N, htrans⟩ := localIntAux_exists_uniform_ball_translation U hUc hUo
  let Usub := {x : v.adicCompletion F // x ∈ U}
  let W : Usub → Set (v.adicCompletion F) := fun a =>
    {z | z - (a : v.adicCompletion F) ∈ ball v (N : ℤ)}
  have hWo (a : Usub) : IsOpen (W a) := by
    dsimp [W]
    exact (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage
      (continuous_id.sub continuous_const)
  have hcover : U ⊆ ⋃ a : Usub, W a := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, by simp [W, ball]⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover W hWo hcover
  let C := t.image W
  have hrep (S : Set (v.adicCompletion F)) (hS : S ∈ C) :
      ∃ a ∈ U, S = {z | z - a ∈ ball v (N : ℤ)} := by
    rcases Finset.mem_image.mp hS with ⟨a, ha, hEq⟩
    exact ⟨a, a.property, by simpa [W] using hEq.symm⟩
  have hsubset (a : Usub) : W a ⊆ U := by
    intro z hz
    have hzU := htrans a.1 a.property (z - a.1) hz
    simpa using hzU
  refine ⟨N, C, hrep, ?_⟩
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion₂.mp (ht hz) with ⟨a, ha, hza⟩
    exact Set.mem_iUnion₂.mpr ⟨W a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, hza⟩
  · intro hz
    rcases Set.mem_iUnion₂.mp hz with ⟨S, hS, hzS⟩
    rcases Finset.mem_image.mp hS with ⟨a, ha, hEq⟩
    rw [← hEq] at hzS
    exact hsubset a hzS

theorem localIntAux_addChar_locallyConstant (A : AddCharData F) :
    IsLocallyConstant (A.ψ v) := by
  obtain ⟨d, hψ, -⟩ := psi_conductor A v
  have hballOpen : IsOpen (ball v (-(d : ℤ))) :=
    v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  apply (IsLocallyConstant.iff_exists_open (A.ψ v)).mpr
  intro x
  let U := (fun x' : v.adicCompletion F => x' - x) ⁻¹' ball v (-(d : ℤ))
  have hU : IsOpen U := by
    dsimp [U]
    exact hballOpen.preimage (continuous_id.sub continuous_const)
  have hxU : x ∈ U := by
    dsimp [U]
    change x - x ∈ ball v (-(d : ℤ))
    simp only [ball, Int.neg_neg]
    simp
  refine ⟨U, hU, hxU, ?_⟩
  intro x' hx'
  have hdiff : x' - x ∈ ball v (-(d : ℤ)) := by simpa [U] using hx'
  let z := x' - x
  have hz : z ∈ ball v (-(d : ℤ)) := by simpa [z] using hdiff
  have hxEq : x' = x + z := by dsimp [z]; abel
  calc
    A.ψ v x' = A.ψ v (x + z) := by rw [hxEq]
    _ = A.ψ v x * A.ψ v z := AddChar.map_add_eq_mul (A.ψ v) x z
    _ = A.ψ v x := by rw [hψ z hz, mul_one]

theorem localIntAux_fourierKernel_locallyConstant (T : TorusRep D H v) (A : AddCharData F)
    (φ : v.adicCompletion F → T.V)
    (hφ : IsLocallyConstant φ) (y : (v.adicCompletion F)ˣ) :
    IsLocallyConstant (fun x => A.ψ v (-x) • φ (x * (y⁻¹ : v.adicCompletion F))) := by
  have hψneg : IsLocallyConstant (fun x : v.adicCompletion F => A.ψ v (-x)) :=
    (localIntAux_addChar_locallyConstant A).comp_continuous continuous_neg
  have hmul : Continuous (fun x : v.adicCompletion F => x * (y⁻¹ : v.adicCompletion F)) :=
    continuous_id.mul continuous_const
  have hφcomp : IsLocallyConstant (fun x : v.adicCompletion F =>
      φ (x * (y⁻¹ : v.adicCompletion F))) := hφ.comp_continuous hmul
  exact hψneg.comp₂ hφcomp (fun a b => a • b)

theorem localIntAux_fourierKernel_hasCompactSupport (T : TorusRep D H v) (A : AddCharData F)
    (φ : v.adicCompletion F → T.V)
    (hc : HasCompactSupport φ) (y : (v.adicCompletion F)ˣ) :
    HasCompactSupport (fun x => A.ψ v (-x) • φ (x * (y⁻¹ : v.adicCompletion F))) := by
  let c : v.adicCompletion F := (y⁻¹ : (v.adicCompletion F)ˣ)
  have hccomp : HasCompactSupport (fun x : v.adicCompletion F => φ (c • x)) :=
    hc.comp_smul (c := c) (by simp [c])
  have heq : (fun x : v.adicCompletion F => φ (x * (y⁻¹ : v.adicCompletion F))) =
      fun x => φ (c • x) := by
    funext x
    simp [c, smul_eq_mul, mul_comm]
  change IsCompact (tsupport (fun x : v.adicCompletion F =>
    A.ψ v (-x) • φ (x * (y⁻¹ : v.adicCompletion F))))
  rw [show (fun x : v.adicCompletion F => A.ψ v (-x) • φ (x * (y⁻¹ : v.adicCompletion F))) =
      fun x => A.ψ v (-x) • φ (c • x) by
        funext x
        exact congrArg (fun z => A.ψ v (-x) • z) (congrFun heq x)]
  exact HasCompactSupport.smul_left hccomp


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
