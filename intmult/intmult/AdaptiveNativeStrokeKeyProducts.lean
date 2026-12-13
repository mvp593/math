/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.NearSquareRoot.InterchangeFarOuter
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Sigma

/-! # Polynomial Cartesian products of coded lists, and the dependent
enumeration of `Σ a, B a × C a` (chapters 03–04)

* `productLists_poly`: for coded `X Y` (with defaults, used only as junk
  arguments to `Poly.push`), `List.product` in `List.product` order is
  `Poly`, assembled from `Poly.push` (map with common data), `Poly.maps`
  and `Easy.flatten` — the tally primitives of `AdaptiveNativePolyMul` /
  `AdaptiveNativePriceStep` (`Poly`, `Codec` instances) supply the notion
  of `Poly` used throughout.  No parameters are specialised.
* `sigma_product_enum_perm`: for finite `A` and dependent finite `B, C`,
  the flatMap of per-`a` products of enumerations of `B a` and `C a`
  permutes `Finset.univ.toList` of `Σ a, B a × C a`, given enumerations
  of `A`, of each `B a`, and of each `C a`.  Instantiated at
  `OuterRectangles.Key` in `outerKey_enum_perm`.

No downstream imports, no `sorry`/`admit`/extra axioms. -/
namespace AdaptiveTape.StrokeMinor.KeyProducts

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot

variable {X Y : Type} [Codec X] [Codec Y] [Inhabited X] [Inhabited Y]

/-- The row map `a ↦ ys.map (Prod.mk a)`, as `Poly.push` of `Prod.mk`
precomposed with swap. -/
theorem rowMap_poly : Poly (fun p : List Y × X => p.1.map (Prod.mk p.2)) := by
  have hpush : Poly (polyPush (fun p : X × Y => (p.1, p.2))) :=
    Poly.push (default : X) (default : Y)
      (show Code.Poly (fun p : X × Y => (p.1, p.2)) from by fun_prop)
  have hswap : Poly (fun p : List Y × X => (p.2, p.1) : List Y × X → X × List Y) := by fun_prop
  exact hswap.compose hpush

/-- **Cartesian product is `Poly`**: mapping each `a : X` to its row
`q.2.map (Prod.mk a)` (a `Poly.push`) over the first list, in
`List.product` order, then flattening. -/
theorem productLists_poly :
    Poly (fun q : List X × List Y => q.1.product q.2) := by
  have hpush : Poly (polyPush (fun p : List Y × X => p.1.map (Prod.mk p.2))) :=
    Poly.push ([] : List Y) (default : X) rowMap_poly
  have hswap : Poly (fun q : List X × List Y => (q.2, q.1) : List X × List Y → List Y × List X) := by
    fun_prop
  have hmap : Poly (fun q : List X × List Y => q.1.map (fun a => q.2.map (Prod.mk a))) := by
    have h := hswap.compose hpush
    simpa [polyPush] using h
  have hflat : Poly (fun q : List X × List Y =>
      (q.1.map (fun a => q.2.map (Prod.mk a))).flatten) :=
    hmap.compose Easy.flatten.poly
  have heq : (fun q : List X × List Y => q.1.product q.2) =
      (fun q : List X × List Y => (q.1.map (fun a => q.2.map (Prod.mk a))).flatten) := by
    funext ⟨l₁, l₂⟩
    unfold List.product
    induction l₁ with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [heq]
  exact hflat

/-- Length of the Cartesian product list. -/
theorem productLists_length (l₁ : List X) (l₂ : List Y) :
    (l₁.product l₂).length = l₁.length * l₂.length :=
  List.length_product l₁ l₂

/-- Membership in the Cartesian product list. -/
theorem mem_productLists {l₁ : List X} {l₂ : List Y} {a : X} {b : Y} :
    (a, b) ∈ l₁.product l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ :=
  List.mem_product

/-- Nodup of the Cartesian product list. -/
theorem nodup_productLists {l₁ : List X} {l₂ : List Y}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (l₁.product l₂).Nodup :=
  h₁.product h₂

/-! ## Dependent enumeration -/

section Dependent

variable {A : Type} [Fintype A] [DecidableEq A]
variable {B C : A → Type} [∀ a, Fintype (B a)] [∀ a, Fintype (C a)]
  [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (C a)]

/-- Injectivity of `Sigma.mk a` in the dependent component. -/
theorem injective_sigmaMk (a : A) :
    Function.Injective (@Sigma.mk A (fun a => B a × C a) a) := by
  intro x y h
  rw [Sigma.mk.inj_iff] at h
  obtain ⟨_, h₂⟩ := h
  exact eq_of_heq h₂

/-- **Dependent enumeration permutes the univ list**: given enumerations
`l` of `A`, `lb a` of `B a`, `lc a` of `C a` (each a permutation of
`Finset.univ.toList`), the flatMap over `a ∈ l` of the mapped products
`(lb a).product (lc a)` permutes `Finset.univ.toList` of
`Σ a, B a × C a`. -/
theorem sigma_product_enum_perm
    (l : List A) (lb : ∀ a, List (B a)) (lc : ∀ a, List (C a))
    (hl : l.Perm Finset.univ.toList)
    (hb : ∀ a, (lb a).Perm Finset.univ.toList)
    (hc : ∀ a, (lc a).Perm Finset.univ.toList) :
    (l.flatMap (fun a => ((lb a).product (lc a)).map
      (fun q : B a × C a => (Sigma.mk a q : Σ a, B a × C a)))).Perm
      Finset.univ.toList := by
  classical
  have hlnd : l.Nodup := hl.nodup_iff.mpr (Finset.nodup_toList _)
  have hnd_block : ∀ a, ((lb a).product (lc a)).map
      (fun q : B a × C a => (Sigma.mk a q : Σ a, B a × C a)) |>.Nodup := by
    intro a
    apply List.Nodup.map (injective_sigmaMk a)
    exact ((hb a).nodup_iff.mpr (Finset.nodup_toList _)).product
      ((hc a).nodup_iff.mpr (Finset.nodup_toList _))
  have hnd : (l.flatMap (fun a => ((lb a).product (lc a)).map
      (fun q : B a × C a => (Sigma.mk a q : Σ a, B a × C a)))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => hnd_block a, ?_⟩
    apply hlnd.imp
    intro a₁ a₂ hne
    rw [Function.onFun, List.disjoint_left]
    rintro x hx hx₂
    simp only [List.mem_map] at hx hx₂
    obtain ⟨q₁, -, h₁⟩ := hx
    obtain ⟨q₂, -, h₂⟩ := hx₂
    apply hne
    have h1 : a₁ = x.1 := congrArg Sigma.fst h₁
    have h2 : a₂ = x.1 := congrArg Sigma.fst h₂
    exact h1.trans h2.symm
  rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
  intro x
  constructor
  · intro _
    exact Finset.mem_toList.mpr (Finset.mem_univ x)
  · intro _
    obtain ⟨a, q⟩ := x
    obtain ⟨b, c⟩ := q
    apply List.mem_flatMap.mpr
    refine ⟨a, hl.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a)),
      List.mem_map.mpr ⟨(b, c), ?_, rfl⟩⟩
    exact List.mem_product.mpr ⟨(hb a).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ b)),
      (hc a).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ c))⟩

end Dependent

/-! ## Instantiation at `OuterRectangles.Key` -/

section Outer

variable {ι A K : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype K] [DecidableEq K] {p : ℕ}

/-- The canonical enumeration of `OuterRectangles.Key ι A K p` given by
the dependent product enumeration over active sets `s`
(`(↑s → K) × (↑sᶜ → A)`) permutes `Finset.univ.toList`. -/
theorem outerKey_enum_perm :
    (((Finset.univ.toList : List {s : Finset ι // s.card = p}).flatMap
      (fun s => ((Finset.univ.toList : List (↑s.val → K)).product
        (Finset.univ.toList : List ({i // i ∉ s.val} → A))).map
        (fun q : (↑s.val → K) × ({i // i ∉ s.val} → A) =>
          (Sigma.mk s q : OuterRectangles.Key ι A K p)))) :
      List (OuterRectangles.Key ι A K p)).Perm Finset.univ.toList :=
  sigma_product_enum_perm _ _ _ (List.Perm.refl _) (fun _ => List.Perm.refl _)
    (fun _ => List.Perm.refl _)

end Outer

#print axioms productLists_poly
#print axioms productLists_length
#print axioms mem_productLists
#print axioms nodup_productLists
#print axioms sigma_product_enum_perm
#print axioms outerKey_enum_perm

end AdaptiveTape.StrokeMinor.KeyProducts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
