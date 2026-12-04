import ArtinPrimitiveRoots.Theta.TorusIndPart14

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-TORUS-IND -/

section Torus

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem torusIndAux_bigCell_eval_decomp (L : FinLocalCover D H v) (T : TorusRep D H v)
    (s : ℂ) (φ : v.adicCompletion F → T.V) (g : L.L)
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ)
    (t : v.adicCompletion F)
    (h : g = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
      L.n (Multiplicative.ofAdd t)) :
    bigCell L T s φ g =
      ((ζ : ℂˣ) : ℂ) • ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (φ t) := by
  classical
  unfold bigCell
  split
  · rename_i h'
    let x₀ := h'.choose
    let ζ₀ := h'.choose_spec.choose
    let y₀ := h'.choose_spec.choose_spec.choose
    let t₀ := h'.choose_spec.choose_spec.choose_spec.choose
    have hdecomp := h'.choose_spec.choose_spec.choose_spec.choose_spec
    have hcoords := torusIndAux_bigCell_coords_unique L x₀ x ζ₀ ζ y₀ y t₀ t (hdecomp.symm.trans h)
    rcases hcoords with ⟨hx, hy, ht, hζ⟩
    let eval : (v.adicCompletion F ×
        (rootsOfUnity 3 ℂ × ((v.adicCompletion F)ˣ × v.adicCompletion F))) → T.V :=
      fun q => ((q.2.1 : ℂˣ) : ℂ) •
        ((absFin v q.2.2.1 : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa q.2.2.1 (φ q.2.2.2)
    have htuple : (x₀, (ζ₀, (y₀, t₀))) = (x, (ζ, (y, t))) := by
      apply Prod.ext
      · exact hx
      · apply Prod.ext
        · exact hζ
        · apply Prod.ext
          · exact hy
          · exact ht
    change eval (x₀, (ζ₀, (y₀, t₀))) = eval (x, (ζ, (y, t)))
    exact congrArg eval htuple
  · rename_i h'
    exact False.elim (h' ⟨x, ζ, y, t, h⟩)

theorem torusIndAux_adicCompletion_toCompletion_inv_ind (x : v.adicCompletion F) :
    (x⁻¹).toCompletion = x.toCompletion⁻¹ := by
  exact map_inv₀ (HeightOneSpectrum.adicCompletion.equiv F v) x

theorem torusIndAux_adicCompletion_toCompletion_add_ind (x y : v.adicCompletion F) :
    (x + y).toCompletion = x.toCompletion + y.toCompletion := by
  exact map_add (HeightOneSpectrum.adicCompletion.equiv F v) x y

theorem torusIndAux_adicCompletion_toCompletion_mul_ind (x y : v.adicCompletion F) :
    (x * y).toCompletion = x.toCompletion * y.toCompletion := by
  exact map_mul (HeightOneSpectrum.adicCompletion.equiv F v) x y

theorem torusIndAux_adicCompletion_toCompletion_divUnit_ind (x : v.adicCompletion F)
    (y : (v.adicCompletion F)ˣ) :
    (x / y).toCompletion = x.toCompletion / (y : v.adicCompletion F).toCompletion := by
  simp only [div_eq_mul_inv, torusIndAux_adicCompletion_toCompletion_mul_ind,
    torusIndAux_adicCompletion_toCompletion_inv_ind]

theorem torusIndAux_adicCompletion_toCompletion_unitMul_ind (x y : (v.adicCompletion F)ˣ) :
    ((x * y : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      (x : v.adicCompletion F).toCompletion * (y : v.adicCompletion F).toCompletion := by
  simpa using torusIndAux_adicCompletion_toCompletion_mul_ind (F := F) (v := v)
    (x : v.adicCompletion F) (y : v.adicCompletion F)

theorem torusIndAux_adicCompletion_toCompletion_unitInv_ind (x : (v.adicCompletion F)ˣ) :
    ((x⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      ((x : v.adicCompletion F).toCompletion)⁻¹ := by
  simpa using torusIndAux_adicCompletion_toCompletion_inv_ind (F := F) (v := v)
    (x : v.adicCompletion F)

theorem torusIndAux_adicCompletion_toCompletion_unitDiv_ind (x y : (v.adicCompletion F)ˣ) :
    ((x / y : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      (x : v.adicCompletion F).toCompletion / (y : v.adicCompletion F).toCompletion := by
  rw [div_eq_mul_inv, torusIndAux_adicCompletion_toCompletion_unitMul_ind,
    torusIndAux_adicCompletion_toCompletion_unitInv_ind]
  rfl

theorem torusIndAux_adicCompletion_toCompletion_unitPow_two_ind (x : (v.adicCompletion F)ˣ) :
    ((x ^ 2 : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      ((x : v.adicCompletion F).toCompletion) ^ 2 := by
  rw [pow_two, torusIndAux_adicCompletion_toCompletion_unitMul_ind]
  rw [pow_two]

theorem torusIndAux_bigCell_matrix_topRight (a b c d : v.adicCompletion F) (hc : c ≠ 0) :
    b.toCompletion * c.toCompletion⁻¹ =
      (a.toCompletion * c.toCompletion⁻¹) * (d.toCompletion * c.toCompletion⁻¹) +
        (b.toCompletion * c.toCompletion - a.toCompletion * d.toCompletion) *
          (c.toCompletion ^ 2)⁻¹ := by
  have hc' : c.toCompletion ≠ 0 :=
    (map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 hc
  field_simp [hc']
  ring

theorem torusIndAux_gl2_bruhat (G : GL (Fin 2) (v.adicCompletion F)) :
    (∃ x : v.adicCompletion F, ∃ y : (v.adicCompletion F)ˣ,
      (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
        QuotientGroup.mk (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y)) ∨
    (∃ x : v.adicCompletion F, ∃ y : (v.adicCompletion F)ˣ,
      ∃ t : v.adicCompletion F,
        (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
          QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t)) := by
  classical
  let K := v.adicCompletion F
  let M : Matrix (Fin 2) (Fin 2) K := G
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro hd
      apply G.det_ne_zero
      rw [Matrix.det_fin_two]
      change a * d - b * c = 0
      rw [hc, hd]
      ring
    have ha : a ≠ 0 := by
      intro ha
      apply G.det_ne_zero
      rw [Matrix.det_fin_two]
      change a * d - b * c = 0
      rw [hc, ha]
      ring
    let du : Kˣ := Units.mk0 d hd
    have hdi : d⁻¹ ≠ 0 := inv_ne_zero hd
    let x : K := b * d⁻¹
    let y : Kˣ := Units.mk0 (a * d⁻¹) (mul_ne_zero ha hdi)
    have hmat : G * Matrix.GeneralLinearGroup.scalar (Fin 2) du⁻¹ =
        upperM K x * diagM K y := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [M, a, b, c, d, x, y, du, upperM, diagM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          hc, Units.val_inv_eq_inv_val] <;>
          exact (torusIndAux_adicCompletion_toCompletion_mul_ind
            ((G : Matrix (Fin 2) (Fin 2) K) 0 0)
            ((G : Matrix (Fin 2) (Fin 2) K) 1 1)⁻¹).symm
      · simp [M, a, b, c, d, x, y, du, upperM, diagM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          hc, Units.val_inv_eq_inv_val] <;>
          exact (torusIndAux_adicCompletion_toCompletion_mul_ind
            ((G : Matrix (Fin 2) (Fin 2) K) 0 1)
            ((G : Matrix (Fin 2) (Fin 2) K) 1 1)⁻¹).symm
      · simp [M, a, b, c, d, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
          Matrix.mul_apply, Fin.sum_univ_two, hc]
      · simp [M, a, b, c, d, du, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
          Matrix.mul_apply, Fin.sum_univ_two, hc]
        rw [torusIndAux_adicCompletion_toCompletion_inv_ind]
        exact div_self ((map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 hd)
    have hclass : (QuotientGroup.mk G : PGL2 K) =
        QuotientGroup.mk (upperM K x * diagM K y) := by
      apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
      exact ⟨du⁻¹, hmat⟩
    exact Or.inl ⟨x, y, hclass⟩
  · have hcne : c ≠ 0 := hc
    let cu : Kˣ := Units.mk0 c hcne
    let detG : K := M.det
    have hdet : detG ≠ 0 := by
      exact G.det_ne_zero
    have hci : c⁻¹ ≠ 0 := inv_ne_zero (a := c) hcne
    let x : K := a * c⁻¹
    let t : K := d * c⁻¹
    let y : Kˣ := Units.mk0 (-detG * c⁻¹ ^ 2)
      (mul_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hci))
    have hmat : G * Matrix.GeneralLinearGroup.scalar (Fin 2) cu⁻¹ =
        torusIndAux_bigCellMatrix (F := F) x y t := by
      ext i j
      fin_cases i <;> fin_cases j
      · try simp [M, a, b, c, d, x, y, t, detG, cu, torusIndAux_bigCellMatrix, upperM, diagM, weylM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          Units.val_inv_eq_inv_val, Matrix.det_fin_two]
        try simp only [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
        try exact (torusIndAux_adicCompletion_toCompletion_mul_ind a c⁻¹).symm
      · try simp [M, a, b, c, d, x, y, t, detG, cu, torusIndAux_bigCellMatrix, upperM, diagM, weylM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          Units.val_inv_eq_inv_val, Matrix.det_fin_two]
        try simp only [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
        try exact torusIndAux_bigCell_matrix_topRight a b c d hcne
      · simp [M, a, b, c, d, cu, torusIndAux_bigCellMatrix, upperM, diagM, weylM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          Units.val_inv_eq_inv_val, Matrix.det_fin_two]
        rw [torusIndAux_adicCompletion_toCompletion_inv_ind]
        exact div_self ((map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 hcne)
      · try simp [M, a, b, c, d, x, y, t, detG, cu, torusIndAux_bigCellMatrix, upperM, diagM, weylM,
          Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
          Units.val_inv_eq_inv_val, Matrix.det_fin_two]
        try simp only [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
        try exact (torusIndAux_adicCompletion_toCompletion_mul_ind d c⁻¹).symm
    have hclass : (QuotientGroup.mk G : PGL2 K) =
        QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t) := by
      apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
      exact ⟨cu⁻¹, hmat⟩
    exact Or.inr ⟨x, y, t, hclass⟩

theorem torusIndAux_lift_pr_eq (L : FinLocalCover D H v) (g a : L.L)
    (hpr : L.pr g = L.pr a) : ∃ ζ : rootsOfUnity 3 ℂ, g = L.z ζ * a := by
  let q : L.L := a⁻¹ * g
  have hqker : q ∈ L.pr.ker := by
    change L.pr (a⁻¹ * g) = 1
    calc
      L.pr (a⁻¹ * g) = (L.pr a)⁻¹ * L.pr g := by simp only [map_mul, map_inv]
      _ = 1 := by rw [← hpr]; simp
  rw [L.pr_ker] at hqker
  obtain ⟨ζ, hζ⟩ := hqker
  refine ⟨ζ, ?_⟩
  calc
    g = a * q := by dsimp [q]; group
    _ = a * L.z ζ := by rw [← hζ]
    _ = L.z ζ * a := (L.z_central ζ a).symm

theorem torusIndAux_bigCell_bruhat_cover (L : FinLocalCover D H v) (g : L.L) :
    (∃ x ζ y, g = torusIndAux_borelElem L x ζ y) ∨
    (∃ x ζ y t, g = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
      L.n (Multiplicative.ofAdd t)) := by
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective (L.pr g)
  cases torusIndAux_gl2_bruhat (F := F) G with
  | inl hsmall =>
    obtain ⟨x, y, hclass⟩ := hsmall
    let b : L.L := L.n (Multiplicative.ofAdd x) * L.a y
    have hprb : L.pr b = QuotientGroup.mk (upperM (v.adicCompletion F) x *
        diagM (v.adicCompletion F) y) := by
      simp [b, map_mul, L.pr_n, L.pr_a]
    have hpr : L.pr g = L.pr b := by
      calc
        L.pr g = QuotientGroup.mk G := hG.symm
        _ = QuotientGroup.mk (upperM (v.adicCompletion F) x *
              diagM (v.adicCompletion F) y) := hclass
        _ = L.pr b := hprb.symm
    obtain ⟨ζ, hg⟩ := torusIndAux_lift_pr_eq L g b hpr
    have hnorm : L.z ζ * b = torusIndAux_borelElem L x ζ y := by
      dsimp [b, torusIndAux_borelElem]
      calc
        L.z ζ * (L.n (Multiplicative.ofAdd x) * L.a y) =
            (L.z ζ * L.n (Multiplicative.ofAdd x)) * L.a y := by group
        _ = (L.n (Multiplicative.ofAdd x) * L.z ζ) * L.a y := by
              rw [L.z_central ζ]
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y := by group
    exact Or.inl ⟨x, ζ, y, hg.trans hnorm⟩
  | inr hbig =>
    obtain ⟨x, y, t, hclass⟩ := hbig
    let b : L.L := L.n (Multiplicative.ofAdd x) * L.a y * L.w *
      L.n (Multiplicative.ofAdd t)
    have hprb : L.pr b = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t) := by
      simp [b, torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w]
    have hpr : L.pr g = L.pr b := by
      calc
        L.pr g = QuotientGroup.mk G := hG.symm
        _ = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t) := hclass
        _ = L.pr b := hprb.symm
    obtain ⟨ζ, hg⟩ := torusIndAux_lift_pr_eq L g b hpr
    have hnorm : L.z ζ * b =
        L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t) := by
      dsimp [b]
      calc
        L.z ζ * (L.n (Multiplicative.ofAdd x) * L.a y * L.w *
            L.n (Multiplicative.ofAdd t)) =
            (L.z ζ * L.n (Multiplicative.ofAdd x)) * L.a y * L.w *
              L.n (Multiplicative.ofAdd t) := by group
        _ = (L.n (Multiplicative.ofAdd x) * L.z ζ) * L.a y * L.w *
              L.n (Multiplicative.ofAdd t) := by rw [L.z_central ζ]
        _ = _ := by group
    exact Or.inr ⟨x, ζ, y, t, hg.trans hnorm⟩


end Torus

end ArtinPrimitiveRoots.A1.Theta
