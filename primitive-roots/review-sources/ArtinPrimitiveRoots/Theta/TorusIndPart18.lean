import ArtinPrimitiveRoots.Theta.TorusIndPart17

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

theorem torusIndAux_gl2_class_not_borel_of_lowerleft_ne
    (G : GL (Fin 2) (v.adicCompletion F))
    (h10 : (G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0 ≠ 0)
    (x : v.adicCompletion F) (y : (v.adicCompletion F)ˣ)
    (hclass : (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
      QuotientGroup.mk (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y)) :
    False := by
  obtain ⟨q, hmat⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hclass
  have he := congrArg (fun g : GL (Fin 2) (v.adicCompletion F) =>
    (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0) hmat
  have hzero :
      ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0) * (q : v.adicCompletion F) = 0 := by
    simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two, upperM, diagM] using he
  exact h10 ((mul_eq_zero.mp hzero).resolve_right q.ne_zero)

theorem torusIndAux_bigCell_gauss_lift (L : FinLocalCover D H v) (T : TorusRep D H v)
    [Nontrivial T.V] (q c : v.adicCompletion F) (A : (v.adicCompletion F)ˣ)
    (hA : (A : v.adicCompletion F) = 1 + q * c)
    (hσ : T.σa A = LinearMap.id) :
    L.nbar (Multiplicative.ofAdd q) * L.n (Multiplicative.ofAdd c) * L.w =
      L.n (Multiplicative.ofAdd (c / A)) * L.a (A⁻¹ * A⁻¹) * L.w *
        L.n (Multiplicative.ofAdd (q / A)) := by
  let K := v.adicCompletion F
  let b : K := c / A
  let u : Kˣ := A⁻¹ * A⁻¹
  let r : K := q / A
  let G₁ := lowerM K q
  let G₂ := upperM K c
  let W := weylM K
  let U := upperM K b
  let Dg := diagM K u
  let Ur := upperM K r
  have hκ₁ := torusIndAux_kpCocycle_lower_upper_ind (F := F) (D := D) (H := H) (v := v) q c
  have hκ₂ := torusIndAux_kpCocycle_lower_upper_w_ind T q c A hA hσ
  have hκ₃ := torusIndAux_kpCocycle_upper_diag_ind (F := F) (D := D) (H := H) (v := v) b u
  have hκ₄ := torusIndAux_kpCocycle_upper_diag_w_ind (F := F) (D := D) (H := H) (v := v) b u
  have hκ₅ := torusIndAux_kpCocycle_upper_diag_w_upper_ind (F := F) (D := D) (H := H) (v := v) b u r
  have hκ₆ := torusIndAux_kpCocycle_scalar_upper_diag_w_upper_ind (F := F) (D := D) (H := H)
    (v := v) A b r
  have hκ₁' : kpCocycle D H v G₁ G₂ = 1 := by simpa [G₁, G₂] using hκ₁
  have hκ₂' : kpCocycle D H v (G₁ * G₂) W = 1 := by simpa [G₁, G₂, W] using hκ₂
  have hκ₃' : kpCocycle D H v U Dg = 1 := by simpa [U, Dg] using hκ₃
  have hκ₄' : kpCocycle D H v (U * Dg) W = 1 := by simpa [U, Dg, W] using hκ₄
  have hκ₅' : kpCocycle D H v (U * Dg * W) Ur = 1 := by
    simpa [U, Dg, W, Ur] using hκ₅
  have hκ₆' : kpCocycle D H v (Matrix.GeneralLinearGroup.scalar (Fin 2) A)
      (U * Dg * W * Ur) = 1 := by simpa [U, Dg, W, Ur, b, u, r] using hκ₆
  have hmat : G₁ * G₂ * W =
      Matrix.GeneralLinearGroup.scalar (Fin 2) A * (U * Dg * W * Ur) := by
    dsimp [G₁, G₂, W, U, Dg, Ur, b, u, r]
    exact torusIndAux_lower_upper_w_matrix_gauss q c A hA
  have hleft : L.nbar (Multiplicative.ofAdd q) * L.n (Multiplicative.ofAdd c) * L.w =
      L.sec (G₁ * G₂ * W) := by
    calc
      _ = (L.sec G₁ * L.sec G₂) * L.sec W := by
        simp [G₁, G₂, W, L.sec_nbar, L.sec_n, L.sec_w] <;> rfl
      _ = (L.z (kpCocycle D H v G₁ G₂) * L.sec (G₁ * G₂)) * L.sec W := by
        rw [L.sec_mul]
      _ = L.sec (G₁ * G₂) * L.sec W := by rw [hκ₁']; simp
      _ = L.z (kpCocycle D H v (G₁ * G₂) W) * L.sec (G₁ * G₂ * W) := by
        rw [L.sec_mul]
      _ = L.sec (G₁ * G₂ * W) := by rw [hκ₂']; simp
  have hright :
      L.n (Multiplicative.ofAdd b) * L.a u * L.w * L.n (Multiplicative.ofAdd r) =
        L.sec (U * Dg * W * Ur) := by
    calc
      _ = L.sec U * L.sec Dg * L.sec W * L.sec Ur := by
        simp [U, Dg, W, Ur, b, u, r, L.sec_n, L.sec_a, L.sec_w] <;> rfl
      _ = (L.z (kpCocycle D H v U Dg) * L.sec (U * Dg)) * L.sec W * L.sec Ur := by
        rw [L.sec_mul]
      _ = L.sec (U * Dg) * L.sec W * L.sec Ur := by rw [hκ₃']; simp
      _ = L.z (kpCocycle D H v (U * Dg) W) * L.sec (U * Dg * W) * L.sec Ur := by
        rw [L.sec_mul]
      _ = L.sec (U * Dg * W) * L.sec Ur := by rw [hκ₄']; simp
      _ = L.z (kpCocycle D H v (U * Dg * W) Ur) * L.sec (U * Dg * W * Ur) := by
        rw [L.sec_mul]
      _ = L.sec (U * Dg * W * Ur) := by rw [hκ₅']; simp
  have hscalar :
      L.sec (Matrix.GeneralLinearGroup.scalar (Fin 2) A * (U * Dg * W * Ur)) =
        L.sec (U * Dg * W * Ur) := by
    have hmul := L.sec_mul (Matrix.GeneralLinearGroup.scalar (Fin 2) A) (U * Dg * W * Ur)
    rw [L.sec_scalar, hκ₆'] at hmul
    simpa using hmul.symm
  calc
    _ = L.sec (G₁ * G₂ * W) := hleft
    _ = L.sec (Matrix.GeneralLinearGroup.scalar (Fin 2) A * (U * Dg * W * Ur)) := by
      rw [hmat]
    _ = L.sec (U * Dg * W * Ur) := hscalar
    _ = _ := hright.symm

theorem torusIndAux_compact_support_ball (T : TorusRep D H v) (φ : v.adicCompletion F → T.V)
    (hc : HasCompactSupport φ) :
    ∃ R : ℕ, tsupport φ ⊆ ball v (-(R : ℤ)) := by
  classical
  let K := v.adicCompletion F
  change IsCompact (tsupport φ) at hc
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : K)).mp hc.isBounded
  let qN : NNReal := Ideal.absNorm v.asIdeal
  have hqN : 1 < qN := by
    exact HeightOneSpectrum.one_lt_absNorm_nnreal v
  let q : ℝ := qN
  have hq : 1 < q := by exact_mod_cast hqN
  obtain ⟨R, hR⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop C |>.exists
  have hpowNN :
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (WithZero.exp (R : ℤ)) = qN ^ R := by
    rw [WithZeroMulInt.toNNReal_neg_apply
      (HeightOneSpectrum.absNorm_ne_zero v) (by simp)]
    rw [WithZero.toAdd_unzero_eq_log (by simp)]
    simp [qN]
  have hpow :
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (WithZero.exp (R : ℤ)) : ℝ) = (q ^ R : ℝ) := by
    simpa [q] using congrArg (fun z : NNReal => (z : ℝ)) hpowNN
  refine ⟨R, ?_⟩
  intro x hx
  have hnorm : ‖x‖ ≤ C := by
    have hball := hC hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have htoReal :
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (Valued.v x) : ℝ) <
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (WithZero.exp (R : ℤ)) : ℝ) := by
    calc
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
          (Valued.v x) : ℝ) = ‖x‖ := by rw [FinitePlace.norm_def]
      _ ≤ C := hnorm
      _ < (q ^ R : ℝ) := hR
      _ = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
            (WithZero.exp (R : ℤ)) : ℝ) := hpow.symm
  have hto :
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (Valued.v x) <
        WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
          (WithZero.exp (R : ℤ)) := by exact_mod_cast htoReal
  have hval : Valued.v x ≤ WithZero.exp (R : ℤ) :=
    (WithZeroMulInt.toNNReal_strictMono hqN).le_iff_le.mp hto.le
  simpa [ball] using hval

set_option maxHeartbeats 400000 in
theorem torusIndAux_bigCell_phi_add_invariant (T : TorusRep D H v) (φ : v.adicCompletion F → T.V)
    (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) :
    ∃ k : ℕ, ∀ t u, u ∈ ball v (k : ℤ) → φ (t + u) = φ t := by
  classical
  let K := v.adicCompletion F
  let S : Set K := tsupport φ
  have hS : IsCompact S := by exact hc
  let F0 : K × K → T.V := fun p => φ (p.1 + p.2) - φ p.1
  have hsum : IsLocallyConstant (fun p : K × K => φ (p.1 + p.2)) := by
    apply hφ.comp_continuous
    fun_prop
  have hfst : IsLocallyConstant (fun p : K × K => φ p.1) := by
    apply hφ.comp_continuous
    fun_prop
  have hF0 : IsLocallyConstant F0 :=
    hsum.comp₂ hfst (fun a b => a - b)
  let W : Set (K × K) := {p | F0 p = 0}
  have hWopen : IsOpen W := hF0.isOpen_fiber 0
  have hWmem (t : K) : W ∈ nhds (t, 0) := by
    apply hWopen.mem_nhds
    simp [W, F0]
  choose U hU V hV hUV using fun t : K => mem_nhds_prod_iff.mp (hWmem t)
  obtain ⟨fs, hfs, hcover⟩ := hS.elim_nhds_subcover U (fun t _ => hU t)
  have hVevent : ∀ᶠ u in nhds (0 : K), ∀ t ∈ fs, u ∈ V t := by
    rw [Filter.eventually_all_finset]
    intro t ht
    exact hV t
  let W0 : Set K := {u | ∀ t ∈ fs, u ∈ V t}
  have hW0 : W0 ∈ nhds (0 : K) := hVevent
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hW0
  let vHom : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  let δ : (WithZero (Multiplicative ℤ))ˣ := Units.map
    (MonoidWithZeroHom.ValueGroup₀.embedding (f := .ofClass vHom)) γ
  let k : ℕ := (-WithZero.log (δ : WithZero (Multiplicative ℤ))).toNat + 1
  have hbound : WithZero.exp (-(k : ℤ)) < (δ : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_log (Units.ne_zero δ), WithZero.exp_lt_exp]
    dsimp only [k]
    omega
  have hball : ball v (k : ℤ) ⊆ W0 := by
    intro u hu
    have huVal : Valued.v u < (δ : WithZero (Multiplicative ℤ)) :=
      lt_of_le_of_lt (by simpa [ball] using hu) hbound
    have huRestrict : Valued.v.restrict u < γ.1 := by
      change Valued.v.restrict u < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      exact by simpa [δ] using huVal
    exact hγ huRestrict
  have hlocal (t : K) (ht : t ∈ S) (u : K) (hu : u ∈ W0) :
      φ (t + u) = φ t := by
    rcases Set.mem_iUnion.mp (hcover ht) with ⟨t', ht'⟩
    rcases Set.mem_iUnion.mp ht' with ⟨ht'fs, ht'U⟩
    have hFU : F0 (t, u) = 0 := hUV t' ⟨ht'U, hu t' ht'fs⟩
    exact sub_eq_zero.mp hFU
  refine ⟨k, ?_⟩
  intro t u hu
  have huW : u ∈ W0 := hball hu
  by_cases ht : t ∈ S
  · exact hlocal t ht u huW
  · have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    by_cases htu : t + u ∈ S
    · have hneg : -u ∈ ball v (k : ℤ) := by
        simpa [ball] using hu
      have hback := hlocal (t + u) htu (-u) (hball hneg)
      have hback' : φ t = φ (t + u) := by simpa [add_assoc] using hback
      exact hback'.symm
    · have hzero' : φ (t + u) = 0 := image_eq_zero_of_notMem_tsupport htu
      simp [hzero, hzero']

theorem torusIndAux_ball_mono_ind {m n : ℤ} (hmn : m ≤ n) {x : v.adicCompletion F}
    (hx : x ∈ ball v n) : x ∈ ball v m := by
  change Valued.v x ≤ WithZero.exp (-n) at hx
  change Valued.v x ≤ WithZero.exp (-m)
  exact hx.trans (WithZero.exp_le_exp.mpr (by omega))

theorem torusIndAux_ball_add_ind {m : ℤ} {x y : v.adicCompletion F}
    (hx : x ∈ ball v m) (hy : y ∈ ball v m) : x + y ∈ ball v m := by
  change Valued.v x ≤ WithZero.exp (-m) at hx
  change Valued.v y ≤ WithZero.exp (-m) at hy
  change Valued.v (x + y) ≤ WithZero.exp (-m)
  exact (Valuation.map_add_le_max' Valued.v x y).trans (max_le hx hy)

theorem torusIndAux_ball_neg_ind {m : ℤ} {x : v.adicCompletion F}
    (hx : x ∈ ball v m) : -x ∈ ball v m := by
  simpa [ball] using hx

theorem torusIndAux_ball_mul_ind {m n : ℤ} {x y : v.adicCompletion F}
    (hx : x ∈ ball v m) (hy : y ∈ ball v n) : x * y ∈ ball v (m + n) := by
  change Valued.v x ≤ WithZero.exp (-m) at hx
  change Valued.v y ≤ WithZero.exp (-n) at hy
  change Valued.v (x * y) ≤ WithZero.exp (-(m + n))
  rw [map_mul]
  calc
    Valued.v x * Valued.v y ≤ WithZero.exp (-m) * Valued.v y :=
      mul_le_mul_of_nonneg_right hx bot_le
    _ ≤ WithZero.exp (-m) * WithZero.exp (-n) :=
      mul_le_mul_of_nonneg_left hy bot_le
    _ = WithZero.exp (-(m + n)) := by
      rw [← WithZero.exp_add]
      congr 1
      omega


end Torus

end ArtinPrimitiveRoots.A1.Theta
