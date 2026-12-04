import ArtinPrimitiveRoots.Theta.TorusIndPart12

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

def torusIndAux_borelElem (L : FinLocalCover D H v) (x : v.adicCompletion F)
    (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ) : L.L :=
  L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y

def torusIndAux_bigCellMatrix (x : v.adicCompletion F) (y : (v.adicCompletion F)ˣ)
    (t : v.adicCompletion F) : GL (Fin 2) (v.adicCompletion F) :=
  upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
    weylM (v.adicCompletion F) * upperM (v.adicCompletion F) t

theorem torusIndAux_bigCell_pr_eq (L : FinLocalCover D H v)
    (x x' : v.adicCompletion F) (ζ ζ' : rootsOfUnity 3 ℂ)
    (y y' : (v.adicCompletion F)ˣ) (t t' : v.adicCompletion F)
    (h : L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
        L.n (Multiplicative.ofAdd t) =
      L.n (Multiplicative.ofAdd x') * L.z ζ' * L.a y' * L.w *
        L.n (Multiplicative.ofAdd t')) :
    (QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t) :
      PGL2 (v.adicCompletion F)) =
      QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t') := by
  have hz : ∀ η : rootsOfUnity 3 ℂ, L.pr (L.z η) = 1 := by
    intro η
    have hker : L.z η ∈ L.pr.ker := by
      rw [L.pr_ker]
      exact ⟨η, rfl⟩
    exact MonoidHom.mem_ker.mp hker
  have hp := congrArg L.pr h
  change (QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x y t) :
      PGL2 (v.adicCompletion F)) =
    QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t')
  simpa [torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w, hz, mul_assoc] using hp

theorem torusIndAux_bigCell_coords_unique (L : FinLocalCover D H v)
    (x x' : v.adicCompletion F) (ζ ζ' : rootsOfUnity 3 ℂ)
    (y y' : (v.adicCompletion F)ˣ) (t t' : v.adicCompletion F)
    (h : L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
        L.n (Multiplicative.ofAdd t) =
      L.n (Multiplicative.ofAdd x') * L.z ζ' * L.a y' * L.w *
        L.n (Multiplicative.ofAdd t')) :
    x = x' ∧ y = y' ∧ t = t' ∧ ζ = ζ' := by
  have hclass := torusIndAux_bigCell_pr_eq L x x' ζ ζ' y y' t t' h
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hclass
  have hmat :
      ((torusIndAux_bigCellMatrix (F := F) x y t) * Matrix.GeneralLinearGroup.scalar
        (Fin 2) c : GL (Fin 2) (v.adicCompletion F)) =
      torusIndAux_bigCellMatrix (F := F) x' y' t' := hc
  have hmatval :
      (((torusIndAux_bigCellMatrix (F := F) x y t) * Matrix.GeneralLinearGroup.scalar
        (Fin 2) c : GL (Fin 2) (v.adicCompletion F)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) =
      (torusIndAux_bigCellMatrix (F := F) x' y' t' : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) :=
    congrArg (fun q : GL (Fin 2) (v.adicCompletion F) =>
      (q : Matrix (Fin 2) (Fin 2) (v.adicCompletion F))) hmat
  have hcval : (c : v.adicCompletion F) = 1 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M 1 0) hmatval
    simpa [torusIndAux_bigCellMatrix, upperM, diagM, weylM, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two] using he
  have hmat' : torusIndAux_bigCellMatrix (F := F) x y t = torusIndAux_bigCellMatrix (F := F) x' y' t' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M i j) hmatval
    fin_cases i <;> fin_cases j <;>
      simpa [torusIndAux_bigCellMatrix, upperM, diagM, weylM, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two,
        hcval] using he
  have hentries := congrArg (fun M : GL (Fin 2) (v.adicCompletion F) =>
    (M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F))) hmat'
  have ht : t = t' := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M 1 1) hentries
    simpa [torusIndAux_bigCellMatrix, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two] using he
  have hx : x = x' := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M 0 0) hentries
    simpa [torusIndAux_bigCellMatrix, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two] using he
  have hy : y = y' := by
    apply Units.ext
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M 0 1) hentries
    have he' : (y : v.adicCompletion F) + x * t =
        (y' : v.adicCompletion F) + x' * t' := by
      calc
        (y : v.adicCompletion F) + x * t = x * t + y := by ring
        _ = x' * t' + y' := by
          simpa [torusIndAux_bigCellMatrix, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two] using he
        _ = (y' : v.adicCompletion F) + x' * t' := by ring
    rw [hx, ht] at he'
    exact add_right_cancel he'
  have hphase : ζ = ζ' := by
    have hcancel := h
    rw [hx, hy, ht] at hcancel
    have hprefix : L.n (Multiplicative.ofAdd x') *
        (L.z ζ * (L.a y' * L.w * L.n (Multiplicative.ofAdd t'))) =
        L.n (Multiplicative.ofAdd x') *
          (L.z ζ' * (L.a y' * L.w * L.n (Multiplicative.ofAdd t'))) := by
      simpa [mul_assoc] using hcancel
    have hmid : L.z ζ * (L.a y' * L.w * L.n (Multiplicative.ofAdd t')) =
        L.z ζ' * (L.a y' * L.w * L.n (Multiplicative.ofAdd t')) :=
      mul_left_cancel hprefix
    have hphase' : L.z ζ = L.z ζ' := mul_right_cancel hmid
    exact L.z_inj hphase'
  exact ⟨hx, hy, ht, hphase⟩

theorem torusIndAux_bigcell_ne_borel (L : FinLocalCover D H v)
    (x x' : v.adicCompletion F) (ζ ζ' : rootsOfUnity 3 ℂ)
    (y y' : (v.adicCompletion F)ˣ) (t : v.adicCompletion F)
    (h : L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
        L.n (Multiplicative.ofAdd t) =
      L.n (Multiplicative.ofAdd x') * L.z ζ' * L.a y') : False := by
  have hz : ∀ η : rootsOfUnity 3 ℂ, L.pr (L.z η) = 1 := by
    intro η
    have hker : L.z η ∈ L.pr.ker := by
      rw [L.pr_ker]
      exact ⟨η, rfl⟩
    exact MonoidHom.mem_ker.mp hker
  have hp := congrArg L.pr h
  let A := torusIndAux_bigCellMatrix (F := F) x y t
  let B := upperM (v.adicCompletion F) x' * diagM (v.adicCompletion F) y'
  have hclass : (QuotientGroup.mk A : PGL2 (v.adicCompletion F)) =
      QuotientGroup.mk B := by
    simpa [A, B, torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w, hz,
      mul_assoc] using hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hclass
  have hmatval :
      (((A * Matrix.GeneralLinearGroup.scalar (Fin 2) c :
        GL (Fin 2) (v.adicCompletion F)) : GL (Fin 2) (v.adicCompletion F)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) =
      (B : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) :=
    congrArg (fun q : GL (Fin 2) (v.adicCompletion F) =>
      (q : Matrix (Fin 2) (Fin 2) (v.adicCompletion F))) hc
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) => M 1 0) hmatval
  have hc0 : (c : v.adicCompletion F) = 0 := by
    simpa [A, B, torusIndAux_bigCellMatrix, upperM, diagM, weylM,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two] using he
  exact c.ne_zero hc0

theorem torusIndAux_absFin_eq_norm_ind (v : FinPlace F) (x : v.adicCompletion F) :
    absFin v x = ‖x‖ := by
  unfold absFin
  rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v)]
  exact (FinitePlace.norm_def v x).symm

theorem torusIndAux_absFin_mul_ind (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
    absFin v (x * y) = absFin v x * absFin v y := by
  simp only [torusIndAux_absFin_eq_norm_ind, norm_mul]

theorem torusIndAux_absFin_one_of_locUnit (u : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u) : absFin v (u : v.adicCompletion F) = 1 := by
  rw [torusIndAux_absFin_eq_norm_ind]
  have hu₁ : ‖(u : v.adicCompletion F)‖ ≤ 1 := by
    rw [Valued.toNormedField.norm_le_one_iff]
    have h := hu.1
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
    exact h
  have hu₂ : ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ ≤ 1 := by
    rw [Valued.toNormedField.norm_le_one_iff]
    have h := hu.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
    exact h
  have hprod : ‖(u : v.adicCompletion F)‖ *
      ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1 := by
    calc
      _ = ‖(u : v.adicCompletion F) *
          ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ := (norm_mul _ _).symm
      _ = 1 := by simp
  have huge : 1 ≤ ‖(u : v.adicCompletion F)‖ := by
    calc
      1 = ‖(u : v.adicCompletion F)‖ *
          ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ := hprod.symm
      _ ≤ ‖(u : v.adicCompletion F)‖ * 1 :=
          mul_le_mul_of_nonneg_left hu₂ (norm_nonneg _)
      _ = ‖(u : v.adicCompletion F)‖ := by simp
  exact le_antisymm hu₁ huge

theorem torusIndAux_borel_inter_Kmax (L : FinLocalCover D H v) (τ : TameSplitting L)
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ)
    (hb : torusIndAux_borelElem L x ζ y ∈ τ.Kmax) :
    x ∈ v.adicCompletionIntegers F ∧ IsLocUnit v y ∧ ζ = 1 := by
  classical
  let K := v.adicCompletion F
  let B : GL (Fin 2) K := upperM K x * diagM K y
  have hzker : L.z ζ ∈ L.pr.ker := by
    rw [L.pr_ker]
    exact ⟨ζ, rfl⟩
  have hprz : L.pr (L.z ζ) = 1 := by
    exact MonoidHom.mem_ker.mp hzker
  have hprB : L.pr (torusIndAux_borelElem L x ζ y) = QuotientGroup.mk B := by
    simp [torusIndAux_borelElem, B, K, map_mul, L.pr_n, L.pr_a, hprz, mul_assoc]
  have himage : L.pr (torusIndAux_borelElem L x ζ y) ∈ L.pr '' (τ.Kmax : Set L.L) :=
    ⟨torusIndAux_borelElem L x ζ y, hb, rfl⟩
  rw [τ.image] at himage
  obtain ⟨M, hMentries, hMinvdet, hMclass⟩ := himage
  have hclass : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk B := by
    change QuotientGroup.mk M = QuotientGroup.mk B
    rw [hMclass, hprB]
  obtain ⟨c, hmat⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hclass
  have hmatval : (M * Matrix.GeneralLinearGroup.scalar (Fin 2) c :
      GL (Fin 2) K).val = B.val := congrArg (fun q : GL (Fin 2) K => (q : Matrix (Fin 2) (Fin 2) K)) hmat
  have hM10 : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 0) hmatval
    have he' : (M : Matrix (Fin 2) (Fin 2) K) 1 0 * (c : K) = 0 := by
      simpa [B, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
        Matrix.mul_apply, Fin.sum_univ_two] using he
    exact (mul_eq_zero.mp he').resolve_right c.ne_zero
  have hMdetO : (M : Matrix (Fin 2) (Fin 2) K).det ∈ v.adicCompletionIntegers F := by
    rw [Matrix.det_fin_two]
    exact (v.adicCompletionIntegers F).sub_mem
      ((v.adicCompletionIntegers F).mul_mem _ _ (hMentries 0 0) (hMentries 1 1))
      ((v.adicCompletionIntegers F).mul_mem _ _ (hMentries 0 1) (hMentries 1 0))
  have hmulM : (M : Matrix (Fin 2) (Fin 2) K) *
      ((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
    exact congrArg (fun q : GL (Fin 2) K => (q : Matrix (Fin 2) (Fin 2) K)) (mul_inv_cancel M)
  have hdetmul : (M : Matrix (Fin 2) (Fin 2) K).det *
      ((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hmulM
  have hdetValProd : Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) *
      Valued.v (((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) = 1 := by
    calc
      _ = Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det *
          ((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) := by rw [map_mul]
      _ = 1 := by rw [hdetmul]; simp
  have hdetLE : Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) ≤ 1 := by
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) ≤ 1 at hMdetO
    exact hMdetO
  have hMinvLE : Valued.v (((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) ≤ 1 := by
    change Valued.v (((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) ≤ 1 at hMinvdet
    exact hMinvdet
  have hdetVal : Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) = 1 := by
    apply le_antisymm hdetLE
    calc
      1 = Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) *
          Valued.v (((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) := hdetValProd.symm
      _ ≤ Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) * 1 :=
          mul_le_mul_of_nonneg_left hMinvLE (by simp)
      _ = Valued.v ((M : Matrix (Fin 2) (Fin 2) K).det) := by simp
  have hM00LE : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) ≤ 1 := by
    have h := hMentries 0 0
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) ≤ 1 at h
    exact h
  have hM11LE : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) ≤ 1 := by
    have h := hMentries 1 1
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) ≤ 1 at h
    exact h
  have hdetfactor : (M : Matrix (Fin 2) (Fin 2) K).det =
      (M : Matrix (Fin 2) (Fin 2) K) 0 0 * (M : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    rw [Matrix.det_fin_two, hM10]
    ring
  have hdetValfactor : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) *
      Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) = 1 := by
    rw [← map_mul, ← hdetfactor, hdetVal]
  have hM00Val : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) = 1 := by
    apply le_antisymm hM00LE
    calc
      1 = Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) *
          Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) := hdetValfactor.symm
      _ ≤ Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) * 1 :=
          mul_le_mul_of_nonneg_left hM11LE (by simp)
      _ = Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) := by simp
  have hM11Val : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) = 1 := by
    apply le_antisymm hM11LE
    calc
      1 = Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 0) *
          Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) := hdetValfactor.symm
      _ ≤ 1 * Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) :=
          mul_le_mul_of_nonneg_right hM00LE (by simp)
      _ = Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) := by simp
  have hM00c : (M : Matrix (Fin 2) (Fin 2) K) 0 0 * (c : K) = (y : K) := by
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hmatval
    simpa [B, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two] using he
  have hM01c : (M : Matrix (Fin 2) (Fin 2) K) 0 1 * (c : K) = x := by
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hmatval
    simpa [B, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two] using he
  have hM11c : (M : Matrix (Fin 2) (Fin 2) K) 1 1 * (c : K) = 1 := by
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) hmatval
    simpa [B, upperM, diagM, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two] using he
  have hM11ne : (M : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
    intro hzero
    have hzeroVal : Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 1 1) = 0 := by simp [hzero]
    rw [hM11Val] at hzeroVal
    norm_num at hzeroVal
  have hcval : (c : K) = ((M : Matrix (Fin 2) (Fin 2) K) 1 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right hM11c
  have hxformula : x = (M : Matrix (Fin 2) (Fin 2) K) 0 1 /
      (M : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    rw [hcval] at hM01c
    simpa [div_eq_mul_inv] using hM01c.symm
  have hyformula : (y : K) = (M : Matrix (Fin 2) (Fin 2) K) 0 0 /
      (M : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    rw [hcval] at hM00c
    simpa [div_eq_mul_inv] using hM00c.symm
  have hxVal : Valued.v x ≤ 1 := by
    rw [hxformula, map_div₀, hM11Val, div_one]
    have hM01LE := hMentries 0 1
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) K) 0 1) ≤ 1 at hM01LE
    exact hM01LE
  have hyVal : Valued.v (y : K) = 1 := by
    rw [hyformula, map_div₀, hM00Val, hM11Val]
    simp
  have hxO : x ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hxVal
  have hyLoc : IsLocUnit v y := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hyVal]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      simpa [map_inv₀, hyVal]
  have hNA : L.n (Multiplicative.ofAdd x) * L.a y ∈ τ.Kmax := by
    exact τ.Kmax.mul_mem (τ.n_mem x hxO) (τ.a_mem y hyLoc.1 hyLoc.2)
  have hprNA : L.pr (L.n (Multiplicative.ofAdd x) * L.a y) =
      QuotientGroup.mk B := by
    simp [B, K, map_mul, L.pr_n, L.pr_a]
  have hprB' : L.pr (torusIndAux_borelElem L x ζ y) = L.pr (L.n (Multiplicative.ofAdd x) * L.a y) := by
    rw [hprB, hprNA]
  have heqNA : torusIndAux_borelElem L x ζ y = L.n (Multiplicative.ofAdd x) * L.a y :=
    τ.inj hb hNA hprB'
  have hcomm : torusIndAux_borelElem L x ζ y = L.z ζ *
      (L.n (Multiplicative.ofAdd x) * L.a y) := by
    dsimp [torusIndAux_borelElem]
    calc
      L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y =
          L.z ζ * L.n (Multiplicative.ofAdd x) * L.a y := by
            rw [← L.z_central ζ (L.n (Multiplicative.ofAdd x))]
      _ = L.z ζ * (L.n (Multiplicative.ofAdd x) * L.a y) := by rw [mul_assoc]
  have hzNA : L.z ζ * (L.n (Multiplicative.ofAdd x) * L.a y) =
      L.n (Multiplicative.ofAdd x) * L.a y := hcomm.symm.trans heqNA
  have hz : L.z ζ = 1 := by
    have hcancel : L.z ζ * (L.n (Multiplicative.ofAdd x) * L.a y) =
        1 * (L.n (Multiplicative.ofAdd x) * L.a y) := by simpa using hzNA
    exact (mul_right_cancel hcancel)
  exact ⟨hxO, hyLoc, L.z_inj (by simpa using hz)⟩


end Torus

end ArtinPrimitiveRoots.A1.Theta
