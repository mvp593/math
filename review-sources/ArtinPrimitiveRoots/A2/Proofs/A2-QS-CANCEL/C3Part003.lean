import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part002


/-!
# A2-QS-CANCEL, part C3: the remainder terms of the error tuple

Common method: split rows `a₀` into
dyads `(B, 2B]`, `B ≤ κ`, the divisors `e ∣ 𝔮 f` into `e_𝔮 e₁ e₂` with `e₁ ∣ c`, `e₂ ∣ d` in
dyads `(D₁,2D₁]`, `(D₂,2D₂]`; apply `qs_divisor_pair_cauchy_C2`; bound
`B1(2B, 2n/D_i) = B1(2n/D_i, 2B)` (`qs_norm_symm_M0`) by `HasExponent α`; sum the dyads
(`α - 1/2 > 0`).  The divisor cutoff ratio is `Λ = (M n)^η`.  Weights that depend on
`N(cd)^{-1/2}` are absorbed into `z(c)/√N c` (columns in `(n, 2n]`).

Original pieces (`E₄` highDiv, `E₀` res, `E₅` trans): no dependence on `N(cd)` except through
the divisor; Dirac `μ`.  Dual pieces (`E₁` highDiv, `E₂` res): `M/(N e √N(cd)) · Z` does not
depend on `N(cd)`; `E₂` carries `N(cd)^{-1/2}`.  Dual transition `E₃`: the weight depends on
`N(cd)` through `Z = √(N e N(cd)/(M N a₀))` inside `T(TW∘sq)`; smooth dyadic cutoff in `N(cd)`
and inverse Mellin with a majorant from `qs_transform_bounds_P0`.
Tails: rapid decay (`qs_transform_bounds_P0`, `qs_tail_bound_M1`) with a large exponent `A`
chosen after the polynomial losses; the dual high-core tail needs the margin
`N𝔮 n² (M n)^θ ≤ κ M` (in the optimized range `κ M = N² P^η'`, `n = N/N g`).
-/

set_option autoImplicit false

open scoped NumberField ComplexConjugate
open Complex MeasureTheory NumberField IsDedekindDomain
open ClassFieldTheory
open ArtinPrimitiveRoots.A2.QSP2

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]
variable {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}

theorem qsC3CancelAux_gamma_ne_zero_of_im_C3d {z : ℂ} (hz : z.im ≠ 0) :
    Complex.Gamma z ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n hn
  have him := congrArg Complex.im hn
  simp at him
  exact hz (by linarith)

noncomputable def qsC3CancelAux_qdExt_C3d (s : ℂ) : ℂ :=
  (((dK K : ℝ) : ℂ) ^ (s / 4))⁻¹ *
    ((2 * (Real.pi : ℂ)) ^ (s / 2) * 2 * (2 : ℂ) ^ (-s) *
      (Real.sqrt Real.pi : ℂ) * (Complex.Gamma ((s + 1) / 2))⁻¹) ^
        InfinitePlace.nrComplexPlaces K

theorem qsC3CancelAux_Qd_eq_qdExt_C3d {s : ℂ} (hs : s.im ≠ 0) :
    QSP2.Qd K s = qsC3CancelAux_qdExt_C3d (K := K) s := by
  have ha : Complex.Gamma ((s + 1) / 2) ≠ 0 := by
    apply qsC3CancelAux_gamma_ne_zero_of_im_C3d
    have him : ((s + 1) / 2).im = s.im / 2 := by simp
    rw [him]
    exact div_ne_zero hs (by norm_num)
  have hb : Complex.Gamma (s + 1) ≠ 0 := by
    apply qsC3CancelAux_gamma_ne_zero_of_im_C3d
    simpa using hs
  have hdup := Complex.Gamma_mul_Gamma_add_half ((s + 1) / 2)
  rw [show (s + 1) / 2 + 1 / 2 = s / 2 + 1 by ring,
    show 1 - 2 * ((s + 1) / 2) = -s by ring,
    show 2 * ((s + 1) / 2) = s + 1 by ring] at hdup
  have hratio : Complex.Gamma (s / 2 + 1) * (Complex.Gamma (s + 1))⁻¹ =
      (2 : ℂ) ^ (-s) * (Real.sqrt Real.pi : ℂ) *
        (Complex.Gamma ((s + 1) / 2))⁻¹ := by
    field_simp [ha, hb]
    have hdup' : Complex.Gamma (s / 2 + 1) * Complex.Gamma ((s + 1) / 2) =
        Complex.Gamma (s + 1) * (2 : ℂ) ^ (-s) * (Real.sqrt Real.pi : ℂ) := by
      simpa [mul_comm] using hdup
    rw [show (s + 2) / 2 = s / 2 + 1 by ring, hdup']
  unfold QSP2.Qd qsC3CancelAux_qdExt_C3d
  rw [show ((2 * (Real.pi : ℂ)) ^ (s / 2) * 2 * Complex.Gamma (s / 2 + 1) *
      (Complex.Gamma (s + 1))⁻¹) =
      ((2 * (Real.pi : ℂ)) ^ (s / 2) * 2) *
        (Complex.Gamma (s / 2 + 1) * (Complex.Gamma (s + 1))⁻¹) by ring,
    hratio]
  ring

theorem qsC3CancelAux_qdExt_differentiableAt_C3d (s : ℂ) :
    DifferentiableAt ℂ (qsC3CancelAux_qdExt_C3d (K := K)) s := by
  have hdK : 0 < dK K := dK_pos
  have hbaseD : ((dK K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdK.ne'
  have hDpow : DifferentiableAt ℂ
      (fun z : ℂ => ((dK K : ℝ) : ℂ) ^ (z / 4)) s :=
    (differentiableAt_id.div_const 4).const_cpow (Or.inl hbaseD)
  have hDpowne : ((dK K : ℝ) : ℂ) ^ (s / 4) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hbaseD (by exact_mod_cast Complex.ofReal_eq_zero.mp h.1)
  have hDpowInv := hDpow.inv hDpowne
  have hPiBase : (2 * (Real.pi : ℂ)) ≠ 0 := by
    apply mul_ne_zero
    · norm_num
    · exact_mod_cast Real.pi_ne_zero
  have hPipow : DifferentiableAt ℂ
      (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hPiBase)
  have hTwoPow : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))
  have hGammaInv : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gamma ((z + 1) / 2))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp (by fun_prop)).differentiableAt
  have hinner : DifferentiableAt ℂ (fun z : ℂ =>
      (2 * (Real.pi : ℂ)) ^ (z / 2) * 2 * (2 : ℂ) ^ (-z) *
        (Real.sqrt Real.pi : ℂ) * (Complex.Gamma ((z + 1) / 2))⁻¹) s := by
    exact (((hPipow.mul (differentiableAt_const _)).mul hTwoPow).mul
      (differentiableAt_const _)).mul hGammaInv
  unfold qsC3CancelAux_qdExt_C3d
  exact hDpowInv.mul (hinner.pow _)

noncomputable def qsC3CancelAux_caseBDualDext_C3d (h : ℝ → ℂ) (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Hecke.dedekindPrefactor K u * qsC3CancelAux_qdExt_C3d (K := K) (1 - u) *
    (Hecke.dedekindPrefactor K ((1 + u) / 2))⁻¹ *
      QSP2.qsPhiH h ((1 + u) / 2)

theorem qsC3CancelAux_caseBDualDext_differentiableAt_C3d [IsTotallyComplex K] {h : ℝ → ℂ}
    (hh : IsQSWeight h) {u : ℂ} (hu : 3 / 2 ≤ u.re) :
    DifferentiableAt ℂ (qsC3CancelAux_caseBDualDext_C3d (K := K) h) u := by
  have hpref : DifferentiableAt ℂ (fun z : ℂ => Hecke.dedekindPrefactor K z) u :=
    differentiableAt_prefactor (not_nonpos_int_of_re_pos (by linarith))
  have hqd : DifferentiableAt ℂ (fun z : ℂ => qsC3CancelAux_qdExt_C3d (K := K) (1 - z)) u :=
    (qsC3CancelAux_qdExt_differentiableAt_C3d (K := K) (1 - u)).comp u (by fun_prop)
  have hwne : (1 + u) / 2 ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp at this
    linarith
  have hinv : DifferentiableAt ℂ
      (fun z : ℂ => (Hecke.dedekindPrefactor K z)⁻¹) ((1 + u) / 2) :=
    differentiable_prefactor_inv (K := K) _
  have hphi : DifferentiableAt ℂ (QSP2.qsPhiH h) ((1 + u) / 2) :=
    QSP2.differentiableAt_qsPhiH hh hwne
  unfold qsC3CancelAux_caseBDualDext_C3d
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul
    (DifferentiableAt.mul (differentiableAt_const _) hpref) hqd)
      (DifferentiableAt.comp (g := fun w => (Hecke.dedekindPrefactor K w)⁻¹)
        (f := fun z : ℂ => (1 + z) / 2) u hinv (by fun_prop)))
    (DifferentiableAt.comp (g := QSP2.qsPhiH h)
      (f := fun z : ℂ => (1 + z) / 2) u hphi (by fun_prop))

theorem qsC3CancelAux_caseBDualDext_ratio_C3d [IsTotallyComplex K] {h : ℝ → ℂ} (u : ℂ)
    (hu : u.im ≠ 0) :
    qsC3CancelAux_caseBDualDext_C3d (K := K) h u =
      (1 / 2 : ℂ) * qsGammaRatio K u * qsGammaRatio K ((1 - u) / 2) *
        QSP2.qsPhiH h ((1 + u) / 2) := by
  have hs0 : 1 - u ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    simp at him
    exact hu him
  have hs : ∀ n : ℕ, 1 - u ≠ -(n : ℂ) := by
    intro n hz
    have him := congrArg Complex.im hz
    simp at him
    exact hu him
  have hs2 : ∀ n : ℕ, (1 - u) / 2 ≠ -(n : ℂ) := by
    intro n hz
    have him := congrArg Complex.im hz
    simp at him
    exact hu (by linarith)
  have hq := QSP2.Qd_eq (K := K) hs0 hs hs2
  have hsim : (1 - u).im ≠ 0 := by
    have him : (1 - u).im = -u.im := by simp
    rw [him]
    exact neg_ne_zero.mpr hu
  have hqExt := qsC3CancelAux_Qd_eq_qdExt_C3d (K := K) (s := 1 - u) hsim
  unfold qsC3CancelAux_caseBDualDext_C3d
  rw [← hqExt, hq]
  unfold qsGammaRatio
  rw [show 1 - (1 - u) / 2 = (1 + u) / 2 by ring]
  ring

set_option maxHeartbeats 50000000 in
theorem qsC3CancelAux_caseBDualDext_decay_large_C3d [IsTotallyComplex K]
    {h : ℝ → ℂ} (hh : IsQSWeight h) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ,
      3 / 2 + 2 * (j : ℝ) ≤ u.re → u.re ≤ 7 / 2 + 2 * (j : ℝ) →
      2 ≤ |u.im| →
      ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h u‖ ≤ C / u.im ^ 2 := by
  let k₁ : ℕ := 2 * j + 2
  let k₂ : ℕ := j + 1
  let E₁ : ℕ := 2 * InfinitePlace.nrComplexPlaces K * (k₁ + 1)
  let E₂ : ℕ := 2 * InfinitePlace.nrComplexPlaces K
  let A : ℕ := E₁ + E₂ + 2
  let α : ℝ := 5 / 4 + j
  let β : ℝ := 9 / 4 + j
  obtain ⟨C₁, hC₁, hR₁⟩ := qsC3CancelAux_qs_ratio_shift_right_C3d (K := K) k₁
  obtain ⟨C₂, hC₂, hR₂⟩ := qsC3CancelAux_qs_ratio_shift_left_C3d (K := K) k₂
  obtain ⟨CR, hCR, hRwide⟩ := QSP2.exists_ratio_poly_wide (K := K)
  obtain ⟨Cφ, hφ⟩ := QSP2.qsPhiH_decay hh A α β
  let C : ℝ := 1 + C₁ * C₂ * (CR + 1) * |Cφ| * 2 ^ (E₁ + E₂ + A)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u hu₁ hu₂ huim
  have hk₁ : (k₁ : ℝ) = 2 * (j : ℝ) + 2 := by norm_num [k₁]
  have hk₂ : (k₂ : ℝ) = (j : ℝ) + 1 := by norm_num [k₂]
  have ht : 0 < |u.im| := by linarith
  let v : ℂ := u - (k₁ : ℂ)
  have hvim : v.im = u.im := by simp [v]
  have hvre : v.re = u.re - (k₁ : ℝ) := by simp [v]
  have hvlow : -1 / 2 ≤ v.re := by rw [hvre, hk₁]; linarith
  have hvhigh : v.re ≤ 3 / 2 := by rw [hvre, hk₁]; linarith
  have hR₁' : ‖qsGammaRatio K u‖ ≤ C₁ * (1 + |u.im|) ^ E₁ := by
    have hv := hR₁ v hvlow hvhigh (by rw [hvim]; linarith)
    have hmove : v + (k₁ : ℂ) = u := by dsimp [v, k₁]; ring
    calc
      ‖qsGammaRatio K u‖ = ‖qsGammaRatio K (v + (k₁ : ℂ))‖ := by rw [hmove]
      _ ≤ C₁ * (1 + |v.im|) ^ E₁ := by simpa [E₁, k₁] using hv
      _ = C₁ * (1 + |u.im|) ^ E₁ := by rw [hvim]
  let s : ℂ := (1 - u) / 2
  have hsim : s.im = -u.im / 2 := by simp [s]
  have hslarge : 1 ≤ |s.im| := by
    rw [hsim, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let w : ℂ := s + (k₂ : ℂ)
  have hwim : w.im = s.im := by simp [w]
  have hwre : w.re = s.re + (k₂ : ℝ) := by simp [w]
  have hsre : s.re = (1 - u.re) / 2 := by simp [s]
  have hwlow : -1 / 2 ≤ w.re := by rw [hwre, hsre, hk₂]; nlinarith
  have hwhigh : w.re ≤ 3 / 2 := by rw [hwre, hsre, hk₂]; nlinarith
  have hwlarge : 1 / 2 ≤ |w.im| := by rw [hwim]; linarith
  have hR₂' : ‖qsGammaRatio K s‖ ≤ C₂ * (CR + 1) * (1 + |u.im|) ^ E₂ := by
    have hleft := hR₂ s hslarge
    have hright := hRwide w hwlow hwhigh hwlarge
    have him_le : |w.im| ≤ |u.im| := by
      rw [hwim, hsim, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow : (1 + |w.im|) ^ E₂ ≤ (1 + |u.im|) ^ E₂ :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      ‖qsGammaRatio K s‖ ≤ C₂ * ‖qsGammaRatio K w‖ := hleft
      _ ≤ C₂ * (CR * (1 + |w.im|) ^ E₂) :=
        mul_le_mul_of_nonneg_left hright (le_of_lt hC₂)
      _ ≤ C₂ * ((CR + 1) * (1 + |u.im|) ^ E₂) := by
        have hinner : CR * (1 + |w.im|) ^ E₂ ≤
            (CR + 1) * (1 + |u.im|) ^ E₂ := by
          calc
            _ ≤ CR * (1 + |u.im|) ^ E₂ :=
              mul_le_mul_of_nonneg_left hpow hCR
            _ ≤ (CR + 1) * (1 + |u.im|) ^ E₂ := by
              exact mul_le_mul_of_nonneg_right (by linarith [hCR]) (by positivity)
        exact mul_le_mul_of_nonneg_left hinner (le_of_lt hC₂)
      _ = C₂ * (CR + 1) * (1 + |u.im|) ^ E₂ := by ring
  let wp : ℂ := (1 + u) / 2
  have hwpre : α ≤ wp.re := by
    dsimp [α, wp]
    simp
    linarith
  have hwpupper : wp.re ≤ β := by
    dsimp [β, wp]
    simp
    linarith
  have hwpim : 1 ≤ |wp.im| := by
    dsimp [wp]
    simp
    rw [abs_div, abs_two]
    linarith
  have hphi := hφ wp hwpre hwpupper hwpim
  have hphi' : ‖QSP2.qsPhiH h wp‖ ≤ |Cφ| / (|u.im| / 2) ^ A := by
    have him : |wp.im| = |u.im| / 2 := by
      dsimp [wp]
      simp [abs_div, abs_two]
    have hphiAbs : ‖QSP2.qsPhiH h wp‖ ≤ |Cφ| / |wp.im| ^ A :=
      hphi.trans (div_le_div_of_nonneg_right (le_abs_self Cφ) (by positivity))
    rw [him] at hphiAbs
    exact hphiAbs
  have hbase : (1 + |u.im|) ≤ 2 * |u.im| := by linarith
  have hpoly : (1 + |u.im|) ^ (E₁ + E₂) ≤
      2 ^ (E₁ + E₂) * |u.im| ^ (E₁ + E₂) := by
    calc
      _ ≤ (2 * |u.im|) ^ (E₁ + E₂) :=
        pow_le_pow_left₀ (by positivity) hbase _
      _ = _ := by rw [mul_pow]
  have hscaled : |Cφ| / (|u.im| / 2) ^ A =
      |Cφ| * 2 ^ A / |u.im| ^ A := by
    rw [div_pow]
    have hu0 : |u.im| ^ A ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp [hu0]
  have hnormD :
      ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h u‖ ≤
        (1 / 2 : ℝ) * C₁ * (C₂ * (CR + 1)) * |Cφ| *
          (1 + |u.im|) ^ (E₁ + E₂) / (|u.im| / 2) ^ A := by
    have huimne : u.im ≠ 0 := by
      intro hz
      rw [hz] at huim
      norm_num at huim
    rw [qsC3CancelAux_caseBDualDext_ratio_C3d (K := K) (h := h) u huimne]
    rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc
      (1 / 2 : ℝ) * ‖qsGammaRatio K u‖ * ‖qsGammaRatio K s‖ *
          ‖QSP2.qsPhiH h wp‖
        ≤ (1 / 2 : ℝ) * (C₁ * (1 + |u.im|) ^ E₁) *
          (C₂ * (CR + 1) * (1 + |u.im|) ^ E₂) *
            (|Cφ| / (|u.im| / 2) ^ A) := by
              gcongr
      _ = _ := by ring
  have htail :
      (1 / 2 : ℝ) * C₁ * (C₂ * (CR + 1)) * |Cφ| *
          (1 + |u.im|) ^ (E₁ + E₂) / (|u.im| / 2) ^ A
        ≤ C / |u.im| ^ 2 := by
    let P : ℝ := (1 / 2 : ℝ) * C₁ * (C₂ * (CR + 1)) * |Cφ|
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hA : E₁ + E₂ + 2 = A := rfl
    have hratio : (1 + |u.im|) ^ (E₁ + E₂) / (|u.im| / 2) ^ A ≤
        2 ^ (E₁ + E₂ + A) / |u.im| ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (1 + |u.im|) ^ (E₁ + E₂) * |u.im| ^ 2
          ≤ 2 ^ (E₁ + E₂) * |u.im| ^ (E₁ + E₂) * |u.im| ^ 2 :=
            mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
        _ = 2 ^ (E₁ + E₂) * |u.im| ^ A := by
          calc
            _ = 2 ^ (E₁ + E₂) * (|u.im| ^ (E₁ + E₂) * |u.im| ^ 2) := by ring
            _ = 2 ^ (E₁ + E₂) * |u.im| ^ (E₁ + E₂ + 2) := by rw [← pow_add]
            _ = 2 ^ (E₁ + E₂) * |u.im| ^ A := by rw [hA]
        _ = 2 ^ (E₁ + E₂ + A) * (|u.im| / 2) ^ A := by
          rw [div_pow]
          field_simp
          rw [pow_add]
          ring
    have hconst : P * 2 ^ (E₁ + E₂ + A) ≤ C := by
      calc
        P * 2 ^ (E₁ + E₂ + A) =
            (1 / 2 : ℝ) *
              (C₁ * C₂ * (CR + 1) * |Cφ| * 2 ^ (E₁ + E₂ + A)) := by
                dsimp [P]
                ring
        _ ≤ 1 + C₁ * C₂ * (CR + 1) * |Cφ| * 2 ^ (E₁ + E₂ + A) := by
          have hp : 0 ≤ C₁ * C₂ * (CR + 1) * |Cφ| * 2 ^ (E₁ + E₂ + A) := by positivity
          nlinarith
        _ = C := by dsimp [C]
    calc
      _ = P * ((1 + |u.im|) ^ (E₁ + E₂) / (|u.im| / 2) ^ A) := by
        dsimp [P]
        ring
      _ ≤ P * (2 ^ (E₁ + E₂ + A) / |u.im| ^ 2) :=
        mul_le_mul_of_nonneg_left hratio hP
      _ = (P * 2 ^ (E₁ + E₂ + A)) / |u.im| ^ 2 := by ring
      _ ≤ C / |u.im| ^ 2 :=
        div_le_div_of_nonneg_right hconst (by positivity)
  calc
    ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h u‖ ≤
        (1 / 2 : ℝ) * C₁ * (C₂ * (CR + 1)) * |Cφ| *
          (1 + |u.im|) ^ (E₁ + E₂) / (|u.im| / 2) ^ A := hnormD
    _ ≤ C / |u.im| ^ 2 := htail
    _ = C / u.im ^ 2 := by rw [sq_abs]



end ArtinPrimitiveRoots.A2
