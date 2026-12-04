import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part011

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_seedExpCoeff_contDiffOn
    (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hb : ContDiffOn ℝ ∞ b (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (hell : ContDiffOn ℝ ∞ ell (ArtinPrimitiveRoots.A1.Spec.posSet F)) :
    ∀ n (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F) k,
      ContDiffOn ℝ ∞ (seedAux_seedExpCoeff b ell n v k) (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
  intro n
  induction n with
  | zero =>
      intro v k
      by_cases hk : k = 0
      · simp [seedAux_seedExpCoeff, hk, hb]
      · simpa [seedAux_seedExpCoeff, hk] using
          (contDiffOn_const : ContDiffOn ℝ ∞
            (fun _ : ArtinPrimitiveRoots.A1.Spec.Coord F => (0 : ℂ))
            (ArtinPrimitiveRoots.A1.Spec.posSet F))
  | succ n ih =>
      intro v k
      let vt : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F := fun i => v i.succ
      have hc : ContDiffOn ℝ ∞ (seedAux_seedExpCoeff b ell n vt k)
          (ArtinPrimitiveRoots.A1.Spec.posSet F) := ih vt k
      have hcd : ContDiffOn ℝ ∞
          (fun p => fderiv ℝ (seedAux_seedExpCoeff b ell n vt k) p (v 0))
          (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
        have h : ContDiffOn ℝ ∞ (fderiv ℝ (seedAux_seedExpCoeff b ell n vt k))
            (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
          hc.fderiv_of_isOpen (m := ∞) (seedAux_posSet_isOpen (F := F)) (by simp)
        exact h.clm_apply contDiffOn_const
      have held : ContDiffOn ℝ ∞
          (fun p => fderiv ℝ ell p (v 0)) (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
        have h : ContDiffOn ℝ ∞ (fderiv ℝ ell) (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
          hell.fderiv_of_isOpen (m := ∞) (seedAux_posSet_isOpen (F := F)) (by simp)
        exact h.clm_apply contDiffOn_const
      by_cases hk : k = 0
      · simpa [seedAux_seedExpCoeff, vt, hk] using hcd
      · have hprev : ContDiffOn ℝ ∞
            (seedAux_seedExpCoeff b ell n vt (k - 1))
            (ArtinPrimitiveRoots.A1.Spec.posSet F) := ih vt (k - 1)
        simpa [seedAux_seedExpCoeff, vt, hk] using hcd.add (held.mul hprev)

theorem seedAux_seedExpCoeff_eq_zero_of_gt
    (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ) :
    ∀ n (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F) k
      (p : ArtinPrimitiveRoots.A1.Spec.Coord F),
      n < k → seedAux_seedExpCoeff b ell n v k p = 0 := by
  intro n
  induction n with
  | zero =>
      intro v k p hk
      simp [seedAux_seedExpCoeff, Nat.ne_of_gt hk]
  | succ n ih =>
      intro v k p hk
      let vt : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F := fun i => v i.succ
      have hk0 : k ≠ 0 := by omega
      have hkn : n < k := by omega
      have hkle : n < k - 1 := by omega
      have hc : seedAux_seedExpCoeff b ell n vt k = 0 := by
        funext x
        exact ih vt k x hkn
      have hp : seedAux_seedExpCoeff b ell n vt (k - 1) p = 0 := by
        exact ih vt (k - 1) p (by omega)
      simp [seedAux_seedExpCoeff, vt, hk0, hc, hp]

def seedAux_seedExpPoly (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (n : ℕ) (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F)
    (a : ℂ) (p : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a ^ k * seedAux_seedExpCoeff b ell n v k p

theorem seedAux_seedExpCoeff_shift_sum (c : ℕ → ℂ) (a d : ℂ) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), a ^ k *
        (if k = 0 then 0 else d * c (k - 1))) =
        a * d * (∑ k ∈ Finset.range n, a ^ k * c k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      rw [ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, pow_succ]
      ring

theorem seedAux_seedComplexExp_comp_fderiv
    (ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hell : ContDiffOn ℝ ∞ ell (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (a : ℂ) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (v : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    fderiv ℝ (fun x => Complex.exp (a * ell x)) p v =
      Complex.exp (a * ell p) * a * fderiv ℝ ell p v := by
  have hEllAt := hell.contDiffAt
    (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
  have hEllDiff : DifferentiableAt ℝ ell p := hEllAt.differentiableAt (by simp)
  have hArgDiff : DifferentiableAt ℝ (fun x => a * ell x) p :=
    (differentiableAt_const a).mul hEllDiff
  have hArgDeriv : fderiv ℝ (fun x => a * ell x) p = a • fderiv ℝ ell p :=
    fderiv_fun_const_smul hEllDiff a
  have hArg : HasFDerivAt (fun x => a * ell x) (a • fderiv ℝ ell p) p := by
    convert hArgDiff.hasFDerivAt using 1
    exact hArgDeriv.symm
  have hExp : HasFDerivAt Complex.exp
      (Complex.exp (a * ell p) • (1 : ℂ →L[ℝ] ℂ)) (a * ell p) := by
    have h := (Complex.hasDerivAt_exp (a * ell p)).hasFDerivAt.restrictScalars ℝ
    have heq :
        ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (a * ell p))) =
        Complex.exp (a * ell p) • (1 : ℂ →L[ℝ] ℂ) := by
      ext z
      simp [ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [heq] at h
    exact h
  have hcomp := hExp.comp p hArg
  have hcompFderiv : fderiv ℝ (fun x => Complex.exp (a * ell x)) p =
      (Complex.exp (a * ell p) • (1 : ℂ →L[ℝ] ℂ)).comp
        (a • fderiv ℝ ell p) := by
    simpa only [Function.comp_def] using hcomp.fderiv
  rw [hcompFderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
theorem seedAux_seedExpPoly_succ
    (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hb : ContDiffOn ℝ ∞ b (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (hell : ContDiffOn ℝ ∞ ell (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (n : ℕ) (v : Fin (n + 1) → ArtinPrimitiveRoots.A1.Spec.Coord F)
    (a : ℂ) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) :
    seedAux_seedExpPoly b ell (n + 1) v a p =
      fderiv ℝ (fun x => seedAux_seedExpPoly b ell n (Fin.tail v) a x) p (v 0) +
        a * fderiv ℝ ell p (v 0) * seedAux_seedExpPoly b ell n (Fin.tail v) a p := by
  let vt : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F := Fin.tail v
  let c : ℕ → ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ :=
    fun k => seedAux_seedExpCoeff b ell n vt k
  let d : ℂ := fderiv ℝ ell p (v 0)
  have hsplit :
      (∑ k ∈ Finset.range (n + 2), a ^ k *
        (fderiv ℝ (c k) p (v 0) + if k = 0 then 0 else d * c (k - 1) p)) =
      (∑ k ∈ Finset.range (n + 2), a ^ k * fderiv ℝ (c k) p (v 0)) +
        (∑ k ∈ Finset.range (n + 2), a ^ k *
          (if k = 0 then 0 else d * c (k - 1) p)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have htop : c (n + 1) = 0 := by
    funext x
    exact seedAux_seedExpCoeff_eq_zero_of_gt b ell n vt (n + 1) x (by omega)
  have hfirst :
      (∑ k ∈ Finset.range (n + 2), a ^ k * fderiv ℝ (c k) p (v 0)) =
        fderiv ℝ (fun x => seedAux_seedExpPoly b ell n vt a x) p (v 0) := by
    rw [Finset.sum_range_succ]
    have hlast : fderiv ℝ (c (n + 1)) p (v 0) = 0 := by
      rw [htop]
      simp
    have hderiv :
        fderiv ℝ (fun x => ∑ k ∈ Finset.range (n + 1), a ^ k * c k x) p =
          ∑ k ∈ Finset.range (n + 1), fderiv ℝ (fun x => a ^ k * c k x) p := by
      apply fderiv_fun_sum
      intro k hk
      have hck : ContDiffOn ℝ ∞ (c k) (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
        seedAux_seedExpCoeff_contDiffOn b ell hb hell n vt k
      have hAt := hck.contDiffAt
        (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
      have hconst : DifferentiableAt ℝ
          (fun _ : ArtinPrimitiveRoots.A1.Spec.Coord F => a ^ k) p := by fun_prop
      exact hconst.mul (hAt.differentiableAt (by simp))
    have hpoint (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        fderiv ℝ (fun x => a ^ k * c k x) p (v 0) =
          a ^ k * fderiv ℝ (c k) p (v 0) := by
      have hck : ContDiffOn ℝ ∞ (c k) (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
        seedAux_seedExpCoeff_contDiffOn b ell hb hell n vt k
      have hAt := hck.contDiffAt
        (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun g : ArtinPrimitiveRoots.A1.Spec.Coord F →L[ℝ] ℂ => g (v 0))
          (fderiv_fun_const_smul (hAt.differentiableAt (by simp)) (a ^ k))
    have hpolyfun :
        (fun x => seedAux_seedExpPoly b ell n vt a x) =
          (fun x => ∑ k ∈ Finset.range (n + 1), a ^ k * c k x) := by
      funext x
      rfl
    rw [hpolyfun, hderiv]
    have happly :
        (∑ k ∈ Finset.range (n + 1), fderiv ℝ (fun x => a ^ k * c k x) p) (v 0) =
          ∑ k ∈ Finset.range (n + 1), fderiv ℝ (fun x => a ^ k * c k x) p (v 0) := by
      simp
    rw [happly]
    have hsumEq :
        (∑ k ∈ Finset.range (n + 1), a ^ k * fderiv ℝ (c k) p (v 0)) =
          ∑ k ∈ Finset.range (n + 1), fderiv ℝ (fun x => a ^ k * c k x) p (v 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (hpoint k hk).symm
    rw [← hsumEq, hlast]
    simp
  have hsecond := seedAux_seedExpCoeff_shift_sum (fun k => c k p) a d (n + 1)
  change (∑ k ∈ Finset.range (n + 2), a ^ k *
      (fderiv ℝ (c k) p (v 0) + if k = 0 then 0 else d * c (k - 1) p)) =
    fderiv ℝ (fun x => seedAux_seedExpPoly b ell n vt a x) p (v 0) +
      (a * d) * (∑ k ∈ Finset.range (n + 1), a ^ k * c k p)
  rw [hsplit, hfirst, hsecond]



end ArtinPrimitiveRoots.Proofs.spec_seed_p
