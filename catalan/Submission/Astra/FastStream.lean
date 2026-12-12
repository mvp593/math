/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.KernelCap
import Submission.CatalanMeasure.GenD.Signed.RouteI.FreeRowCap0
namespace Astra.Res
noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped Interval
open CatalanMeasure.GenD.Signed.RouteI FreeRowCap0 CapFields CapFields.CapSource CapSourceData MarkedSourceBound MarkedSourceTail MarkedPilot
open CatalanMeasure.Signed.ChebSquare
set_option maxHeartbeats 2500000
theorem fast_HN_abs_le {N : ℕ} (hN : 202 ≤ N) (θ φ : ℝ) :
    |HN N φ θ| ≤ (42/25) / N * kap N |sth φ - sth θ| := by
  have e : sth φ - sth θ = Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2) := by
    unfold sth
    have ea : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
    have eb : (θ - φ) / 2 = θ / 2 - φ / 2 := by ring
    rw [ea, eb, Real.sin_add, Real.sin_sub]
    have a1 := Real.sin_sq_add_cos_sq (θ / 2)
    have a2 := Real.sin_sq_add_cos_sq (φ / 2)
    nlinarith
  have h1 : |sth φ - sth θ| ≤ |Real.sin ((θ + φ) / 2)| := by
    rw [e, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |sth φ - sth θ| ≤ |Real.sin ((θ - φ) / 2)| := by
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have b1 := sharp hN h1
  have b2 := sharp hN h2
  unfold HN
  refine (abs_add_le _ _).trans ?_
  have : (42/25) / (N : ℝ) * kap N |sth φ - sth θ| =
      21/25 * kap N |sth φ - sth θ| / N + 21/25 * kap N |sth φ - sth θ| / N := by ring
  rw [this]
  exact add_le_add b1 b2
theorem fast_seg_tail {N : ℕ} (hN : 202 ≤ N) {t φ lo hi : ℝ} (ht : t = sth φ) (h2 : 2 ≤ lo)
    (hlt : lo < hi) :
    |∫ θ in Th lo..Th hi, HN N φ θ * dbet θ| ≤
      (42/25) / N * ∫ θ in Th lo..Th hi, kap N |t - sth θ| * dbet θ := by
  have hab := Th_lt h2 hlt
  have ml := Th_mem h2
  have mh := Th_mem (h2.trans hlt.le)
  have hsub : Icc (Th lo) (Th hi) ⊆ Ico 0 π := fun θ hθ =>
    ⟨ml.1.trans hθ.1, lt_of_le_of_lt hθ.2 mh.2⟩
  have cd : ContinuousOn dbet (Icc (Th lo) (Th hi)) := continuousOn_dbet.mono hsub
  have c1 : ContinuousOn (fun θ => HN N φ θ * dbet θ) (Icc (Th lo) (Th hi)) :=
    (HN_continuous N φ).continuousOn.mul cd
  have ck : Continuous fun θ => kap N |t - sth θ| :=
    (kap_continuous N).comp (continuous_abs.comp (continuous_const.sub sth_continuous))
  have c2 : ContinuousOn (fun θ => kap N |t - sth θ| * dbet θ) (Icc (Th lo) (Th hi)) :=
    ck.continuousOn.mul cd
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
  refine intervalIntegral.integral_mono_on hab.le
    (c1.abs.intervalIntegrable_of_Icc hab.le)
    ((continuousOn_const.mul c2).intervalIntegrable_of_Icc hab.le) ?_
  intro θ hθ
  have hm := hsub hθ
  rw [abs_mul, abs_of_nonneg (dbet_nonneg hm.1 hm.2), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (dbet_nonneg hm.1 hm.2)
  have := fast_HN_abs_le hN θ φ
  rwa [← ht] at this

/-- **The direct stream** with the bounded-variation tail: no boundary series. -/
theorem fast_dir_stream {N : ℕ} (hN : 202 ≤ N) {P : List Seg} {E : List (ℝ × ℝ)} (hA : Atoms P E)
    (hP : ∀ g ∈ P, 2 ≤ g.lo ∧ g.lo < g.hi) (hE : ∀ e ∈ E, 2 ≤ e.1) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) :
    |pint P (fun y => Real.log |t - YCell.physX y|) -
        ∑ k ∈ Finset.range (N + 1), evS P (Adir k) * basis k (2 * t - 1)| ≤
      (42/25) / N * dirV N P E t := by
  set φ := Real.arccos (2 * t - 1) with hφ
  have ht : t = sth φ := by
    have := two_sth_sub φ
    rw [hφ, Real.cos_arccos (by linarith) (by linarith), ← hφ] at this
    linarith
  set B : ℝ → ℝ := fun y => HN N φ (Th y) * bet (Th y) with hB
  rw [list_eq]
  have e1 : (P.map fun g => g.rho * ((∫ y in g.lo..g.hi, Real.log |t - YCell.physX y|) -
      ∑ k ∈ Finset.range (N + 1), (Adir k g.hi - Adir k g.lo) * basis k (2 * t - 1))) =
      P.map fun g => g.rho * (B g.hi - B g.lo) -
        g.rho * ∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ := by
    refine List.map_congr_left fun g hg => ?_
    obtain ⟨a, b⟩ := hP g hg
    rw [← seg_Rdir_eq a b h0 h1 N, seg_direct ht a b]
    simp only [hB]
    ring
  have e2 : ∀ l : List Seg, (l.map fun g => g.rho * (B g.hi - B g.lo) -
        g.rho * ∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ).sum =
      evS l B - (l.map fun g => g.rho * ∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ).sum := by
    intro l
    induction l with
    | nil => simp [evS]
    | cons g l ih =>
      simp only [evS, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring
  rw [e1, e2, hA B]
  have b1 : |evE E B| ≤ (42/25) / N *
      (E.map fun e => |e.2| * (kap N |t - YCell.physX e.1| * bet (Th e.1))).sum := by
    rw [← List.sum_map_mul_left]
    refine abs_list_sum_le _ _ _ fun e he => ?_
    have hy := hE e he
    have m := Th_mem hy
    have hb := bet_nonneg m.1 m.2
    simp only [hB]
    rw [abs_mul, abs_mul, abs_of_nonneg hb]
    have hH := fast_HN_abs_le hN (Th e.1) φ
    rw [← ht, sth_Th hy] at hH
    have := mul_le_mul_of_nonneg_right hH hb
    calc |e.2| * (|HN N φ (Th e.1)| * bet (Th e.1))
        ≤ |e.2| * ((42/25) / N * kap N |t - YCell.physX e.1| * bet (Th e.1)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have b2 : |(P.map fun g => g.rho * ∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ).sum| ≤ (42/25) / N *
      (P.map fun g => |g.rho| * ∫ θ in Th g.lo..Th g.hi, kap N |t - sth θ| * dbet θ).sum := by
    rw [← List.sum_map_mul_left]
    refine abs_list_sum_le _ _ _ fun g hg => ?_
    obtain ⟨a, b⟩ := hP g hg
    have := fast_seg_tail hN ht a b
    rw [abs_mul]
    calc |g.rho| * |∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ|
        ≤ |g.rho| * ((42/25) / N * ∫ θ in Th g.lo..Th g.hi, kap N |t - sth θ| * dbet θ) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  unfold dirV
  rw [mul_add]
  calc |-evE E B - _| ≤ |evE E B| + |(P.map fun g => g.rho *
        ∫ θ in Th g.lo..Th g.hi, HN N φ θ * dbet θ).sum| := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg]
    _ ≤ _ := add_le_add b1 b2

theorem fast_dir_close {N : ℕ} (hN : 1 ≤ N) (hbig : 202 ≤ N) {P : List Seg} {E : List (ℝ × ℝ)} (hA : Atoms P E)
    (hP : ∀ g ∈ P, 2 ≤ g.lo ∧ g.lo < g.hi) (hE : ∀ e ∈ E, 2 ≤ e.1) {dP : ℕ} {Sc : ℤ}
    (hdP : 0 < dP) (hSc : 0 < Sc) {mom : List ℤ} (hlen : mom.length = N + 2) {Em : ℝ} (hEm : 0 ≤ Em)
    (hm : ∀ n ≤ N + 1, |sT E n - (mom.getD n 0 : ℝ) / Sc| ≤ Em)
    {h0 : ℝ} (hh0 : 0 ≤ h0) {Hh Ih Gh Jh : ℤ}
    (e1 : |sH E 0 - (Hh : ℝ) / Sc| ≤ h0) (e2 : |sI E 0 - (Ih : ℝ) / Sc| ≤ h0)
    (e3 : |sG E 0 - (Gh : ℝ) / Sc| ≤ h0) (e4 : |sJ E 0 - (Jh : ℝ) / Sc| ≤ h0)
    {c0 : ℤ} {δ0 Mx : ℝ} (hc0 : |evS P (Adir 0) - (c0 : ℝ) / dP| ≤ δ0)
    (hV : ∀ t ∈ Ioc (0 : ℝ) 1, dirV N P E t ≤ Mx) :
    Close dP (fun t => pint P fun y => Real.log |t - YCell.physX y|)
      (c0 :: dirLoop (dP : ℤ) Sc 0 Hh Ih Gh Jh mom)
      ((42/25) / N * Mx + δ0 + (N : ℝ) * (1 / dP + (4 * (Bud.eJ ⟨h0, Em + 2 / Sc, N⟩) + (Em + 2 / Sc)))) := by
  intro t ht
  have hz : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdZ : (0 : ℤ) < (dP : ℤ) := by exact_mod_cast hdP
  have s := fast_dir_stream hbig hA hP hE ht.1 ht.2
  set b : Bud := ⟨h0, Em + 2 / Sc, N⟩ with hb
  have L := dirLoop_close (dirSeq E) hdZ hSc (b := b) hh0 rfl hEm mom 0 Hh Ih Gh Jh
    (by rw [hlen]; simp [hb]) (fun i hi => by
      have := hm i (by omega)
      simpa using this)
    (by simpa using e1) (by simpa using e2) (by simpa using e3) (by simpa using e4)
  set cs := dirLoop (dP : ℤ) Sc 0 Hh Ih Gh Jh mom with hcs
  have hl : cs.length = N := by rw [hcs, len_dirLoop, hlen]; simp
  have R := rawSum_close hdZ hz (A := fun k => evS P (Adir k))
    (e := 1 / dP + (4 * b.eJ + b.eK)) cs 1 (fun i hi => by
      have := L i hi
      rw [show 1 + i = i + 1 by omega, evS_Adir hA]
      simpa [Nat.add_comm] using this)
  rw [hl] at R
  rw [Finset.sum_range_succ'] at s
  simp only [rawSum_cons, basis_zero, mul_one]
  have hs : ∑ k ∈ Finset.range N, evS P (Adir (k + 1)) * basis (k + 1) (2 * t - 1) =
      ∑ i ∈ Finset.range N, evS P (Adir (1 + i)) * basis (1 + i) (2 * t - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm i 1]
  rw [hs] at s
  set S := ∑ i ∈ Finset.range N, evS P (Adir (1 + i)) * basis (1 + i) (2 * t - 1)
  set p := pint P fun y => Real.log |t - YCell.physX y|
  have ee : p - ((c0 : ℝ) * 1 + rawSum cs (0 + 1) (2 * t - 1)) / dP =
      (p - (S + evS P (Adir 0) * 1)) + (evS P (Adir 0) - (c0 : ℝ) / dP) +
        (S - rawSum cs 1 (2 * t - 1) / ((dP : ℤ) : ℝ)) := by
    push_cast
    ring
  have hVt := hV t ht
  have : (42/25) / (N : ℝ) * dirV N P E t ≤ (42/25) / N * Mx :=
    mul_le_mul_of_nonneg_left hVt (by positivity)
  simp only [mul_one] at ee
  simp only [basis_zero, mul_one] at s
  rw [ee]
  have a1 := abs_add_le ((p - (S + evS P (Adir 0))) + (evS P (Adir 0) - (c0 : ℝ) / dP))
    (S - rawSum cs 1 (2 * t - 1) / ((dP : ℤ) : ℝ))
  have a2 := abs_add_le (p - (S + evS P (Adir 0))) (evS P (Adir 0) - (c0 : ℝ) / dP)
  have hb' : b.eK = Em + 2 / Sc := rfl
  rw [← hb']
  linarith
theorem fast_own_stream {p : EPar} (h : p.OK) {N : ℕ} (hN : 1 ≤ N) (hbig : 202 ≤ N) (hIN : N + 2 = p.I * p.bs)
    {P : List Seg} {A : List Ev} (hA : Atoms P (A.map atomR))
    (hP : ∀ g ∈ P, 2 ≤ g.lo ∧ g.lo < g.hi) {q : LPar} {Dz : ℤ} (hDz : 0 < Dz) {ε1 ε2 δ g : ℚ}
    {E : List Ent} (hc : ownB q.kP p.D Dz ε1 ε2 δ A E = true) (hs : SeedOK q A g)
    (hb : (p.bs : ℝ) * (2 * ((ε1 : ℝ) + ε2) + 2 / p.D) ≤ 1)
    (hI : (p.I : ℝ) * (2 * ((p.bs : ℝ) * (2 * ((ε1 : ℝ) + ε2) + 2 / p.D)) + 2 / p.D) ≤ 1)
    (hη : etaOf p ((ε1 : ℝ) + ε2) ≤ 1) (hη0 : 0 ≤ etaOf p ((ε1 : ℝ) + ε2))
    (hg : ((E.map fun e => |e.1|).sum) * (2 * p.D ^ 2) < p.B / 2)
    {dP : ℕ} (hdP : 0 < dP) {Em h0 : ℝ}
    (hEm : (A.length : ℝ) * δ + (((E.map fun e => |e.1|).sum : ℤ) : ℝ) / Dz *
        etaOf p ((ε1 : ℝ) + ε2) ≤ Em) (hEm0 : 0 ≤ Em) (hg0 : (0 : ℝ) ≤ g)
    (hlg0 : 0 ≤ ln2Err q + lgErr q) (hEh : Em ≤ h0)
    (hl : (((A.map fun e => |e.2|).sum : ℚ) : ℝ) * (ln2Err q + lgErr q) +
      1 / ((Dz * p.D ^ 2 : ℤ) : ℝ) ≤ h0)
    (hν : (((A.map fun e => |e.2|).sum : ℚ) : ℝ) * (g : ℝ) + 1 / ((Dz * p.D ^ 2 : ℤ) : ℝ) ≤ h0)
    {c0 : ℤ} {δ0 Mx : ℝ} (hc0 : |evS P (Adir 0) - (c0 : ℝ) / dP| ≤ δ0)
    (hV : ∀ t ∈ Ioc (0 : ℝ) 1, dirV N P (A.map atomR) t ≤ Mx) :
    Close dP (fun t => pint P fun y => Real.log |t - YCell.physX y|)
      (dirList (dP : ℤ) (Dz * p.D ^ 2) c0 (moments p E) ((A.map fun e => e.2 * l2X q e).sum)
        ((A.map fun e => e.2 * nuX q.kP e).sum))
      ((42/25) / N * Mx + δ0 + (N : ℝ) * (1 / dP + (4 * (Bud.eJ ⟨h0, Em + 2 / ((Dz * p.D ^ 2 : ℤ) : ℝ), N⟩) +
        (Em + 2 / ((Dz * p.D ^ 2 : ℤ) : ℝ))))) := by
  have hS : 0 < Dz * p.D ^ 2 := by have := h.D_pos; positivity
  have hkeys : ∀ e ∈ A.map atomR, 2 ≤ e.1 := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have := hs.lg a ha
    simp only [lgOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact key_ge this.1.1.1.1
  have hm : ∀ n ≤ N + 1, |sT (A.map atomR) n - ((moments p E).getD n 0 : ℝ) /
      ((Dz * p.D ^ 2 : ℤ) : ℝ)| ≤ Em := fun n hn =>
    (own_mom h hDz hc hb hI hη hη0 hg (by omega)).trans hEm
  set Sc := Dz * p.D ^ 2 with hSc
  set lam := (A.map fun e => e.2 * l2X q e).sum
  set nu := (A.map fun e => e.2 * nuX q.kP e).sum
  have e2 : |sI (A.map atomR) 0 - ((⌊lam * Sc⌋ : ℤ) : ℝ) / Sc| ≤ h0 := by
    rw [sI0]
    have a := lam_close hs hlg0
    have b := floorSc (x := lam) hS
    refine le_trans ?_ hl
    have := abs_sub_le (evQ A fun y => Real.log (2 * YCell.physX y)) (lam : ℝ)
      (((⌊lam * Sc⌋ : ℤ) : ℝ) / Sc)
    linarith
  have e4 : |sJ (A.map atomR) 0 - ((⌊-nu * Sc⌋ : ℤ) : ℝ) / Sc| ≤ h0 := by
    rw [sJ0]
    have a := nu_close hs hg0
    have b := floorSc (x := -nu) hS
    refine le_trans ?_ hν
    have e : -(evQ A fun y => 1 / (2 * YCell.physX y)) - ((⌊-nu * Sc⌋ : ℤ) : ℝ) / Sc =
        -((evQ A fun y => 1 / (2 * YCell.physX y)) - (nu : ℝ)) +
          (((-nu : ℚ) : ℝ) - ((⌊-nu * Sc⌋ : ℤ) : ℝ) / Sc) := by
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have e1 : |sH (A.map atomR) 0 - ((moments p E).getD 1 0 : ℝ) / Sc| ≤ h0 := by
    rw [sH0]
    exact (hm 1 (by omega)).trans hEh
  have e3 : |sG (A.map atomR) 0 - ((⌊lam * Sc⌋ : ℤ) : ℝ) / Sc| ≤ h0 := by
    rw [sG0]
    exact e2
  have hlen : (moments p E).length = N + 2 := by rw [len_moments, hIN]
  have hh0 : 0 ≤ h0 := hEm0.trans hEh
  exact fast_dir_close hN hbig hA hP hkeys hdP hS hlen hEm0 hm hh0 e1 e2 e3 e4 hc0 hV

#print axioms fast_own_stream
end
end Astra.Res
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
