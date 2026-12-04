import ArtinPrimitiveRoots.Sieve.RoughDensity
import ArtinPrimitiveRoots.TypeII.Rough

open Set

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Sieve

private theorem roughDensity_diag_simple {t : ℝ}
    (htlo : 2 / 5 ≤ t) :
    roughDensity t (1 - t) = 1 / (1 - t) := by
  have htpos : 0 < t := by linarith
  have hcut : 1 - t < (2 : ℝ) * t := by linarith
  rw [b_density_sol.roughDensity_eq_sum_range_of_lt_mul htpos (by norm_num) hcut]
  simp [roughDensityTerm, Finset.sum_range_succ]

theorem roughDensityDiagonalContinuous {b : ℝ} (hb : 0 < b)
    (hbhalf : b < 1 / 2) :
    ContinuousOn (fun t : ℝ => roughDensity t (1 - t) / t)
      (Set.Icc b (1 / 2)) := by
  let f : ℝ → ℝ := fun t => roughDensity t (1 - t)
  have hrecip : ContinuousOn (fun t : ℝ => (1 - t)⁻¹)
      (Set.Icc b (1 / 2)) := by
    convert (continuousOn_const.sub continuousOn_id).inv₀ (s := Set.Icc b (1 / 2)) ?_ using 1
    · ext t
      rfl
    · intro t ht
      have ht' := Set.mem_Icc.mp ht
      have htOne : t < 1 := by linarith [ht'.2]
      apply ne_of_gt
      change 0 < 1 - t
      linarith [htOne]
  by_cases hlo : b < 2 / 5
  · let A : Set ℝ := Set.Icc b (2 / 5)
    let B : Set ℝ := Set.Icc (2 / 5) (1 / 2)
    have hA : ContinuousOn f A := by
      have hmap : ContinuousOn (fun t : ℝ => (t, 1 - t)) A := by
        exact continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)
      have hmaps : Set.MapsTo (fun t : ℝ => (t, 1 - t)) A
          {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
        intro t ht
        simp only [A, Set.mem_Icc] at ht
        exact ⟨lt_of_lt_of_le hb ht.1, by linarith⟩
      have h := ArtinPrimitiveRoots.TypeII.Rough.density_regularity.1.comp
        hmap hmaps
      simpa [f, A, Function.comp_def] using h
    have hBformula : Set.EqOn f (fun t => (1 - t)⁻¹) B := by
      intro t ht
      change roughDensity t (1 - t) = (1 - t)⁻¹
      simpa [one_div] using roughDensity_diag_simple (Set.mem_Icc.mp ht).1
    have hBbase : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) B := by
      apply hrecip.mono
      intro t ht
      exact ⟨le_trans (by linarith : b ≤ 2 / 5) (Set.mem_Icc.mp ht).1,
        (Set.mem_Icc.mp ht).2⟩
    have hB : ContinuousOn f B := hBbase.congr hBformula
    have hB' : ContinuousOn (fun t : ℝ => f t / t) B := by
      apply hB.div continuousOn_id
      intro t ht
      have ht' := Set.mem_Icc.mp ht
      apply ne_of_gt
      change 0 < t
      linarith [ht'.1]
    have hA' : ContinuousOn (fun t : ℝ => f t / t) A := by
      apply hA.div continuousOn_id
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le hb (Set.mem_Icc.mp ht).1)
    have hclosedA : IsClosed A := isClosed_Icc
    have hclosedB : IsClosed B := isClosed_Icc
    have hunion : Set.Icc b (1 / 2) = A ∪ B := by
      ext t
      simp only [A, B, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨hlt, hrt⟩
        by_cases h : t ≤ 2 / 5
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨le_of_not_ge h, hrt⟩
      · rintro (⟨hlt, hmid⟩ | ⟨hmid, hrt⟩)
        · exact ⟨hlt, hmid.trans (by norm_num)⟩
        · exact ⟨(le_of_lt hlo).trans hmid, hrt⟩
    rw [hunion]
    exact hA'.union_of_isClosed hB' hclosedA hclosedB
  · have hbcut : 2 / 5 ≤ b := le_of_not_gt hlo
    have hformula : Set.EqOn f (fun t => (1 - t)⁻¹) (Set.Icc b (1 / 2)) := by
      intro t ht
      change roughDensity t (1 - t) = (1 - t)⁻¹
      simpa [one_div] using roughDensity_diag_simple
        (hbcut.trans (Set.mem_Icc.mp ht).1)
    have hcont : ContinuousOn f (Set.Icc b (1 / 2)) :=
      hrecip.congr hformula
    have hcont' : ContinuousOn (fun t => f t / t) (Set.Icc b (1 / 2)) := by
      apply hcont.div continuousOn_id
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le hb (Set.mem_Icc.mp ht).1)
    simpa [f] using hcont'

end PrimitiveRootPrimes
