/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthLongReturn
import Submission.Record.OneNinthCyclicClosure

namespace OAI.QuantitativeVanDerWaerden

open AnchoredPatterns Filter
open scoped BigOperators Classical

noncomputable section

/-- The error in the grid count can be kept instead of weakened to one half. -/
theorem sharp_long_block_regular_card {D h B : ℕ} (hh : 0 < h) (hB : 0 < B)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < η)
    (hperiod : ∀ i ∈ rotating, B ≤ h / Nat.gcd h (a i)) :
    (1 - (D : ℝ) * (4 * η + 1 / (B : ℝ))) * h ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating, η ≤ rho (Y z i)).card : ℝ) := by
  let bad : Fin D → Finset (Fin h) := fun i =>
    Finset.univ.filter fun z => rho (Y z i) < η
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hcount : ∀ i ∈ rotating, ((bad i).card : ℝ) ≤
      (h : ℝ) * (4 * η + 1 / (B : ℝ)) := by
    intro i hi
    let grid : Finset (Fin h) := Finset.univ.filter fun z =>
      rho (y i + (z.val : ℝ) * (a i : ℝ) / h) < 2 * η
    have hsubset : bad i ⊆ grid := by
      intro z hz
      have hbad : rho (Y z i) < η := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        nonregular_implies_grid_near hh z (hpath i hi z) (hdrift i hi) hbad⟩
    have hcard : ((bad i).card : ℝ) ≤ (grid.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    have hgrid : (grid.card : ℝ) ≤
        (h : ℝ) * (4 * η + 1 / (h / Nat.gcd h (a i) : ℕ)) :=
      rational_grid_rho_count_le h (a i) hh (y i) η hη
    have hperiodR : (B : ℝ) ≤ (h / Nat.gcd h (a i) : ℕ) := by
      exact_mod_cast hperiod i hi
    have hrec := one_div_le_one_div_of_le hBpos hperiodR
    exact (hcard.trans hgrid).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h))
  have hunion : ((rotating.biUnion bad).card : ℝ) ≤ (D : ℝ) *
      ((h : ℝ) * (4 * η + 1 / (B : ℝ))) := by
    calc
      _ ≤ ∑ i ∈ rotating, ((bad i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := rotating) (t := bad)
      _ ≤ ∑ _i ∈ rotating, (h : ℝ) * (4 * η + 1 / (B : ℝ)) := Finset.sum_le_sum hcount
      _ = (rotating.card : ℝ) * ((h : ℝ) * (4 * η + 1 / (B : ℝ))) := by simp
      _ ≤ _ := by
        have hcard : (rotating.card : ℝ) ≤ D := by
          exact_mod_cast (show rotating.card ≤ D by simpa using rotating.card_le_univ)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsplit : ((Finset.univ \ rotating.biUnion bad).card : ℝ) +
      ((rotating.biUnion bad).card : ℝ) = h := by
    exact_mod_cast (show (Finset.univ \ rotating.biUnion bad).card +
      (rotating.biUnion bad).card = h by
        simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (rotating.biUnion bad)))
  rw [regular_positions_eq_complement]
  linarith [show (1 - (D : ℝ) * (4 * η + 1 / (B : ℝ))) * h =
      (h : ℝ) - D * (h * (4 * η + 1 / (B : ℝ))) by ring]

/-- The logarithm-squared factor in the inherited dilation yields the exact
regular-grid scale required by the sharp outer test. -/
theorem eventually_oneNinth_sharp_denominator :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, 1000000000 * s.D ≤ shortRunCodeScale k := by
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually_ge_atTop 31623
  filter_upwards [hlog] with k hk
  intro s
  have hc : 31623 ≤ ⌈Real.log (k : ℝ)⌉₊ := by
    exact_mod_cast hk.trans (Nat.le_ceil _)
  rw [shortRunCodeScale, ← s.hD, mul_comm 1000000000]
  exact Nat.mul_le_mul_left _ ((by decide : 1000000000 ≤ 31623 ^ 2).trans (Nat.pow_le_pow_left hc 2))

/-- All non-stationary coordinates have reduced denominator above the full
run-code cutoff, not just above its fixed multiple-of-dimension corollary. -/
theorem oneNinth_moving_denominator_gt_cutoff {k h : ℕ}
    (s : OneNinthPrimeScale k) (hh : 0 < h) (hmax : h ≤ 2 * k) (t : Fin s.D → Fin h)
    (i : Fin s.D) (hi : ¬ stationary (oneNinthSourceDilation k) t i) :
    shortRunCodeScale k < h / Nat.gcd h (oneNinthSourceDilation k * (t i).val) := by
  rcases reducedDenominator_eq_one_or_gt_of_primary_parts
      (h₀ := shortRunCodeScale k) (L := oneNinthSourceDilation k)
      (t := (t i).val) hh
      (fun p hp hp0 => primary_part_dvd_dilation
        (h₀ := shortRunCodeScale k) (M := k) hp hp0 hh hmax) with hOne | hBig
  · exfalso
    apply hi
    unfold stationary
    let m := oneNinthSourceDilation k * (t i).val
    have hg : (h / Nat.gcd h m) * Nat.gcd h m = h :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left h m)
    change h / Nat.gcd h m = 1 at hOne
    rw [hOne, one_mul] at hg
    change h ∣ m
    conv_lhs => rw [← hg]
    exact Nat.gcd_dvd_right h m
  · exact hBig

/-- At the sharp scale at least `199999999/200000000` of every full return block is
regular. This does not require a heavy position in the block. -/
theorem oneNinth_sharp_regular_card {k h : ℕ} (s : OneNinthPrimeScale k)
    (hh : 0 < h) (hmax : h ≤ 2 * k) (hD : 0 < s.D)
    (hcut : 1000000000 * s.D ≤ shortRunCodeScale k) (R : Realization s.D) (t : Fin s.D → Fin h)
    (hnear : ∀ i, ¬ stationary (oneNinthSourceDilation k) t i →
      |R.v i| < 1 / (1000000000 * (s.D : ℝ))) :
    (199999999 / 200000000 : ℝ) * h ≤
      ((regularPositions (1 / (1000000000 * (s.D : ℝ))) R (oneNinthSourceDilation k) t).card : ℝ) := by
  let lam := oneNinthSourceDilation k
  let η : ℝ := 1 / (1000000000 * (s.D : ℝ))
  let rotating : Finset (Fin s.D) := Finset.univ.filter fun i => ¬ stationary lam t i
  have hregular := sharp_long_block_regular_card (B := 1000000000 * s.D) hh (by omega) rotating
    (fun z i => secondPath R lam t z i) R.y R.v (fun i => lam * (t i).val)
    η (by dsimp [η]; positivity)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hcut.trans (oneNinth_moving_denominator_gt_cutoff s hh hmax t i
      (Finset.mem_filter.mp hi).2).le)
  have hpositions : regularPositions η R lam t =
      Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
      η ≤ rho (secondPath R lam t z i)) := by
    ext z
    simp [regularPositions, regular, rotating]
  have hDR : (0 : ℝ) < s.D := by exact_mod_cast hD
  have heq : (1 - (s.D : ℝ) * (4 * η + 1 / ((1000000000 * s.D : ℕ) : ℝ))) = 199999999 / 200000000 := by
    dsimp [η]
    push_cast
    field_simp
    ring
  rw [heq, ← hpositions] at hregular
  exact hregular

abbrev OneNinthSharpLabel {k : ℕ} (s : OneNinthPrimeScale k) :=
  FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label

/-- Integral heavy threshold for the sharp route, independent of the short
family's existing threshold and run-code scale. -/
def oneNinthSharpThreshold (k : ℕ) : ℕ := ⌈(k : ℝ) ^ (3355443199 / 3355443200 : ℝ)⌉₊

def oneNinthSharpHeavy {k : ℕ} {L : Type*} [DecidableEq L]
    (M : ℕ) (word : Fin k → L) (j : Fin k) : Prop :=
  k < M * (Finset.univ.filter fun z => word z = word j).card

instance {k : ℕ} {L : Type*} [DecidableEq L] (M : ℕ) (word : Fin k → L) :
    DecidablePred (oneNinthSharpHeavy M word) := fun _ => inferInstanceAs (Decidable (_ < _))

/-- Test the light positions outside the full blocks containing heavy points.
At gap zero there are no full blocks, so this is all light positions. -/
def oneNinthSharpOutside {k : ℕ} {L : Type*} [DecidableEq L]
    (M h : ℕ) (word : Fin k → L) : Finset (Fin k) :=
  BlockCoverage.lightPositions (oneNinthSharpHeavy M word) \
    BlockCoverage.blockUnion k h (BlockCoverage.usedBlocks k h (oneNinthSharpHeavy M word))

/-- Sharp block balance transports to the actual indices, using the inherited
relative-width argument for each heavy anchor and exact cyclic block labels. -/
theorem oneNinth_sharp_return_blocks {k M j h : ℕ}
    (s : OneNinthPrimeScale k) (color : OneNinthSharpLabel s → Bool)
    {a d : CyclicGroup s.q s.D} {beta : OneNinthSharpLabel s}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M (oneNinthSourceUniformCount_pos s) a d beta j h)
    (hM : 0 < M) (hMsmall : 32 * M ≤ k) (hk : 1000000001 ≤ k) (hDk : s.D ≤ k)
    (hcut : 1000000000 * s.D ≤ shortRunCodeScale k) (hnd : ¬ h ∣ oneNinthSourceDilation k)
    (hbalance : ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k), ∀ (t : Fin s.D → Fin h)
      (R : Realization s.D), EligibleRealization (oneNinthSourceUniformCount s)
        (oneNinthSourceUniformCount_pos s) s.mesh (1 / (1000000000 * (s.D : ℝ)))
        (oneNinthSourceDilation k) t R → ∀ c : Bool,
      (1677721599/3355443200 : ℝ) * (regularPositions (1 / (1000000000 * (s.D : ℝ))) R
        (oneNinthSourceDilation k) t).card ≤
        (((regularPositions (1 / (1000000000 * (s.D : ℝ))) R (oneNinthSourceDilation k) t).filter
          fun z => color (fullLabel (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s)
            s.mesh R (oneNinthSourceDilation k) t z) = c).card : ℝ)) :
    let word := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) a d
    ∀ b ∈ BlockCoverage.usedBlocks k h (oneNinthSharpHeavy M word), ∀ c : Bool,
      (335544318122278401/671088640000000000 : ℝ) * h ≤
        (BlockCoverage.blockColorCount k h (fun z => color (word z)) c b : ℝ) := by
  let hU := oneNinthSourceUniformCount_pos s
  have hq : 0 < s.q := by have := s.two_le; omega
  have hh : 0 < h := R.gap_pos
  have hMR : (32 : ℝ) * M ≤ k := by exact_mod_cast hMsmall
  have hgap := R.gap_le
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hgapR : (h : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hgap
  have hkR : (1000000001 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hDR : (s.D : ℝ) ≤ k := by exact_mod_cast hDk
  have hD : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  have hHP := s.mesh.H_pos
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkH : (k : ℝ) * s.mesh.H = 1 / (k : ℝ) := by
    rw [hH]
    field_simp
  have hkHsmall : (k : ℝ) * s.mesh.H < 1 / 2 := by
    rw [hkH, div_lt_iff₀ hkpos]
    linarith
  let u (i : Fin s.D) := xRep s.q s.D (a + (j + h) • d) i - xRep s.q s.D (a + j • d) i
  let v (i : Fin s.D) := yRep s.q s.D (oneNinthSourceDilation k) (a + (j + h) • d) i -
    yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i
  obtain ⟨t, hprimitive, hX, hY⟩ := R.exists_fin_return_path hq
  have hwidth : 1 / (oneNinthSourceUniformCount s : ℝ) ≤ s.mesh.H := by
    have hlam : (1 : ℝ) ≤ oneNinthSourceDilation k := by
      exact_mod_cast Nat.succ_le_of_lt (dilation_pos (shortRunCodeScale k) k)
    simp only [hH, oneNinthSourceUniformCount, Nat.cast_mul, Nat.cast_pow]
    exact one_div_le_one_div_of_le (pow_pos hkpos 2) (le_mul_of_one_le_right (by positivity) hlam)
  have hfirst (i : Fin s.D) : |u i| ≤ 1 / (oneNinthSourceUniformCount s : ℝ) :=
    literalFullLabel_same_first_distance s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (R.end_label.trans R.start_label.symm) i
  have hscale : 2 * (h : ℝ) * (1 / (oneNinthSourceUniformCount s : ℝ)) < 1 := by
    calc
      _ ≤ 2 * (h : ℝ) * s.mesh.H := by gcongr
      _ ≤ 2 * (k : ℝ) * s.mesh.H := by gcongr; linarith
      _ < 1 := by linarith
  have hrotating (i : Fin s.D) : |v i| ≤ s.mesh.H := by
    refine (R.y_rate i).trans ((div_le_iff₀ hkpos).mpr ?_)
    simpa only [mul_comm s.mesh.H (k : ℝ)] using
      mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le
  have hnear (i : Fin s.D) : |v i| < 1 / (1000000000 * (s.D : ℝ)) := by
    refine (hrotating i).trans_lt ?_
    rw [hH]
    apply one_div_lt_one_div_of_lt (by positivity)
    have hprod := mul_nonneg hkpos.le (show (k : ℝ) - 1000000001 ≥ 0 by linarith)
    nlinarith
  have hcoef : 2 * (M : ℝ) / (k : ℝ) ≤ 1 / 16 := by
    apply (div_le_iff₀ hkpos).mpr
    linarith
  have hseparate : 4 * (M : ℝ) * s.mesh.H < 1 := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le).trans_lt
      (by linarith)
  have hsmall : 2 * s.mesh.H + 4 * (M : ℝ) * s.mesh.H / (h : ℝ) < 1 := by
    have hdiv : 4 * (M : ℝ) * s.mesh.H / (h : ℝ) ≤ (k : ℝ) * s.mesh.H := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < h)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le).trans
        (le_mul_of_one_le_right (by positivity) hhR)
    have htwo : 2 * s.mesh.H ≤ (k : ℝ) * s.mesh.H :=
      mul_le_mul_of_nonneg_right (by linarith) hHP.le
    linarith
  have hheavy := R.every_heavy_relative_width hq hM (by omega) hwidth hseparate hsmall
  have hmax : h ≤ 2 * k := by omega
  have hperiodmem : h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k) := by
    refine Finset.mem_Ioc.mpr ⟨?_, hmax⟩
    by_contra hn
    exact hnd (short_period_dvd_dilation hh (Nat.le_of_not_gt hn) hmax)
  dsimp only
  intro b hb c
  obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks ..).mp hb
  let lam := oneNinthSourceDilation k
  let A := CyclicBlockLabels.cyclicBlockRealization s.q s.D lam k h a d u v b
  have hlabels (z : Fin h) : oneNinthFullLabelWord s s.mesh lam
      (oneNinthSourceUniformCount s) hU a d (BlockCoverage.blockIndex k h b z) =
      fullLabel (oneNinthSourceUniformCount s) hU s.mesh A lam t z := by
    simpa only [oneNinthFullLabelWord, ← nsmul_eq_mul] using
      CyclicBlockLabels.literalFullLabel_block_eq s.mesh s.q s.D lam
        (oneNinthSourceUniformCount s) k h hU hh a d u v t
        (fun z _ i => hX z i) (fun z _ i => hY z i) b z
  have hanchorWidth : ∀ i, stationary lam t i → |A.v i| ≤ (2 * (M : ℝ) / (k : ℝ)) *
      s.mesh.width (s.mesh.meshLabel (secondPath A lam t anchor i)) := by
    intro i _
    have hi : s.mesh.meshLabel
        (yRep s.q s.D lam (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
        s.mesh.meshLabel (secondPath A lam t anchor i) := by
      have hl := congrArg (fun L => L.2 i) (hlabels anchor)
      simpa only [oneNinthFullLabelWord, ← nsmul_eq_mul, literalFullLabel, fullLabel] using hl
    rw [← hi]
    apply hheavy _ _ i
    apply (div_lt_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).2
    rw [mul_comm]
    unfold oneNinthSharpHeavy at hanchor
    simp only [oneNinthFullLabelWord, ← nsmul_eq_mul] at hanchor
    exact_mod_cast hanchor
  have heligible := heavy_long_block_eligible_at_four_dimension_1000000000 (oneNinthSourceUniformCount s)
    hU s.mesh A lam t hh hD hprimitive hfirst hscale (fun i _ => hrotating i) (fun i _ => hnear i)
    (fun i hi => (oneNinth_moving_denominator_gt_four_dimension s hh hmax (by omega) t i hi).le)
    anchor M k hcoef hanchorWidth
  have hreg := oneNinth_sharp_regular_card s hh hmax hD hcut A t (fun i _ => hnear i)
  have hc := hbalance h hperiodmem t A heligible c
  rw [CyclicBlockLabels.blockColorCount_eq_local]
  change _ ≤ ((Finset.univ.filter fun z : Fin h =>
    color (oneNinthFullLabelWord s s.mesh lam (oneNinthSourceUniformCount s) hU a d
      (BlockCoverage.blockIndex k h b z)) = c).card : ℝ)
  simp only [hlabels]
  have hsub : ((regularPositions (1 / (1000000000 * (s.D : ℝ))) A lam t).filter fun z =>
      color (fullLabel (oneNinthSourceUniformCount s) hU s.mesh A lam t z) = c) ⊆
      Finset.univ.filter (fun z => color (fullLabel (oneNinthSourceUniformCount s) hU s.mesh A lam t z) = c) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hsubR := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
  linarith

end

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
