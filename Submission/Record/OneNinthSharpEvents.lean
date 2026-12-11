/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthSharpCoverage
import Submission.Record.OneNinthSharpScales

namespace OAI.QuantitativeVanDerWaerden

open AnchoredPatterns Filter FiniteProbability
open scoped BigOperators Classical

noncomputable section

private theorem sharp_sum_incident_split {I J L : Type*} [Fintype I] [Fintype J] [DecidableEq L]
    (s : I → Finset L) (t : J → Finset L) (z : I → ℝ) (w : J → ℝ) (b : L) :
    (∑ i ∈ Finset.univ.filter (fun i : I ⊕ J => b ∈ Sum.elim s t i), Sum.elim z w i) =
      (∑ i ∈ Finset.univ.filter (fun i => b ∈ s i), z i) +
      (∑ j ∈ Finset.univ.filter (fun j => b ∈ t j), w j) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem sharp_exp_half {A : ℝ} (hA : Real.log 2 ≤ A) : Real.exp (-A) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have hh : (2 : ℝ) ≤ Real.exp A := calc
    _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hA
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hh

private theorem sharp_lll_margin {A B l : ℝ} (h : Real.log 2 + 2 * l * B ≤ A) :
    2 * Real.exp (-(2 * A)) ≤ Real.exp (-A) * Real.exp (-2 * (l * B)) := by
  have hv : 2 ≤ Real.exp (A - 2 * (l * B)) := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (A - 2 * (l * B)) * Real.exp (-(2 * A)) :=
      mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem sharp_pattern_tail {L : Type*} [Fintype L] [DecidableEq L] (S : Finset L) :
    prob (bernoulliWeight (1 / 2)) (weightedBad S (fun _ => 1) (1 / 3355443200)) ≤
      2 * Real.exp (-(2 * ((S.card : ℝ) / 11258999068426240000))) := by
  convert weightedBad_tail S (fun _ => 1) (1 / 3355443200) 1
    (by norm_num) (by norm_num) (fun _ _ => by norm_num) using 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_one]
  congr 2
  ring

private theorem sharp_pattern_balance {L : Type*} [Fintype L] [DecidableEq L] (S : Finset L)
    (color : L → Bool) (h : color ∉ weightedBad S (fun _ => 1) (1 / 3355443200)) (c : Bool) :
    (1677721599/3355443200 : ℝ) * S.card ≤ ((S.filter fun b => color b = c).card : ℝ) := by
  have hh := light_weight_color_gt S (fun _ => 1) (1 / 3355443200) color h c
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  linarith

private theorem sharp_local_incident {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    (support : I → Finset L) (period : I → ℕ) (periods : Finset ℕ) (countBound : ℕ → ℕ)
    (hperiod : ∀ i, period i ∈ periods) (hsize : ∀ i, period i ≤ 2 * (support i).card)
    (hcount : ∀ b h,
      (Finset.univ.filter (fun i => b ∈ support i ∧ period i = h)).card ≤ countBound h) (b : L) :
    (∑ i ∈ Finset.univ.filter (fun i => b ∈ support i), Real.exp (-((support i).card : ℝ) / 11258999068426240000)) ≤
      ∑ h ∈ periods, (countBound h : ℝ) * Real.exp (-(h : ℝ) / 22517998136852480000) := by
  let incident := Finset.univ.filter (fun i => b ∈ support i)
  have hmap : ∀ i ∈ incident, period i ∈ periods := fun i _ => hperiod i
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum
  intro h _
  have hcard : (incident.filter (fun i => period i = h)).card ≤ countBound h := by
    simpa only [incident, Finset.filter_filter] using hcount b h
  calc
    _ ≤ ∑ _i ∈ incident.filter (fun i => period i = h), Real.exp (-(h : ℝ) / 22517998136852480000) := by
      apply Finset.sum_le_sum
      intro i hi
      have hih := (Finset.mem_filter.mp hi).2
      have hle : (h : ℝ) ≤ 2 * (support i).card := by
        rw [← hih]
        exact_mod_cast hsize i
      exact Real.exp_le_exp.mpr (by linarith)
    _ = ((incident.filter (fun i => period i = h)).card : ℝ) *
        Real.exp (-(h : ℝ) / 22517998136852480000) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le

private abbrev SharpOutsideIndex {k : ℕ} {L : Type*} [DecidableEq L]
    (words : Finset (Fin k → L)) :=
  {i : ↥words × Fin (2 * k + 1) //
    (1 / 3355443200 : ℝ) * k ≤ (oneNinthSharpOutside (oneNinthSharpThreshold k) i.2.val i.1.val).card}

set_option maxHeartbeats 0 in
/-- All four compatible tests, on one and the same assignment of outer bits:
legacy global rows, sharp eligible supports, sharp exterior positions, and
inherited eligible short words. Sharp eligible supports also imply the legacy
quarter test, so no second coloring or transfer of short avoidance is used. -/
theorem exists_oneNinthSharpOuter_of_budgets {k : ℕ} (s : OneNinthPrimeScale k)
    (hkLarge : 22517998136852480000 ≤ k) (hrow : (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1)
    (hrowBudget : ∀ T : ℕ, (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((k * T : ℕ) : ℝ) * Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) ≤ 1 / (8 * k))
    (hlocalBudget : (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
      (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) * Real.exp (-(h : ℝ) / 22517998136852480000)) ≤ 1 / (8 * k))
    (houtBudget : ∀ T : ℕ, (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((2 * (k : ℝ) + 1) * (T : ℝ)) * Real.exp (-(oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000) ≤ 1 / (8 * k))
    (hthird : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) ≤
        Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000))
    (hthirdScalar : 8 * (k : ℝ) * Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) ≤ 1)
    (hmS : 2 + Real.log 2 ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000)
    (hmO : 2 + Real.log 2 ≤ (oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000) :
    ∃ o : OneNinthOuterChoice s, OneNinthShortAvoids s o ∧
      OneNinthSharpPatterns s o.color ∧ OneNinthSharpOutsideAvoids s o := by
  let L := OneNinthSharpLabel s
  let n := oneNinthSourceUniformCount s
  let hn := oneNinthSourceUniformCount_pos s
  let lam := oneNinthSourceDilation k
  let eta : ℝ := 1 / (1000000000 * (s.D : ℝ))
  let periods := Finset.Ioc (shortRunCodeScale k) (2 * k)
  have hk : 0 < k := by omega
  have hD : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hM : 0 < oneNinthSharpThreshold k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hMs : 0 < shortRunCodeScale k := by
    have hlog : 0 ≤ Real.log 2 := by positivity
    have hs : (0 : ℝ) < shortRunCodeScale k := by linarith
    exact_mod_cast hs
  obtain ⟨words, hwords, hcard⟩ := exists_oneNinth_source_fullLabelWord_family s
  have hcardR : (words.card : ℝ) ≤ oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal, oneNinthSourceUniformCount, oneNinthSourceDilation]
    exact_mod_cast hcard
  let B : ℝ := 1 / (2 * (k : ℝ))
  let T : ℝ := 1 / (8 * (k : ℝ))
  let AO : ℝ := (oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000
  let AS : ℝ := (shortRunCodeScale k : ℝ) / 22517998136852480000
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB : B ≤ 1 / 500 := by
    dsimp [B]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh : (500 : ℝ) ≤ k := by exact_mod_cast (show 500 ≤ k by omega)
    linarith
  have hBk : 2 * (k : ℝ) * B = 1 := by dsimp [B]; field_simp
  have hBT : (T + T) + (T + T) ≤ B := by dsimp [B, T]; ring_nf; rfl
  have hlarge (l : ℕ) (hl : l ≤ k) : 2 * (l : ℝ) * B ≤ 1 := by
    rw [← hBk]
    have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl
    gcongr
  let G := OuterWordTests.TestIndex (k / 2) words
  let P := EligiblePatternTests.TestIndex (D := s.D) n hn s.mesh eta lam periods
  let O := SharpOutsideIndex words
  let S := {w : Fin k → L // IsEligibleActualShortWord s.mesh (n := n) (M := k / 2)
      (Ms := shortRunCodeScale k) (D := s.D) (k := k) (h₀ := 2 * k) (hn := hn) (1 / 2 : ℝ) w}
  let gs : G → Finset L := OuterWordTests.support (k / 2) (by omega) (by omega) words
  let ps : P → Finset L := EligiblePatternTests.support
  let os (i : O) := oneNinthSharpOutside (oneNinthSharpThreshold k) i.val.2.val i.val.1.val
  let ow (i : O) : Fin k → L := i.val.1.val
  let ss (i : S) := lightSupport i.val (shortRunCodeScale k)
  let support : (G ⊕ P) ⊕ (O ⊕ S) → Finset L := Sum.elim (Sum.elim gs ps)
    (Sum.elim (fun i => (os i).image (ow i)) ss)
  let gz (i : G) := Real.exp (-((gs i).card : ℝ) / 32)
  let pz (i : P) := Real.exp (-((ps i).card : ℝ) / 11258999068426240000)
  let z : (G ⊕ P) ⊕ (O ⊕ S) → ℝ := Sum.elim (Sum.elim gz pz)
    (Sum.elim (fun _ => Real.exp (-AO)) (fun _ => Real.exp (-AS)))
  let bad : (G ⊕ P) ⊕ (O ⊕ S) → Finset (L → Bool) := Sum.elim
    (Sum.elim (fun i => fairBalancingBad (gs i)) (fun i => weightedBad (ps i) (fun _ => 1) (1 / 3355443200)))
    (Sum.elim (fun i => weightedBad ((os i).image (ow i)) (sharpPositionWeight (ow i) (os i)) (1 / 3355443200))
      (fun i => shortBad i.val (shortRunCodeScale k) (1 / 3355443200)))
  have hPsize (i : P) : (shortRunCodeScale k : ℝ) / 22517998136852480000 ≤ ((ps i).card : ℝ) / 11258999068426240000 := by
    have hh := (Finset.mem_Ioc.mp (EligiblePatternTests.period_mem i)).1.le
    have hl := EligiblePatternTests.period_le_two_support_card i
    have hp : shortRunCodeScale k ≤ 2 * (ps i).card := hh.trans hl
    have hpR : (shortRunCodeScale k : ℝ) ≤ 2 * (ps i).card := by exact_mod_cast hp
    linarith
  have hGsize (i : G) : (100 : ℝ) ≤ (gs i).card :=
    hrow.trans (OuterWordTests.support_card_real_lower ..)
  have hdep (i : (G ⊕ P) ⊕ (O ⊕ S)) : DependsOn (support i) (bad i) := by
    rcases i with (i | i) | (i | i)
    · exact fairBalancingBad_depends _
    · exact weightedBad_depends _ _ _
    · exact weightedBad_depends _ _ _
    · exact weightedBad_depends _ _ _
  have hz (i : (G ⊕ P) ⊕ (O ⊕ S)) : 0 < z i := by
    rcases i with (i | i) | (i | i) <;> exact Real.exp_pos _
  have hzhalf (i : (G ⊕ P) ⊕ (O ⊕ S)) : z i ≤ 1 / 2 := by
    rcases i with (i | i) | (i | i)
    · exact (outer_weight_lt_half (hGsize i)).le
    · change Real.exp (-((ps i).card : ℝ) / 11258999068426240000) ≤ 1 / 2
      rw [neg_div]
      exact sharp_exp_half (by linarith [hPsize i])
    · exact sharp_exp_half (A := AO) (by dsimp [AO]; linarith)
    · exact sharp_exp_half (A := AS) (by dsimp [AS]; linarith)
  have hGinc (β : L) : ∑ i ∈ Finset.univ.filter (fun i : G => β ∈ gs i), gz i ≤ T :=
    (OuterWordTests.incident_weight_le (k / 2) (by omega) (by omega) words β).trans
      (hrowBudget words.card hcardR)
  have hPinc (β : L) : ∑ i ∈ Finset.univ.filter (fun i : P => β ∈ ps i), pz i ≤ T := by
    have hthrough (h : ℕ) (hh : h ∈ periods) (β : L) :
        (through (h := h) n hn s.mesh eta lam β).card ≤ (16000000005 * s.D * h) ^ (14 * s.D) :=
      card_through_le_1000000000 _ hn s.mesh lam β hD (by have := (Finset.mem_Ioc.mp hh).1; omega)
    exact (sharp_local_incident ps EligiblePatternTests.period periods
      (fun h => (16000000005 * s.D * h) ^ (14 * s.D)) EligiblePatternTests.period_mem
      EligiblePatternTests.period_le_two_support_card
      (EligiblePatternTests.incident_card_le_of_through _ hthrough) β).trans hlocalBudget
  have hOinc (β : L) : ∑ i ∈ Finset.univ.filter (fun i : O => β ∈ (os i).image (ow i)),
      Real.exp (-AO) ≤ T := by
    have hc : Fintype.card O ≤ words.card * (2 * k + 1) := by
      calc
        _ ≤ Fintype.card (↥words × Fin (2 * k + 1)) := Fintype.card_le_of_injective _ Subtype.val_injective
        _ = _ := by simp
    have hc' := (Finset.card_le_univ (Finset.univ.filter (fun i : O => β ∈ (os i).image (ow i)))).trans hc
    have hcR : (((Finset.univ.filter (fun i : O => β ∈ (os i).image (ow i))).card) : ℝ) ≤
        (2 * (k : ℝ) + 1) * words.card := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using hc' : _ ≤ (2 * k + 1) * words.card)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcR (Real.exp_pos _).le).trans (by simpa only [AO, T, neg_div] using houtBudget words.card hcardR)
  have hSinc (β : L) : ∑ i ∈ Finset.univ.filter (fun i : S => β ∈ ss i), Real.exp (-AS) ≤ T := by
    have hcoord : ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ≤
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k := by
      unfold ShortPeriodIncidence.coordinateBudget
      gcongr
      exact Nat.div_le_self _ _
    have hT : (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ^ (2 * s.D) : ℕ) : ℝ) ≤
          Real.exp (AS / 2) := by
      have hh := Nat.mul_le_mul_left ((2 * k + 1) * (2 * k) ^ s.D * k)
        (Nat.pow_le_pow_left hcoord (2 * s.D))
      have hr := (Nat.cast_le (α := ℝ)).2 hh
      apply hr.trans
      convert hthird using 1
      congr 1
      dsimp [AS]
      ring
    have hgeom := actual_short_incident_weight (Ms := shortRunCodeScale k)
      (fun i : S => i.val) Subtype.val_injective (fun i => i.property.1)
      (fun _ => Real.exp (-AS)) (Real.exp (-AS)) (Real.exp_pos _).le (fun _ => le_rfl) β
    refine hgeom.trans ((mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    have heq : AS / 2 + -AS = -(shortRunCodeScale k : ℝ) / 45035996273704960000 := by dsimp [AS]; ring
    rw [heq]
    exact (le_div_iff₀ (by positivity)).2 (by nlinarith [hthirdScalar])
  have hinc (β : L) : ∑ i ∈ Finset.univ.filter (fun i => β ∈ support i), z i ≤ B := by
    have hleft := sharp_sum_incident_split gs ps gz pz β
    have hright := sharp_sum_incident_split (fun i => (os i).image (ow i)) ss
      (fun _ => Real.exp (-AO)) (fun _ => Real.exp (-AS)) β
    have hsplit := sharp_sum_incident_split (Sum.elim gs ps)
      (Sum.elim (fun i => (os i).image (ow i)) ss) (Sum.elim gz pz)
      (Sum.elim (fun _ => Real.exp (-AO)) (fun _ => Real.exp (-AS))) β
    change (∑ i ∈ Finset.univ.filter (fun i => β ∈ support i), z i) = _ at hsplit
    rw [hsplit, hleft, hright]
    exact (add_le_add (add_le_add (hGinc β) (hPinc β)) (add_le_add (hOinc β) (hSinc β))).trans hBT
  have hmargin' (i : (G ⊕ P) ⊕ (O ⊕ S)) : prob (bernoulliWeight (1 / 2)) (bad i) ≤
      z i * Real.exp (-2 * ((support i).card * B)) := by
    rcases i with (i | i) | (i | i)
    · exact (fair_balancing_tail _).trans (by
        have hnG : 100 ≤ (gs i).card := by exact_mod_cast hGsize i
        have hh := fair_balancing_margin_of_incident_budget hnG hB
        change _ ≤ Real.exp (-((gs i).card : ℝ) / 32) * Real.exp (-2 * ((gs i).card * B))
        rw [neg_div, ← mul_assoc]
        simpa only [neg_div] using hh)
    · have hBp : 2 * B ≤ 1 / 22517998136852480000 := by
        dsimp [B]
        rw [show 2 * (1 / (2 * (k : ℝ))) = 1 / k by field_simp]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hkLarge)
      change prob _ _ ≤ Real.exp (-((ps i).card : ℝ) / 11258999068426240000) * Real.exp (-2 * ((ps i).card * B))
      rw [neg_div]
      exact (sharp_pattern_tail (ps i)).trans (sharp_lll_margin (B := B) (l := (ps i).card) (by
        have hab := mul_le_mul_of_nonneg_right hBp (Nat.cast_nonneg (α := ℝ) (ps i).card)
        have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith [hPsize i]))
    · have hcardO : ((os i).image (ow i)).card ≤ k :=
        Finset.card_image_le.trans (by simpa using (os i).card_le_univ)
      exact (oneNinth_sharp_outside_tail hk hM (ow i) i.property).trans
        (sharp_lll_margin (A := AO) (B := B) (l := ((os i).image (ow i)).card)
          (by have hh := hlarge _ hcardO; dsimp [AO]; linarith))
    · have hel := i.property.2
      rw [← light_positions_count] at hel
      have htail := shortBad_tail i.val hk hMs (1 / 3355443200) (1 / 2) (by norm_num) hel
      have heq : 2 * (1 / 3355443200 : ℝ) ^ 2 * (1 / 2) * (shortRunCodeScale k : ℝ) = 2 * AS := by
        dsimp [AS]
        ring
      rw [heq] at htail
      exact htail.trans (sharp_lll_margin (A := AS) (B := B) (l := (ss i).card) (by
        have hh := hlarge _ (lightSupport_card_le i.val (shortRunCodeScale k))
        dsimp [AS, ss]
        linarith))
  obtain ⟨color, hcolor⟩ := fair_exists_of_support_margins support bad z hdep hz hzhalf B hinc hmargin'
  have hglob : ∀ w ∈ words, k ≤ 10 * (OuterWordTests.lightPositions (k / 2) w).card → ∀ b,
      (OuterWordTests.lightPositions (k / 2) w).card ≤
        4 * ((OuterWordTests.lightPositions (k / 2) w).filter (fun j => color (w j) = b)).card :=
    OuterWordTests.supports_balance_words (k / 2) (by omega) (by omega) words color
      (fun i b => (not_mem_fairBalancingBad_iff (gs i) color).mp (hcolor (.inl (.inl i))) b)
  have hpat : OneNinthSharpPatterns s color := by
    intro h hh t R hR b
    let p := recordedWord n hn s.mesh eta R lam t
    have hp : (t, p) ∈ eligiblePairs n hn s.mesh eta lam :=
      (mem_eligiblePairs n hn s.mesh eta lam (t, p)).mpr ⟨R, hR, rfl⟩
    let i : P := ⟨⟨h, hh⟩, ⟨(t, p), hp⟩⟩
    have hc := sharp_pattern_balance (ps i) color (hcolor (.inl (.inr i))) b
    change (1677721599/3355443200 : ℝ) * (RecordedSupport.support p).card ≤
      (((RecordedSupport.support p).filter fun β => color β = b).card : ℝ) at hc
    rw [RecordedSupport.support_card_eq p hR.recordedWord_labelsInjective,
      RecordedSupport.support_color_card_eq p hR.recordedWord_labelsInjective] at hc
    simpa only [p, recordedWord_regularPositions_eq, recordedWord_coloredPositions_eq] using hc
  let o : OneNinthOuterChoice s := ⟨words, color, hwords, hcard, ⟨hglob, by
    intro h hh t R hR b
    have hc := hpat h hh t R hR b
    have hr : (0 : ℝ) ≤ ((regularPositions eta R lam t).card : ℝ) := by positivity
    change (regularPositions eta R lam t).card ≤
      4 * ((regularPositions eta R lam t).filter fun z => color (fullLabel n hn s.mesh R lam t z) = b).card
    exact_mod_cast (show ((regularPositions eta R lam t).card : ℝ) ≤ 4 *
      (((regularPositions eta R lam t).filter fun z => color (fullLabel n hn s.mesh R lam t z) = b).card : ℝ)
      by linarith)⟩⟩
  refine ⟨o, ?_, hpat, ?_⟩
  · intro w hw
    exact hcolor (.inr (.inr ⟨w, hw⟩))
  · intro w hw h hh
    dsimp only
    intro hS
    let i : O := ⟨(⟨w, hw⟩, ⟨h, by omega⟩), hS⟩
    exact hcolor (.inr (.inl i))

end

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
