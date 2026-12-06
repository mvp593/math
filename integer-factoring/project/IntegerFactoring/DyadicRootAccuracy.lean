/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RootLogObservations
import IntegerFactoring.HelmertAccuracy
import IntegerFactoring.ProjectedLogRows
import Mathlib.Data.Nat.Size
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace IntegerFactoring

def polynomialRealValue (x : ℝ) (coeffs : List ℤ) : ℝ :=
  coeffs.foldr (fun a r => (a : ℝ) + x * r) 0

theorem polynomialRealValue_continuous (coeffs : List ℤ) : Continuous fun x => polynomialRealValue x coeffs := by
  induction coeffs with
  | nil => exact continuous_const
  | cons a rest ih => exact continuous_const.add (continuous_id.mul ih)

theorem clearedValue_real (x : ℤ) (d : ℕ) (coeffs : List ℤ) (hd : 0 < d) :
    (clearedValue x d coeffs : ℝ) = (d : ℝ) ^ coeffs.length * polynomialRealValue ((x : ℝ) / d) coeffs := by
  induction coeffs with
  | nil => simp [clearedValue, clearedHorner, polynomialRealValue]
  | cons a rest ih =>
    rw [clearedValue_cons]
    change (↑(a * (↑(d ^ (rest.length + 1)) : ℤ) + x * clearedValue x d rest) : ℝ) =
      (d : ℝ) ^ (rest.length + 1) * ((a : ℝ) + (x : ℝ) / d * polynomialRealValue ((x : ℝ) / d) rest)
    push_cast
    rw [ih, pow_succ]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    <;> ring

theorem validBracket_has_root {coeffs : List ℤ} {q : DyadicBracket} (h : validBracket coeffs q) :
    ∃ r : ℝ, r ∈ Set.Icc ((q.1 : ℝ) / q.2.2) ((q.2.1 : ℝ) / q.2.2) ∧ polynomialRealValue r coeffs = 0 := by
  obtain ⟨left, right, d⟩ := q
  obtain ⟨hd, horder, hs⟩ := h
  change 0 < d at hd
  change left ≤ right at horder
  let f := fun x => polynomialRealValue x coeffs
  let l := (left : ℝ) / (d : ℝ)
  let u := (right : ℝ) / (d : ℝ)
  change ∃ r, r ∈ Set.Icc l u ∧ f r = 0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (0 : ℝ) < (d : ℝ) ^ coeffs.length := pow_pos hd' _
  have hlu : l ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast horder) hd'.le
  have hneg (x : ℤ) (hx : clearedValue x d coeffs < 0) : f ((x : ℝ) / d) < 0 := by
    have ht : (clearedValue x d coeffs : ℝ) < 0 := by exact_mod_cast hx
    rw [clearedValue_real x d coeffs hd] at ht
    exact lt_of_not_ge (fun hn => (not_lt_of_ge (mul_nonneg hpow.le hn)) ht)
  have hpos (x : ℤ) (hx : 0 < clearedValue x d coeffs) : 0 < f ((x : ℝ) / d) := by
    have ht : 0 < (clearedValue x d coeffs : ℝ) := by exact_mod_cast hx
    rw [clearedValue_real x d coeffs hd] at ht
    exact (mul_pos_iff_of_pos_left hpow).mp ht
  have hc : ContinuousOn f (Set.Icc l u) := (polynomialRealValue_continuous coeffs).continuousOn
  rcases hs with ⟨_, hz⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
  · change clearedValue left d coeffs = 0 at hz
    have hzero : (clearedValue left d coeffs : ℝ) = 0 := by exact_mod_cast hz
    rw [clearedValue_real left d coeffs hd, mul_eq_zero] at hzero
    exact ⟨l, Set.left_mem_Icc.mpr hlu, hzero.resolve_left hpow.ne'⟩
  · exact intermediate_value_Icc hlu hc ⟨(hneg left hl).le, (hpos right hu).le⟩
  · exact intermediate_value_Icc' hlu hc ⟨(hneg right hu).le, (hpos left hl).le⟩

theorem markRootDistance_real (x : ℤ) (q : DyadicBracket) (hd : 0 < q.2.2) :
    let dist := markRootDistance x q
    (dist.1 : ℝ) / dist.2 = |(x : ℝ) - ((q.1 : ℝ) + (q.2.1 : ℝ)) / (2 * (q.2.2 : ℝ))| := by
  let d := 2 * q.2.2
  let z := x * Int.ofNat d - (q.1 + q.2.1)
  have hd' : (0 : ℝ) < d := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hd)
  have hz : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  change (z.natAbs : ℝ) / (d : ℝ) = _
  rw [hz, ← abs_of_pos hd', ← abs_div]
  congr 1
  dsimp only [z, d]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  have hden : (q.2.2 : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  <;> ring

/-- A point in a refined interval is also in the initial isolating interval. -/
theorem refineRootBracket_subset {coeffs : List Int} {slots : List Bool} {initial out : DyadicBracket}
    (hv : validBracket coeffs initial) (h : refineRootBracket coeffs slots initial = some out) :
    Set.Icc ((out.1 : ℝ) / out.2.2) ((out.2.1 : ℝ) / out.2.2) ⊆
      Set.Icc ((initial.1 : ℝ) / initial.2.2) ((initial.2.1 : ℝ) / initial.2.2) := by
  rw [refineRootBracket_of_valid slots hv] at h
  cases h
  obtain ⟨hl, hr⟩ := refineDyadicBracket_endpoints coeffs slots initial hv
  let k := (2 : Nat) ^ slots.length
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.two_pow_pos slots.length
  have hd : 0 < initial.2.2 := by cases initial; exact hv.1
  have hpos : (0 : ℝ) < initial.2.2 := by exact_mod_cast hd
  have hlo : (k : ℝ) * (initial.1 : ℝ) ≤ ((refineDyadicBracket coeffs slots initial).1 : ℝ) := by
    change ((k : Nat) : Int) * initial.1 ≤ _ at hl
    exact_mod_cast hl
  have hhi : ((refineDyadicBracket coeffs slots initial).2.1 : ℝ) ≤ (k : ℝ) * (initial.2.1 : ℝ) := by
    change _ ≤ ((k : Nat) : Int) * initial.2.1 at hr
    exact_mod_cast hr
  have he (x : Int) : (x : ℝ) / initial.2.2 = ((k : ℝ) * (x : ℝ)) / ((k : ℝ) * initial.2.2) := by
    field_simp [hk.ne', hpos.ne'] <;> ring
  intro x hx
  rw [refineDyadicBracket_den, Nat.cast_mul] at hx
  change (x ∈ Set.Icc (_ / ((k : ℝ) * initial.2.2)) (_ / ((k : ℝ) * initial.2.2))) at hx
  exact ⟨(he _).le.trans ((div_le_div_of_nonneg_right hlo (mul_nonneg hk.le hpos.le)).trans hx.1),
    hx.2.trans ((div_le_div_of_nonneg_right hhi (mul_nonneg hk.le hpos.le)).trans (he _).symm.le)⟩

/-- Compare the computed distance with a specified point of the refined
interval, so the same root can be used in the rank and numerical proofs. -/
theorem refinedRootDistance_error_at {coeffs : List ℤ} {slots : List Bool} {initial out : DyadicBracket}
    (h : refineRootBracket coeffs slots initial = some out) (x : ℤ) {r : ℝ}
    (hmem : r ∈ Set.Icc ((out.1 : ℝ) / out.2.2) ((out.2.1 : ℝ) / out.2.2)) :
    |((markRootDistance x out).1 : ℝ) / (markRootDistance x out).2 - (|(x : ℝ) - r|)| ≤
      ((initial.2.1 : ℝ) - (initial.1 : ℝ)) / (2 * (2 : ℝ) ^ slots.length * (initial.2.2 : ℝ)) := by
  obtain ⟨hv, hden, hwidth⟩ := refineRootBracket_spec h
  have hd : 0 < out.2.2 := by cases out; exact hv.1
  have hd' : (0 : ℝ) < out.2.2 := by exact_mod_cast hd
  let mid : ℝ := ((out.1 : ℝ) + (out.2.1 : ℝ)) / (2 * (out.2.2 : ℝ))
  let radius : ℝ := ((out.2.1 : ℝ) - (out.1 : ℝ)) / (2 * (out.2.2 : ℝ))
  have hlo : (out.1 : ℝ) ≤ r * (out.2.2 : ℝ) := (div_le_iff₀ hd').mp hmem.1
  have hhi : r * (out.2.2 : ℝ) ≤ (out.2.1 : ℝ) := (le_div_iff₀ hd').mp hmem.2
  have hmid : |r - mid| ≤ radius := by
    have hmlo : mid - radius ≤ r := by
      dsimp only [mid, radius]
      rw [← sub_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hmhi : r ≤ mid + radius := by
      dsimp only [mid, radius]
      rw [← add_div]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist := markRootDistance_real x out hd
  dsimp only at hdist
  rw [hdist]
  have hwidth' : (out.2.1 : ℝ) - (out.1 : ℝ) ≤ (initial.2.1 : ℝ) - (initial.1 : ℝ) := by exact_mod_cast hwidth
  have hden' : (out.2.2 : ℝ) = (2 : ℝ) ^ slots.length * (initial.2.2 : ℝ) := by exact_mod_cast hden
  calc
    _ ≤ |((x : ℝ) - mid) - ((x : ℝ) - r)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |r - mid| := by congr 1; ring
    _ ≤ radius := hmid
    _ ≤ _ := by
      dsimp only [radius]
      rw [hden', ← mul_assoc]
      exact div_le_div_of_nonneg_right hwidth' (by positivity)

theorem refinedRootDistance_error {coeffs : List ℤ} {slots : List Bool} {initial out : DyadicBracket}
    (h : refineRootBracket coeffs slots initial = some out) (x : ℤ) :
    ∃ r : ℝ, polynomialRealValue r coeffs = 0 ∧
      |((markRootDistance x out).1 : ℝ) / (markRootDistance x out).2 - (|(x : ℝ) - r|)| ≤
        ((initial.2.1 : ℝ) - (initial.1 : ℝ)) / (2 * (2 : ℝ) ^ slots.length * (initial.2.2 : ℝ)) := by
  obtain ⟨r, hmem, hroot⟩ := validBracket_has_root (refineRootBracket_spec h).1
  exact ⟨r, hroot, refinedRootDistance_error_at h x hmem⟩

private theorem log_gap_le_of_lower {lo hi eta : ℝ} (hη : 0 < eta) (hlo : eta ≤ lo) (h : lo ≤ hi) :
    Real.log hi - Real.log lo ≤ (hi - lo) / eta := by
  have hl : 0 < lo := hη.trans_le hlo
  have hh : 0 < hi := hl.trans_le h
  have hratio := Real.log_le_sub_one_of_pos (div_pos hh hl)
  rw [Real.log_div hh.ne' hl.ne'] at hratio
  calc
    _ ≤ hi / lo - 1 := hratio
    _ = (hi - lo) / lo := by rw [sub_div, div_self hl.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hη hlo

theorem abs_log_sub_log_le_of_lower {x y eta : ℝ} (hη : 0 < eta) (hx : eta ≤ x) (hy : eta ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / eta := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hη.trans_le hx) h)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact log_gap_le_of_lower hη hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hη.trans_le hy) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_gap_le_of_lower hη hy h

/-- Separation from a root guarantees a log observation and controls the
combined error from the root midpoint and the dyadic logarithm. -/
theorem rootLogObservation_error_of_separation (x : Int) (bracket : DyadicBracket) (terms bits : Nat)
    {r eta radius : ℝ} (hη : 0 < eta) (hsep : eta + radius ≤ |(x : ℝ) - r|)
    (hden : 0 < (markRootDistance x bracket).2)
    (hclose : |((markRootDistance x bracket).1 : ℝ) / (markRootDistance x bracket).2 -
      (|(x : ℝ) - r|)| ≤ radius) :
    let pair := markRootDistance x bracket
    ∃ value, rootLogObservation x bracket terms bits = some value ∧
      |Real.log (|(x : ℝ) - r|) - (value : ℝ) / (2 : ℝ) ^ bits| ≤
        radius / eta + (|(pair.1.log2 : ℝ) - pair.2.log2| + 2) * (1 / 2 : ℝ) ^ terms +
          1 / (2 * (2 : ℝ) ^ bits) := by
  let p := markRootDistance x bracket
  let approx : ℝ := (p.1 : ℝ) / p.2
  let distance : ℝ := |(x : ℝ) - r|
  have hnear : |approx - distance| ≤ radius := hclose
  have hrad : 0 ≤ radius := (abs_nonneg _).trans hnear
  have hdist : eta ≤ distance := by dsimp only [distance]; linarith
  have happ : eta ≤ approx := by linarith [(abs_le.mp hnear).1]
  have hnum : 0 < p.1 := by
    by_contra! hz
    have hzero : p.1 = 0 := Nat.eq_zero_of_le_zero hz
    have hp := hη.trans_le happ
    simp [approx, hzero] at hp
  let value := dyadicLogObservation p.1 p.2 terms bits
  have hv : rootLogObservation x bracket terms bits = some value := by
    exact rootLogObservation_spec.mpr ⟨hnum, hden, rfl⟩
  have hlocal : |Real.log distance - Real.log approx| ≤ radius / eta := by
    apply (abs_log_sub_log_le_of_lower hη hdist happ).trans
    apply div_le_div_of_nonneg_right _ hη.le
    rwa [abs_sub_comm]
  have hlog := dyadicLogObservation_error p.1 p.2 terms bits (Nat.ne_of_gt hnum) (Nat.ne_of_gt hden)
  refine ⟨value, hv, ?_⟩
  change |Real.log distance - (value : ℝ) / (2 : ℝ) ^ bits| ≤ _
  calc
    _ ≤ |Real.log distance - Real.log approx| + |Real.log approx - (value : ℝ) / (2 : ℝ) ^ bits| := by
      rw [show Real.log distance - (value : ℝ) / (2 : ℝ) ^ bits =
        (Real.log distance - Real.log approx) + (Real.log approx - (value : ℝ) / (2 : ℝ) ^ bits) by ring]
      exact abs_add_le _ _
    _ ≤ _ := (add_le_add hlocal hlog).trans_eq (by ring)

/-- A separated family of physical roots produces every projected entry at
one mark. The uniform error includes bisection, log evaluation, projection
weight approximation, and dyadic rounding. -/
theorem projectedRootLogColumn_error (x : Int) (roots : List DyadicBracket)
    (terms logBits coefficientBits : Nat) (r : Nat → ℝ) (eta radius seriesError B : ℝ)
    (hη : 0 < eta)
    (hroot : ∀ i (hi : i < roots.length),
      let pair := markRootDistance x roots[i]
      0 < pair.2 ∧ eta + radius ≤ |(x : ℝ) - r i| ∧
      |(pair.1 : ℝ) / pair.2 - (|(x : ℝ) - r i|)| ≤ radius ∧
      (|(pair.1.log2 : ℝ) - pair.2.log2| + 2) * (1 / 2 : ℝ) ^ terms ≤ seriesError ∧
      |Real.log (|(x : ℝ) - r i|)| ≤ B) :
    let ε := radius / eta + seriesError + 1 / (2 * (2 : ℝ) ^ logBits)
    let exactLogs i := Real.log |(x : ℝ) - r i|
    ∃ logs, rootLogColumn x roots terms logBits = some logs ∧
      ∀ j, j + 1 < roots.length →
        let k := j + 1
        let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
        ∃ y : Int,
          (projectHelmert (helmertWeightsFrom 1 coefficientBits (roots.length - 1)) logs coefficientBits)[j]? =
            some y ∧
          |(y : ℝ) / (2 : ℝ) ^ logBits - realHelmertCoordinate exactLogs k| ≤
            1 / (2 * (2 : ℝ) ^ logBits) + (2 * (k : ℝ) * ε) * c +
              (2 * (k : ℝ) * B) / (2 : ℝ) ^ coefficientBits := by
  intro ε exactLogs
  let P (i : Nat) (v : Int) : Prop := |(v : ℝ) / (2 : ℝ) ^ logBits - exactLogs i| ≤ ε
  have hentry (i : Nat) (hi : i < roots.length) :
      ∃ v, rootLogObservation x roots[i] terms logBits = some v ∧ P i v := by
    obtain ⟨hden, hsep, hnear, hseries, _⟩ := hroot i hi
    obtain ⟨v, hv, herr⟩ := rootLogObservation_error_of_separation x roots[i] terms logBits
      hη hsep hden hnear
    refine ⟨v, hv, ?_⟩
    unfold P
    rw [abs_sub_comm]
    exact herr.trans (add_le_add (add_le_add (le_refl _) hseries) (le_refl _))
  obtain ⟨logs, hlogs, hentries⟩ := rootLogColumn_of_entries x roots terms logBits P hentry
  have hlen := rootLogColumn_length hlogs
  refine ⟨logs, hlogs, fun j hj => ?_⟩
  have hj' : j + 1 < logs.length := hlen.symm ▸ hj
  have hclose (i : Nat) (hi : i ≤ j + 1) :
      |(logs[i]?.getD 0 : ℝ) / (2 : ℝ) ^ logBits - exactLogs i| ≤ ε := by
    obtain ⟨v, hv, hp⟩ := hentries i (hi.trans_lt hj)
    rw [hv, Option.getD_some]
    exact hp
  have hbound (i : Nat) (hi : i ≤ j + 1) : |exactLogs i| ≤ B :=
    (hroot i (hi.trans_lt hj)).2.2.2.2
  rw [← hlen]
  exact projectHelmert_getElem?_error logs logBits coefficientBits j hj' exactLogs ε B hclose hbound

/-- The initial radius and separation envelopes determine a sufficient
number of bisection slots for the requested projection tolerance. -/
theorem refinedRootDistance_fits_projection_budget {coeffs : List Int} {slots : List Bool}
    {initial out : DyadicBracket} (h : refineRootBracket coeffs slots initial = some out)
    (x : Int) {r : ℝ}
    (hmem : r ∈ Set.Icc ((out.1 : ℝ) / out.2.2) ((out.2.1 : ℝ) / out.2.2))
    (targetBits initialRadiusBits separationBits : Nat)
    (hinit : ((initial.2.1 : ℝ) - (initial.1 : ℝ)) / (2 * (initial.2.2 : ℝ)) ≤
      (2 : ℝ) ^ initialRadiusBits)
    (hslots : slots.length = initialRadiusBits + (separationBits + (targetBits + 5))) :
    |((markRootDistance x out).1 : ℝ) / (markRootDistance x out).2 - (|(x : ℝ) - r|)| ≤
      (1 / (2 : ℝ) ^ separationBits) / (2 : ℝ) ^ (targetBits + 5) := by
  calc
    _ ≤ ((initial.2.1 : ℝ) - (initial.1 : ℝ)) /
        (2 * (2 : ℝ) ^ slots.length * (initial.2.2 : ℝ)) := refinedRootDistance_error_at h x hmem
    _ = (((initial.2.1 : ℝ) - (initial.1 : ℝ)) / (2 * (initial.2.2 : ℝ))) / (2 : ℝ) ^ slots.length := by
      rw [div_div]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ initialRadiusBits / (2 : ℝ) ^ slots.length :=
      div_le_div_of_nonneg_right hinit (by positivity)
    _ = _ := by
      rw [hslots, ← mul_one_div, dyadic_mul_recip_pow_add, pow_add, div_mul_eq_div_div]

/-- Sufficient executable log-series, rounding, and projection precision for
one field, given envelopes for the actual separated distances. -/
theorem projectedRootLogColumn_dyadic_budget (x : Int) (roots : List DyadicBracket) (r : Nat → ℝ)
    (p separationBits upperBits degreeBits : Nat)
    (hdegree : roots.length ≤ 2 ^ degreeBits) :
    let eta := 1 / (2 : ℝ) ^ separationBits
    let radius := eta / (2 : ℝ) ^ (p + 5)
    let seriesBits := (max separationBits (upperBits + 1) + 2).size
    let heightBits := (max separationBits upperBits).size
    let terms := seriesBits + (p + 5)
    let logBits := p + 4
    let coefficientBits := p + 3 + degreeBits + heightBits
    (∀ i (hi : i < roots.length),
      let pair := markRootDistance x roots[i]
      0 < pair.2 ∧ 2 * eta ≤ |(x : ℝ) - r i| ∧
      |(pair.1 : ℝ) / pair.2 - (|(x : ℝ) - r i|)| ≤ radius ∧
      |(x : ℝ) - r i| ≤ (2 : ℝ) ^ upperBits) →
    ∃ logs, rootLogColumn x roots terms logBits = some logs ∧
      ∀ j, j + 1 < roots.length → ∃ y : Int,
        (projectHelmert (helmertWeightsFrom 1 coefficientBits (roots.length - 1)) logs coefficientBits)[j]? =
          some y ∧
        |(y : ℝ) / (2 : ℝ) ^ logBits -
          realHelmertCoordinate (fun i => Real.log |(x : ℝ) - r i|) (j + 1)| ≤ 1 / (2 : ℝ) ^ p := by
  intro eta radius seriesBits heightBits terms logBits coefficientBits h
  let δ := 1 / (2 : ℝ) ^ (p + 5)
  have hη : 0 < eta := by dsimp [eta]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hdiv : radius / eta = δ := by
    change (eta / (2 : ℝ) ^ (p + 5)) / eta = 1 / (2 : ℝ) ^ (p + 5)
    field_simp [hη.ne'] <;> ring
  have hrad : radius ≤ eta := by
    change eta / (2 : ℝ) ^ (p + 5) ≤ eta
    exact div_le_self hη.le (one_le_pow₀ (by norm_num))
  have hrad₁ : radius ≤ 1 := hrad.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hround : 1 / (2 * (2 : ℝ) ^ logBits) = δ := by
    change 1 / (2 * (2 : ℝ) ^ (p + 4)) = 1 / (2 : ℝ) ^ (p + 4 + 1)
    exact congrArg (fun z : ℝ => 1 / z) (pow_succ' (2 : ℝ) (p + 4)).symm
  have hentry (i : Nat) (hi : i < roots.length) :
      let pair := markRootDistance x roots[i]
      0 < pair.2 ∧ eta + radius ≤ |(x : ℝ) - r i| ∧
      |(pair.1 : ℝ) / pair.2 - (|(x : ℝ) - r i|)| ≤ radius ∧
      (|(pair.1.log2 : ℝ) - pair.2.log2| + 2) * (1 / 2 : ℝ) ^ terms ≤ δ ∧
      |Real.log (|(x : ℝ) - r i|)| ≤ (2 : ℝ) ^ heightBits := by
    intro pair
    obtain ⟨hden, hsep, hnear, hupper⟩ := h i hi
    have hlo : eta ≤ (pair.1 : ℝ) / pair.2 := by linarith only [hsep, (abs_le.mp hnear).1, hrad]
    have hhi : (pair.1 : ℝ) / pair.2 ≤ (2 : ℝ) ^ (upperBits + 1) := by
      rw [pow_succ]
      linarith only [hupper, hrad₁, (abs_le.mp hnear).2,
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := upperBits)]
    have hnum : 0 < pair.1 := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at hlo
      exact hη.not_ge hlo
    have hseries := logRatio_prefactor_le_of_dyadic_envelope hnum hden hlo hhi
    have hseries' : |(pair.1.log2 : ℝ) - pair.2.log2| + 2 ≤ (2 : ℝ) ^ seriesBits := by
      apply hseries.trans
      exact_mod_cast (Nat.lt_size_self (max separationBits (upperBits + 1) + 2)).le
    have hheight : |Real.log (|(x : ℝ) - r i|)| ≤ (2 : ℝ) ^ heightBits := by
      apply (abs_log_le_of_dyadic_envelope (lower := separationBits)
        (show eta ≤ |(x : ℝ) - r i| by linarith only [hsep, hη]) hupper).trans
      exact_mod_cast (Nat.lt_size_self (max separationBits upperBits)).le
    refine ⟨hden, (show eta + radius ≤ 2 * eta by linarith only [hrad]).trans hsep, hnear, ?_, hheight⟩
    refine (mul_le_mul_of_nonneg_right hseries' (by positivity)).trans_eq ?_
    change (2 : ℝ) ^ seriesBits * (1 / 2 : ℝ) ^ (seriesBits + (p + 5)) = δ
    rw [div_pow, one_pow, dyadic_mul_recip_pow_add]
  obtain ⟨logs, hlogs, hacc⟩ := projectedRootLogColumn_error x roots terms logBits coefficientBits r
    eta radius δ ((2 : ℝ) ^ heightBits) hη hentry
  refine ⟨logs, hlogs, fun j hj => ?_⟩
  obtain ⟨y, hy, herr⟩ := hacc j hj
  rw [hdiv, hround] at herr
  have hε : δ + δ + δ ≤ 1 / (2 : ℝ) ^ (p + 3) := by
    have he : 1 / (2 : ℝ) ^ (p + 3) = 4 * δ := by
      have hh := dyadic_mul_recip_pow_add 2 (p + 3)
      rw [show 2 + (p + 3) = p + 5 by omega] at hh
      simpa only [δ, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh.symm
    linarith only [hδ, he]
  have hk : ((j + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ degreeBits := by
    exact_mod_cast hj.le.trans hdegree
  refine ⟨y, hy, herr.trans ?_⟩
  have hbudget := helmertProjection_dyadic_budget p degreeBits heightBits (j + 1) (Nat.succ_pos _) (by positivity)
    hε (by positivity) le_rfl hk
  dsimp only at hbudget
  have hround' : 1 / (2 * (2 : ℝ) ^ (p + 4)) = δ := hround
  simpa only [hround', coefficientBits] using hbudget

/-- Transfer entrywise accuracy for each field to the actual returned columns.
The real target is indexed by mark, field, and zero-based row within a field. -/
theorem projectedLogColumns_of_accurate_sides (marks : List RelationColumn) (left right : List DyadicBracket)
    (terms logBits coefficientBits : Nat) (hdegree : left.length = right.length)
    (entry : Nat → Bool → Nat → ℝ) (errorBound : Nat → ℝ)
    (h : ∀ i (hi : i < marks.length) (side : Bool),
      let brackets := if side then right else left
      let weights := helmertWeightsFrom 1 coefficientBits (brackets.length - 1)
      ∃ logs, rootLogColumn marks[i].1 brackets terms logBits = some logs ∧
        ∀ j, j + 1 < brackets.length → ∃ y : Int,
          (projectHelmert weights logs coefficientBits)[j]? = some y ∧
          |(y : ℝ) / (2 : ℝ) ^ logBits - entry i side j| ≤ errorBound j) :
    let count := left.length - 1
    ∃ out, projectedLogColumns marks left right terms logBits coefficientBits = some out ∧
      ∀ i < marks.length, ∃ col, out[i]? = some col ∧
        ∀ row < 2 * count,
          let side := decide (count ≤ row)
          let j := row % count
          ∃ y : Int, col[row]? = some y ∧
            |(y : ℝ) / (2 : ℝ) ^ logBits - entry i side j| ≤ errorBound j := by
  intro count
  refine projectedLogColumns_of_rootLogs marks left right terms logBits coefficientBits
    (fun i col => ∀ row < 2 * count, ∃ y : Int, col[row]? = some y ∧
      |(y : ℝ) / (2 : ℝ) ^ logBits - entry i (decide (count ≤ row)) (row % count)| ≤
        errorBound (row % count)) ?_
  intro i hi
  obtain ⟨l, hl, hlerr⟩ := h i hi false
  obtain ⟨r, hr, hrerr⟩ := h i hi true
  have hllen : l.length = left.length := rootLogColumn_length hl
  have hrlen : r.length = right.length := rootLogColumn_length hr
  refine ⟨l, r, hl, hr, fun row hrow => ?_⟩
  let j := row % count
  have hcount : 0 < count := by omega
  have hj : j + 1 < left.length := by
    have hm := Nat.mod_lt row hcount
    change j < count at hm
    dsimp only [count] at hm
    omega
  have hrow' : row < 2 * (l.length - 1) := hllen.symm ▸ hrow
  have hread := projectHelmert_append_getElem? l r coefficientBits row hrow'
  dsimp only at hread
  rw [hllen, hrlen] at hread
  rw [hread]
  by_cases hside : count ≤ row
  · have htrue : decide (left.length - 1 ≤ row) = true := decide_eq_true hside
    simpa only [j, count, htrue, if_true] using hrerr j (hdegree ▸ hj)
  · have hfalse : decide (left.length - 1 ≤ row) = false := decide_eq_false_iff_not.mpr hside
    simpa only [j, count, hfalse, Bool.false_eq_true, if_false] using hlerr j hj

/-- The same dyadic schedule applies to every retained mark and both fields. -/
theorem projectedLogColumns_dyadic_budget (marks : List RelationColumn) (left right : List DyadicBracket)
    (roots : Bool → Nat → ℝ) (p separationBits upperBits degreeBits : Nat)
    (hsame : left.length = right.length) (hdegree : left.length ≤ 2 ^ degreeBits) :
    let eta := 1 / (2 : ℝ) ^ separationBits
    let radius := eta / (2 : ℝ) ^ (p + 5)
    let terms := (max separationBits (upperBits + 1) + 2).size + (p + 5)
    let logBits := p + 4
    let coefficientBits := p + 3 + degreeBits + (max separationBits upperBits).size
    (∀ i (hi : i < marks.length) (side : Bool),
      let brackets := if side then right else left
      let x := marks[i].1
      ∀ j (hj : j < brackets.length),
        let pair := markRootDistance x brackets[j]
        0 < pair.2 ∧ 2 * eta ≤ |(x : ℝ) - roots side j| ∧
        |(pair.1 : ℝ) / pair.2 - (|(x : ℝ) - roots side j|)| ≤ radius ∧
        |(x : ℝ) - roots side j| ≤ (2 : ℝ) ^ upperBits) →
    let count := left.length - 1
    ∃ out, projectedLogColumns marks left right terms logBits coefficientBits = some out ∧
      ∀ i (hi : i < marks.length), ∃ col, out[i]? = some col ∧
        ∀ row < 2 * count,
          let side := decide (count ≤ row)
          let exactLogs j := Real.log |(marks[i].1 : ℝ) - roots side j|
          ∃ y : Int, col[row]? = some y ∧
            |(y : ℝ) / (2 : ℝ) ^ logBits - realHelmertCoordinate exactLogs (row % count + 1)| ≤
              1 / (2 : ℝ) ^ p := by
  intro eta radius terms logBits coefficientBits h count
  let entry (i : Nat) (side : Bool) (row : Nat) :=
    let x := ((marks[i]?).map Prod.fst).getD 0
    realHelmertCoordinate (fun j => Real.log |(x : ℝ) - roots side j|) (row + 1)
  have hmark (i : Nat) (hi : i < marks.length) : ((marks[i]?).map Prod.fst).getD 0 = marks[i].1 := by
    rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  obtain ⟨out, hout, hentries⟩ := projectedLogColumns_of_accurate_sides marks left right terms logBits
    coefficientBits hsame entry (fun _ => 1 / (2 : ℝ) ^ p) (by
      intro i hi side brackets weights
      have hb : brackets.length ≤ 2 ^ degreeBits := by
        cases side
        · exact hdegree
        · exact hsame ▸ hdegree
      simpa only [entry, hmark i hi] using
        projectedRootLogColumn_dyadic_budget marks[i].1 brackets (roots side)
          p separationBits upperBits degreeBits hb (h i hi side))
  refine ⟨out, hout, fun i hi => ?_⟩
  simpa only [entry, hmark i hi] using hentries i hi

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
