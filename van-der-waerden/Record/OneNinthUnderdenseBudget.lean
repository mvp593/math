import Record.OneNinthCyclicClosure
import Record.OneNinthLongReturn

namespace OAI.QuantitativeVanDerWaerden

open Filter FiniteProbability

noncomputable section

private abbrev underdenseSignature {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (a d : CyclicGroup s.q s.D) :=
  oneNinthProgressionSignature s o (oneNinthSourceUniformCount_pos s) a d

/-- All positions are run-code-light on a non-dividing heavy return. Retaining
all that mass in the existing short-word test gives `99/200` of either
outer bit, rather than just the one-percent corollary. -/
theorem oneNinth_nondividing_return_opposite_density {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) (ho : OneNinthShortAvoids s o)
    (hk : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    {a d : CyclicGroup s.q s.D} (hreturn : OneNinthHasNondividingReturn s a d) (b : Bool) :
    (99 / 200 : ℝ) * (k : ℝ) <
      (SparsePerturbation.oppositePositions (underdenseSignature s o a d) b).card := by
  classical
  obtain ⟨beta, j, h, R, hnd⟩ := hreturn
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun z => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) (a + z.val • d)
  have hall : lightPositions word (shortRunCodeScale k) = Finset.univ :=
    R.all_runCodePositions_light_of_nondividing s hk hMs hMsq hnd
  have heligible : IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2) (Ms := shortRunCodeScale k)
      (D := s.D) (k := k) (h₀ := 2 * k) (hn := oneNinthSourceUniformCount_pos s)
      (1 / 2 : ℝ) word := by
    constructor
    · refine ⟨s.q, oneNinthSourceDilation k, j, h, a, d, beta, ?_, ?_, ⟨R⟩, rfl⟩
      · have := s.two_le
        omega
      · have := R.gap_le
        omega
    · rw [hall, Finset.card_univ, Fintype.card_fin]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have htest : (1 : ℝ) * k ≤ (lightPositions word (shortRunCodeScale k)).card := by
    rw [hall, Finset.card_univ, Fintype.card_fin, one_mul]
  have hlight := short_word_light_color_positions_gt word (1 / 200 : ℝ) (1 : ℝ)
    (by norm_num) o.color (ho word heligible) (!b) htest
  rw [hall] at hlight
  have hpositions : SparsePerturbation.oppositePositions (underdenseSignature s o a d) b =
      Finset.univ.filter (fun z : Fin k => o.color (word z) = !b) := by
    ext z
    unfold SparsePerturbation.oppositePositions
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcolor : (underdenseSignature s o a d z).1 = o.color (word z) := by
      simp [underdenseSignature, oneNinthProgressionSignature, oneNinthFullLabelWord,
        word, nsmul_eq_mul]
    rw [hcolor]
    cases o.color (word z) <;> cases b <;> decide
  rw [hpositions]
  norm_num at hlight ⊢
  exact hlight

/-- The designated underdense non-dividing family has no members on the
original ambient assignment space, regardless of the Bernoulli parameter. -/
theorem oneNinth_underdenseNondivEvents_eq_empty {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) (ho : OneNinthShortAvoids s o)
    (hk : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k) :
    oneNinthUnderdenseNondivEvents s o = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ξ hξ
  obtain ⟨a, d, _, _, b, ⟨hweak, hreturn⟩, _⟩ :=
    mem_oneNinthUnderdenseNondivEvents.mp hξ
  apply hweak
  have h := oneNinth_nondividing_return_opposite_density s o ho hk hMs hMsq hreturn b
  unfold OneNinthTargetRich
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The `1/8` budget in the conditional cyclic closure is already zero for
all sufficiently large lengths and every short-word-avoiding outer choice.
This does not supply the closure's distinct classification input. -/
theorem eventually_oneNinth_underdenseNondivEvents_prob_zero :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s),
      OneNinthShortAvoids s o → ∀ p : ℝ,
      prob (bernoulliWeight p) (oneNinthUnderdenseNondivEvents s o) = 0 := by
  filter_upwards [eventually_shortRunCodeScale_return_bounds, eventually_ge_atTop (5 : ℕ)]
    with k hbounds hk
  intro s o ho p
  rw [oneNinth_underdenseNondivEvents_eq_empty s o ho hk hbounds.1 hbounds.2.2, prob_empty]

/-- The actual underdense non-affine progression, if present, must have no
heavy full label. A dividing return contradicts non-affinity, while a
non-dividing return contradicts underdensity. -/
theorem oneNinth_underdense_nonaffine_has_no_heavyLabel {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) (ho : OneNinthShortAvoids s o)
    (hk : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    {a d : CyclicGroup s.q s.D} (hd : d ≠ 0)
    (haff : (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k)
    (b : Bool) (hweak : ¬ OneNinthTargetRich s o a d b) :
    ∀ beta, (k / 2) * (oneNinthLabelFiber s a d beta).card ≤ k := by
  intro beta
  by_contra hheavy
  obtain ⟨j, h, R⟩ := OneNinthOuterChoice.heavyLabel_has_return s a d beta (by omega)
  by_cases hdiv : h ∣ oneNinthSourceDilation k
  · exact haff ((CyclicColoring.mem_affineProgressions (a, d)).mpr
      ⟨hd, OneNinthOuterChoice.heavyReturn_affine s R (by omega) hk hdiv⟩)
  · have h := oneNinth_nondividing_return_opposite_density s o ho hk hMs hMsq
        (show OneNinthHasNondividingReturn s a d from ⟨beta, j, h, R, hdiv⟩) b
    apply hweak
    unfold OneNinthTargetRich
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- In particular all full-label fibers on the remaining branch have
multiplicity at most two. This is separate from ambient key multiplicity. -/
theorem oneNinth_underdense_nonaffine_labelFiber_le_two {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) (ho : OneNinthShortAvoids s o)
    (hk : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    {a d : CyclicGroup s.q s.D} (hd : d ≠ 0)
    (haff : (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k)
    (b : Bool) (hweak : ¬ OneNinthTargetRich s o a d b) :
    ∀ beta, (oneNinthLabelFiber s a d beta).card ≤ 2 := by
  intro beta
  have hlight := oneNinth_underdense_nonaffine_has_no_heavyLabel
    s o ho hk hMs hMsq hd haff b hweak beta
  by_contra! h3
  have hcalc := Nat.mul_le_mul_left (k / 2) h3
  omega

end

end OAI.QuantitativeVanDerWaerden
