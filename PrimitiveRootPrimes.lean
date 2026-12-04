import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Dyadic primitive-root primes: exact target and checked reductions. -/

namespace PrimitiveRootPrimes

open Filter
open scoped Classical Topology

noncomputable section

/-- Uniformity over active dyads follows from an eventual bound along every
choice of a dyad at each scale. The output bound may depend on the original
family, but not on the index. Include all additional parameters to be
uniformized (intervals, for instance) in `J`. -/
theorem uniform_bound_of_choice_paths {J : Type*} (active : ℝ → J → Prop)
    (loss : ℝ → J → ℝ)
    (h : ∀ f : ℝ → Option J,
      (∀ x j, f x = some j → active x j) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ j, f x = some j → loss x j ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ j, active x j → loss x j ≤ C := by
  classical
  by_contra! hn
  have bad (n : ℕ) (t : ℝ) : ∃ x ≥ t, ∃ j, active x j ∧ (n + 1 : ℝ) < loss x j := by
    have hf := hn (n + 1) (by positivity)
    rw [frequently_atTop] at hf
    obtain ⟨x, hxt, j, hj, hj'⟩ := hf t
    exact ⟨x, hxt, j, hj, hj'⟩
  choose x hxt j hj hj' using bad
  let s : ℕ → ℝ := Nat.rec (x 0 0) fun n v => x (n+1) (v+1)
  let a : ℕ → J := fun n => match n with
    | 0 => j 0 0
    | k+1 => j (k+1) (s k+1)
  have hsSucc (n : ℕ) : s n + 1 ≤ s (n+1) := hxt (n+1) (s n+1)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n => by linarith [hsSucc n]
  have hsge (n : ℕ) : s 0 + n ≤ s n := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [hsSucc n]
  have ha (n : ℕ) : active (s n) (a n) ∧ (n + 1 : ℝ) < loss (s n) (a n) := by
    cases n with
    | zero => exact ⟨hj 0 0, hj' 0 0⟩
    | succ n => exact ⟨hj (n+1) (s n+1), hj' (n+1) (s n+1)⟩
  let f : ℝ → Option J := fun t => @dite _ (∃ n, s n = t)
    (Classical.propDecidable _) (fun ht => some (a ht.choose)) (fun _ => none)
  have hf t k (he : f t = some k) : active t k := by
    unfold f at he
    split at he
    next ht => cases he; exact (ht.choose_spec ▸ (ha ht.choose).1 : _)
    next => simp at he
  have hpath (n : ℕ) : f (s n) = some (a n) := by
    have hex : ∃ k, s k = s n := ⟨n, rfl⟩
    unfold f
    rw [dite_eq_left hex, hs.injective hex.choose_spec]
  obtain ⟨C, _, hC⟩ := h f hf
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (T - s 0))
  have hsT : T ≤ s n := by linarith [hsge n, (le_max_right C (T - s 0)).trans hn.le]
  have hCn : C ≤ (n : ℝ) := (le_max_left C (T - s 0)).trans hn.le
  linarith [(ha n).2, hT (s n) hsT (a n) (hpath n)]

/-- The baseline's nondivisibility condition is retained, including at `p = 2`. -/
def Good (b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ b ∧ orderOf (b : ZMod p) = p - 1

def openPrimes (b : ℤ) (x : ℝ) : Finset ℕ :=
  (Finset.Ioo ⌊x⌋₊ ⌈2 * x⌉₊).filter (Good b)

def halfOpenPrimes (b : ℤ) (x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (Good b)

/-- The baseline and leaderboard have precisely these exclusions. -/
theorem abs_gt_one_of_admissible (b : ℤ) (hb : b ≠ -1) (hs : ¬ IsSquare b) : 1 < |b| := by
  by_contra! h
  have h' := abs_le.mp h
  have ht : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ht with h | rfl | rfl
  · exact hb h
  · exact hs ⟨0, by norm_num⟩
  · exact hs ⟨1, by norm_num⟩

/-- Exact leaderboard proposition; this definition makes no existence claim. -/
def Target : Prop :=
  ∀ b : ℤ, b ≠ -1 → ¬ IsSquare b →
    ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ≤ ((openPrimes b x).card : ℝ)

@[simp] theorem mem_openPrimes {b : ℤ} {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ openPrimes b x ↔ x < (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ Good b p := by
  simp [openPrimes, Nat.floor_lt hx, Nat.lt_ceil, and_assoc]

@[simp] theorem mem_halfOpenPrimes {b : ℤ} {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ halfOpenPrimes b x ↔ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ Good b p := by
  simp [halfOpenPrimes, Nat.floor_lt hx, Nat.le_floor_iff (by positivity : 0 ≤ 2 * x), and_assoc]

/-- Match the `Set.ncard` formulation in Xu's exponent-two theorem, with the identical
prime and order predicates and real endpoints. -/
theorem open_card_eq_ncard (b : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    (openPrimes b x).card =
      ({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ ¬ (p : ℤ) ∣ b ∧
        orderOf (b : ZMod p) = p - 1} : Set ℕ).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, mem_openPrimes hx, Good, Set.mem_ofPred_eq]
  tauto

theorem card_halfOpen_le {b : ℤ} {x : ℝ} (hx : 0 ≤ x) :
    (halfOpenPrimes b x).card ≤ (openPrimes b x).card + 1 := by
  calc
    _ ≤ (insert ⌊2 * x⌋₊ (openPrimes b x)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hl, hr, hg⟩ := (mem_halfOpenPrimes hx).mp hp
      rw [Finset.mem_insert]
      rcases hr.lt_or_eq with hs | hs
      · exact Or.inr ((mem_openPrimes hx).mpr ⟨hl, hs, hg⟩)
      · exact Or.inl (by rw [← hs, Nat.floor_natCast])
    _ ≤ _ := Finset.card_insert_le _ _

/-- Turning a lower bound in `(x,2x]` into the strict dyadic bound loses at most one prime. -/
theorem strict_of_halfOpen {b : ℤ}
    (h : ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ≤ ((halfOpenPrimes b x).card : ℝ)) :
    ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ≤ ((openPrimes b x).card : ℝ) := by
  obtain ⟨c, X, hc, hX, hbound⟩ := h
  have hlim : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [(Real.isLittleO_log_id_atTop.def (show 0 < 1 / (|C| + 1) by positivity)),
      eventually_ge_atTop (2 : ℝ)] with x h hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    simp only [Real.norm_eq_abs, abs_of_pos hlog] at h
    rw [id_eq, abs_of_nonneg (show 0 ≤ x by linarith)] at h
    have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < |C| + 1)] at h
    exact (le_div_iff₀ hlog).mpr ((mul_le_mul_of_nonneg_right hC hlog.le).trans (by simpa [mul_comm] using h))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (2 / c))
  refine ⟨c / 2, max X Y, by positivity, hX.trans (le_max_left ..), fun x hx => ?_⟩
  have hxX := (le_max_left X Y).trans hx
  have hxY := (le_max_right X Y).trans hx
  have hcard : ((halfOpenPrimes b x).card : ℝ) ≤ (openPrimes b x).card + 1 := by
    exact_mod_cast card_halfOpen_le (show 0 ≤ x by linarith [hX.trans hxX]) (b := b)
  have hsmall := (div_le_iff₀ hc).mp (hY x hxY)
  have hbound' := hbound x hxX
  rw [mul_div_assoc] at hbound' ⊢
  linarith

/-- Congruence condition for the cyclotomic/Kummer splitting test. This is the
residue-side definition, not a statement about ideals in a number field. -/
def ResidueObstruction (b : ℤ) (p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ p - 1 ∧ (b : ZMod p) ^ ((p - 1) / q) = 1

theorem order_eq_iff_no_obstruction {b : ℤ} {p : ℕ} [Fact p.Prime]
    (hb : (b : ZMod p) ≠ 0) :
    orderOf (b : ZMod p) = p - 1 ↔
      ∀ q ∈ (p - 1).primeFactors, ¬ ResidueObstruction b p q := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p - 1 := by have := hp.two_le; omega
  have hdiv := ZMod.orderOf_dvd_card_sub_one hb
  constructor
  · intro ho q _ ⟨hq, hd, hw⟩
    have hd' := orderOf_dvd_iff_pow_eq_one.mpr hw
    rw [ho] at hd'
    have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
    exact (not_le_of_gt (Nat.div_lt_self hn hq.one_lt)) (Nat.le_of_dvd hpos hd')
  · intro h
    by_contra ho
    obtain ⟨k, hk⟩ := hdiv
    have hk1 : k ≠ 1 := by intro he; simp [he] at hk; exact ho hk.symm
    obtain ⟨q, hq, t, ht⟩ := Nat.exists_prime_and_dvd hk1
    have hfac : p - 1 = (orderOf (b : ZMod p) * t) * q := by rw [hk, ht]; ac_rfl
    have hd : q ∣ p - 1 := by rw [hfac]; exact dvd_mul_left _ _
    have hpow : (b : ZMod p) ^ ((p - 1) / q) = 1 := by
      rw [hfac, Nat.mul_div_cancel _ hq.pos]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _)
    exact h q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩) ⟨hq, hd, hpow⟩

/-- The only obstructions on a controlled predecessor are a cofactor prime
or divisibility by `p` of the power difference at the large-prime cofactor. -/
theorem controlled_exception {b : ℤ} {p c r Q : ℕ} [Fact p.Prime]
    (hb : (b : ZMod p) ≠ 0) (hfac : p - 1 = c * r * Q) (hQ : Q.Prime)
    (hc : ∀ q : ℕ, q.Prime → q ∣ c → q = 2)
    (hhalf : (b : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (hbad : orderOf (b : ZMod p) ≠ p - 1) :
    ((p : ℤ) ∣ b ^ (c * r) - 1) ∨ ∃ q : ℕ, q ∣ r ∧ ResidueObstruction b p q := by
  classical
  have hex := mt (order_eq_iff_no_obstruction hb).mpr hbad
  push Not at hex
  obtain ⟨q, -, hobs⟩ := hex
  have ⟨hq, hqd, hpow⟩ := hobs
  rw [hfac, hq.dvd_mul] at hqd
  rcases hqd with hd | hd
  · rw [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact (hhalf (hc q hq hd ▸ hpow)).elim
    · exact Or.inr ⟨q, hd, hobs⟩
  · have hqQ : q = Q := (Nat.prime_dvd_prime_iff_eq hq hQ).mp hd
    subst q
    rw [hfac, Nat.mul_div_cancel _ hQ.pos] at hpow
    left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp [hpow]

/-- Natural primes in `(x, 2*x]`, before selecting candidates and exceptions. -/
def intervalPrimes (x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime

def Candidate (b : ℤ) (ε Y x : ℝ) (p : ℕ) : Prop :=
  ¬ (p : ℤ) ∣ b ∧ (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧
    ∃ c r Q : ℕ, (c = 2 ∨ c = 4) ∧ 0 < r ∧ (r : ℝ) ≤ x ^ ε ∧
      p - 1 = c * r * Q ∧ Q.Prime ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ r → Y < (q : ℝ)

def candidates (b : ℤ) (ε Y x : ℝ) : Finset ℕ :=
  (intervalPrimes x).filter (Candidate b ε Y x)

/-- The finite candidate predicate in Bhargava's checked core embeds into `candidates`.
This checks the real cutoffs and the change from a nonsquare to the Euler test. -/
theorem mem_candidates_of_structured {b : ℤ} {ε Y x : ℝ} {p : ℕ}
    (hx : 0 ≤ x) (hY : 0 ≤ Y) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hpx : x < (p : ℝ)) (hp2x : p ≤ ⌊2 * x⌋₊)
    (hb : (b : ZMod p) ≠ 0) (hns : ¬ IsSquare (b : ZMod p))
    {c r Q : ℕ} (hc : c = 2 ∨ c = 4) (hr : 0 < r) (hQ : Q.Prime)
    (hrle : r ≤ ⌊x ^ ε⌋₊) (hfac : p - 1 = c * r * Q)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ r → q ≠ 2 → ⌊Y⌋₊ < q) :
    p ∈ candidates b ε Y x := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd.resolve_left hp₂
  have hhalf : (p - 1) / 2 = p / 2 := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr hpx, hp2x⟩, hp⟩,
    fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr h), ?_,
    c, r, Q, hc, hr, (Nat.le_floor_iff (by positivity)).mp hrle, hfac, hQ, ?_⟩
  · rw [hhalf]
    exact fun h => hns ((ZMod.euler_criterion p hb).mpr h)
  · exact fun q hq hq₂ hd => (Nat.floor_lt hY).mp (hrough q hq hd hq₂)

/-- Pointwise counterpart of `Artin.structuredCandidateCount` in the archived core. -/
def structuredCandidateCount (b : ℤ) (ε Y x : ℝ) : ℝ :=
  (((Nat.primesLE ⌊2 * x⌋₊).filter fun p : ℕ => x < (p : ℝ)).filter (fun p =>
    p.Prime ∧ p ≠ 2 ∧ (b : ZMod p) ≠ 0 ∧ ¬ IsSquare (b : ZMod p) ∧
    ∃ c r Q : ℕ, (c = 2 ∨ c = 4) ∧ 0 < r ∧ Q.Prime ∧ r ≤ ⌊x ^ ε⌋₊ ∧
      p - 1 = c * r * Q ∧
      (∀ q : ℕ, q.Prime → q ∣ r → q ≠ 2 → ⌊Y⌋₊ < q))).card

theorem structuredCandidateCount_le (b : ℤ) (ε : ℝ) {Y x : ℝ} (hY : 0 ≤ Y)
    (hx : 0 ≤ x) : structuredCandidateCount b ε Y x ≤ ((candidates b ε Y x).card : ℝ) := by
  unfold structuredCandidateCount
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hmem, hp', hp₂, hb, hns, c, r, Q, hc, hr, hQ, hrle, hfac, hrough⟩ :=
    Finset.mem_filter.mp hp
  obtain ⟨hpupper, hpx⟩ := Finset.mem_filter.mp hmem
  exact mem_candidates_of_structured hx hY hp' hp₂ hpx (Nat.mem_primesLE.mp hpupper).1
    hb hns hc hr hQ hrle hfac hrough

/-- Rogerhu's single-long-factor candidates, after the fixed congruences have removed
all small odd divisors of `p - 1` and Euler's criterion has removed the index prime 2. -/
def longFactorCandidates (b : ℤ) (η Y x : ℝ) : Finset ℕ :=
  (intervalPrimes x).filter fun p =>
    ¬ (p : ℤ) ∣ b ∧ (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p - 1 → Y < (q : ℝ)) ∧
    ∃ Q : ℕ, Q.Prime ∧ Q ∣ p - 1 ∧ ((p - 1 : ℕ) : ℝ) ^ (1 - η) < (Q : ℝ)

/-- Transfer the single-long-factor statistic to the controlled predecessor family.
The strict exponent gap absorbs the constant in the real dyadic cutoff. -/
theorem longFactorCandidates_eventually_subset (b : ℤ) {η ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1 / 10) (hηε : η < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, longFactorCandidates b η Y x ⊆ candidates b ε Y x := by
  have hsmall := (tendsto_rpow_atTop (sub_pos.mpr hηε)).eventually_ge_atTop ((2 : ℝ) ^ η)
  have hlarge := (tendsto_rpow_atTop (show 0 < 1 - η - 9 / 10 by linarith)).eventually_ge_atTop
    ((2 : ℝ) ^ (1 - η))
  have htwo := (tendsto_rpow_atTop (show 0 < (9 / 10 : ℝ) by norm_num)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall, hlarge, htwo] with x hx hs hl ht
  intro Y p hp
  obtain ⟨hpI, hnot, hhalf, hrough, Q, hQ, hdiv, hlong⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI', hprime⟩ := Finset.mem_filter.mp hpI
  obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp hpI'
  have hx0 : 0 < x := by linarith
  have hxp : x < (p : ℝ) := (Nat.floor_lt hx0.le).mp hleft
  have hp2 : 2 < p := by exact_mod_cast (hx.trans_lt hxp)
  have hpupper : (p : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by positivity)).mp hright
  have hpcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hQlarge : x ^ (9 / 10 : ℝ) < (Q : ℝ) := by
    have hbase : x / 2 ≤ ((p - 1 : ℕ) : ℝ) := by rw [hpcast]; linarith
    refine lt_of_le_of_lt ?_ ((Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans_lt hlong)
    rw [Real.div_rpow hx0.le (by norm_num), le_div_iff₀ (by positivity)]
    calc
      _ ≤ x ^ (9 / 10 : ℝ) * x ^ (1 - η - 9 / 10) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  obtain ⟨m, hm⟩ := hdiv
  have hmpos : 0 < m := by
    by_contra! he
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hmR : (m : ℝ) ≤ x ^ ε := by
    have hprod : ((p - 1 : ℕ) : ℝ) = (Q : ℝ) * (m : ℝ) := by exact_mod_cast hm
    have hmc : (m : ℝ) < ((p - 1 : ℕ) : ℝ) ^ η := by
      apply lt_of_mul_lt_mul_left (a := ((p - 1 : ℕ) : ℝ) ^ (1 - η)) _ (by positivity)
      rw [← Real.rpow_add (show 0 < ((p - 1 : ℕ) : ℝ) by exact_mod_cast (show 0 < p - 1 by omega)),
        show 1 - η + η = 1 by ring, Real.rpow_one]
      nth_rw 2 [hprod]
      exact mul_lt_mul_of_pos_right hlong (by exact_mod_cast hmpos)
    calc
      (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ η := hmc.le
      _ ≤ (2 * x) ^ η := Real.rpow_le_rpow (by positivity) (by rw [hpcast]; linarith) hη.le
      _ ≤ x ^ ε := by
        rw [Real.mul_rpow (by norm_num) hx0.le,
          show ε = (ε - η) + η by ring, Real.rpow_add hx0]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hQ2 : 2 < Q := by exact_mod_cast (ht.trans_lt hQlarge)
  have heven : 2 ∣ p - 1 := by
    have hm2 := hprime.eq_two_or_odd.resolve_left (by omega)
    exact ⟨p / 2, by omega⟩
  rw [hm, Nat.prime_two.dvd_mul] at heven
  have hmd : 2 ∣ m := heven.resolve_left fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hQ).mp h
    omega
  obtain ⟨r, hr⟩ := hmd
  refine Finset.mem_filter.mpr ⟨hpI, hnot, hhalf, 2, r, Q, Or.inl rfl, ?_, ?_, ?_, hQ, ?_⟩
  · omega
  · exact (show (r : ℝ) ≤ m by exact_mod_cast (show r ≤ m by omega)).trans hmR
  · rw [hm, hr, mul_comm Q]
  · intro q hq hq2 hqr
    apply hrough q hq hq2
    refine hqr.trans ⟨Q * 2, ?_⟩
    rw [hm, hr]
    ring

def powerExceptions (b : ℤ) (ε x : ℝ) : Finset ℕ :=
  (intervalPrimes x).filter fun p => ∃ j : ℕ,
    0 < j ∧ (j : ℝ) ≤ 4 * x ^ ε ∧ (p : ℤ) ∣ b ^ j - 1

def residueExceptions (b : ℤ) (ε Y x : ℝ) : Finset ℕ :=
  (intervalPrimes x).filter fun p => ∃ q : ℕ,
    Y < (q : ℝ) ∧ (q : ℝ) ≤ x ^ ε ∧ ResidueObstruction b p q

theorem card_candidates_le (b : ℤ) (ε Y x : ℝ) :
    (candidates b ε Y x).card ≤ (halfOpenPrimes b x).card +
      (powerExceptions b ε x).card + (residueExceptions b ε Y x).card := by
  classical
  calc
    _ ≤ (halfOpenPrimes b x ∪ powerExceptions b ε x ∪ residueExceptions b ε Y x).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpI, hnot, hhalf, c, r, Q, hc, hr, hrle, hfac, hQ, hrough⟩ :=
        Finset.mem_filter.mp hp
      have hprime := (Finset.mem_filter.mp hpI).2
      let _ : Fact p.Prime := ⟨hprime⟩
      have hb : (b : ZMod p) ≠ 0 :=
        fun h => hnot ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
      simp only [Finset.mem_union]
      by_cases hord : orderOf (b : ZMod p) = p - 1
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hpI).1, hprime, hnot, hord⟩))
      have hc' : ∀ q : ℕ, q.Prime → q ∣ c → q = 2 := by
        intro q hq hd
        rcases hc with rfl | rfl
        · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
        · change q ∣ 2 * 2 at hd
          rw [hq.dvd_mul] at hd
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hd.elim id id)
      rcases controlled_exception hb hfac hQ hc' hhalf hord with hpow | ⟨q, hqr, hobs⟩
      · refine Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpI, c * r, ?_, ?_, hpow⟩))
        · exact Nat.mul_pos (by rcases hc with rfl | rfl <;> decide) hr
        · have hc4 : (c : ℝ) ≤ 4 := by rcases hc with rfl | rfl <;> norm_num
          rw [Nat.cast_mul]
          exact (mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg r)).trans
            (mul_le_mul_of_nonneg_left hrle (by norm_num))
      · have hq2 : q ≠ 2 := by
          intro he
          exact hhalf (he ▸ hobs.2.2)
        have hqle : (q : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hqr
        exact Or.inr (Finset.mem_filter.mpr
          ⟨hpI, q, hrough q hobs.1 hq2 hqr, hqle.trans hrle, hobs⟩)
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/- Power-product lemmas adapted from Cadamcat/Xu, ArtinPrimitiveRoots/Reduction.lean,
commit 0006d5f8a117b80ccf1e78d56a53e11e61dcb9b3 (Apache-2.0, see LICENSE-XU). -/

private theorem card_primes_above_base_le_power {A N K : ℕ} (hA : 1 < A)
    (hNpos : 0 < N) (hN : N ≤ A ^ K) (s : Finset ℕ)
    (hlarge : ∀ p ∈ s, A < p)
    (hmem : ∀ p ∈ s, p ∈ N.primeFactors) : s.card ≤ K := by
  have hprodDiv : s.prod id ∣ N := by
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hmem).trans (Nat.prod_primeFactors_dvd N)
  have hprodLe : s.prod id ≤ N := Nat.le_of_dvd hNpos hprodDiv
  have hlow : (A + 1) ^ s.card ≤ s.prod id := by
    calc
      (A + 1) ^ s.card = s.prod (fun _ => A + 1) := by simp
      _ ≤ s.prod id := by
        apply Finset.prod_le_prod
        intro p hp
        exact Nat.succ_le_of_lt (hlarge p hp)
  by_contra hk
  have hk' : K + 1 ≤ s.card := by omega
  have hpow : A ^ K < (A + 1) ^ s.card := by
    calc
      A ^ K < A ^ (K + 1) := Nat.pow_lt_pow_right hA (Nat.lt_succ_self K)
      _ ≤ (A + 1) ^ (K + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (A + 1) ^ s.card := Nat.pow_le_pow_right (by omega) hk'
  have : (A + 1) ^ s.card ≤ A ^ K := hlow.trans (hprodLe.trans hN)
  exact (not_lt_of_ge this) hpow

private theorem natAbs_pow_sub_one_le (a : ℤ) (hA : 2 ≤ a.natAbs) {k : ℕ} :
    (a ^ k - 1).natAbs ≤ a.natAbs ^ (k + 1) := by
  let A := a.natAbs
  have hAcast : (A : ℤ) = |a| := Int.natCast_natAbs a
  have hpowpos : 0 < A ^ k := by positivity
  have hpowone : 1 ≤ A ^ k := Nat.succ_le_of_lt hpowpos
  have hpowBound : A ^ k + 1 ≤ A ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hmul := Nat.mul_le_mul_right (A ^ k) hA
    nlinarith
  have htriangle : |a ^ k - 1| ≤ |a| ^ k + 1 := by
    calc
      |a ^ k - 1| = |a ^ k + (-1)| := by simp [sub_eq_add_neg]
      _ ≤ |a ^ k| + |-1| := abs_add_le _ _
      _ = |a| ^ k + 1 := by simp [abs_pow]
  have hboundZ : |a ^ k - 1| ≤ (A ^ (k + 1) : ℤ) := by
    calc
      |a ^ k - 1| ≤ |a| ^ k + 1 := htriangle
      _ = (A ^ k + 1 : ℕ) := by rw [← hAcast]; simp
      _ ≤ (A ^ (k + 1) : ℕ) := by exact_mod_cast hpowBound
      _ = (A ^ (k + 1) : ℤ) := by norm_cast
  have hnatZ : ((a ^ k - 1).natAbs : ℤ) ≤ (A ^ (k + 1) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact hboundZ
  exact_mod_cast hnatZ

private theorem shortExponentProduct_bound (a : ℤ) (ha : 1 < |a|) (J : ℕ) :
    0 < (∏ k ∈ Finset.range J, (a ^ (k + 1) - 1).natAbs) ∧
      (∏ k ∈ Finset.range J, (a ^ (k + 1) - 1).natAbs) ≤
        a.natAbs ^ (J * (J + 1)) := by
  let A := a.natAbs
  have hA : 2 ≤ A := by
    have h : (1 : ℤ) < (A : ℤ) := by simpa [A, Int.natCast_natAbs] using ha
    have hNat : 1 < A := by exact_mod_cast h
    omega
  have hpos : ∀ k ∈ Finset.range J, 0 < (a ^ (k + 1) - 1).natAbs := by
    intro k hk
    have hn : 0 < k + 1 := Nat.succ_pos k
    have hpow : a ^ (k + 1) ≠ 1 := by
      intro h
      have hAbs : |a| ^ (k + 1) = 1 := by
        simpa [abs_pow] using congrArg (fun z : ℤ => |z|) h
      have hbase : 1 < A := by omega
      have hpowNat : 1 < A ^ (k + 1) := Nat.one_lt_pow hn.ne' hbase
      have hlt : (1 : ℤ) < |a| ^ (k + 1) := by
        have hcast : (1 : ℤ) < (A ^ (k + 1) : ℕ) := by exact_mod_cast hpowNat
        simpa [A, Int.natCast_natAbs] using hcast
      omega
    have hsub : a ^ (k + 1) - 1 ≠ 0 := by
      intro h
      exact hpow (sub_eq_zero.mp h)
    have hnAbs : (a ^ (k + 1) - 1).natAbs ≠ 0 := by
      intro hz
      have habs : |a ^ (k + 1) - 1| = 0 := by
        calc
          |a ^ (k + 1) - 1| = ((a ^ (k + 1) - 1).natAbs : ℤ) :=
            (Int.natCast_natAbs _).symm
          _ = 0 := by exact_mod_cast hz
      exact hsub (abs_eq_zero.mp habs)
    exact Nat.pos_of_ne_zero hnAbs
  have hbound : ∀ k ∈ Finset.range J,
      (a ^ (k + 1) - 1).natAbs ≤ A ^ (J + 1) := by
    intro k hk
    have hklt : k < J := Finset.mem_range.mp hk
    have hlocal := natAbs_pow_sub_one_le a hA (k := k + 1)
    have hexp : k + 2 ≤ J + 1 := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 0 < A) hexp
    exact le_trans hlocal (by simpa [A] using hpow)
  refine ⟨Finset.prod_pos hpos, ?_⟩
  calc
    (∏ k ∈ Finset.range J, (a ^ (k + 1) - 1).natAbs) ≤
        ∏ k ∈ Finset.range J, A ^ (J + 1) := by
      apply Finset.prod_le_prod
      intro k hk
      exact hbound k hk
    _ = (A ^ (J + 1)) ^ J := by simp
    _ = A ^ (J * (J + 1)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    _ = _ := rfl

private theorem power_card_le (b : ℤ) (hb : 1 < |b|) (ε x : ℝ)
    (hx : (b.natAbs : ℝ) + 1 ≤ x) :
    (powerExceptions b ε x).card ≤ ⌈4 * x ^ ε⌉₊ * (⌈4 * x ^ ε⌉₊ + 1) := by
  let J := ⌈4 * x ^ ε⌉₊
  let N : ℕ := ∏ k ∈ Finset.range J, (b ^ (k + 1) - 1).natAbs
  obtain ⟨hpos, hN⟩ := shortExponentProduct_bound b hb J
  have hA : 1 < b.natAbs := by exact_mod_cast (Int.natCast_natAbs b).symm ▸ hb
  let S := N.primeFactors.filter fun p => b.natAbs < p
  have hS := card_primes_above_base_le_power hA hpos hN S
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ hp => (Finset.mem_filter.mp hp).1)
  refine (Finset.card_le_card ?_).trans hS
  intro p hp
  obtain ⟨hpI, j, hj, hjle, hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI', hprime⟩ := Finset.mem_filter.mp hpI
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs]
  have hpx := (Nat.floor_lt hx0).mp (Finset.mem_Ioc.mp hpI').1
  have hjJ : j ≤ J := by exact_mod_cast hjle.trans (Nat.le_ceil (4 * x ^ ε))
  have hidx : j - 1 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
  have hfactor := Finset.dvd_prod_of_mem (fun k => (b ^ (k + 1) - 1).natAbs) hidx
  rw [show j - 1 + 1 = j by omega] at hfactor
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hprime, (Int.natCast_dvd.mp hd).trans hfactor, hpos.ne'⟩,
    by exact_mod_cast (show (b.natAbs : ℝ) < (p : ℝ) by linarith)⟩

/-- The large-factor exceptions are negligible without any analytic prime estimates. -/
theorem powerExceptions_eventually (b : ℤ) (hb : 1 < |b|) {ε : ℝ}
    (hε : 0 < ε) (hε' : 2 * ε < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x in atTop, ((powerExceptions b ε x).card : ℝ) ≤ η * (x / Real.log x) := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < 1 - 2 * ε by linarith)).bound
    (show 0 < η / 30 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((b.natAbs : ℝ) + 1),
    hsmall] with x hx hxB hlogSmall
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  let t : ℝ := x ^ ε
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) hε.le
  let J := ⌈4 * t⌉₊
  have hj : (J : ℝ) ≤ 4 * t + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * t)).le
  have hcount : ((powerExceptions b ε x).card : ℝ) ≤ (J : ℝ) * (J + 1) := by
    exact_mod_cast power_card_le b hb ε x hxB
  have hcount' : ((powerExceptions b ε x).card : ℝ) ≤ 30 * x ^ (2 * ε) := by
    calc
      _ ≤ (J : ℝ) * (J + 1) := hcount
      _ ≤ (5 * t) * (6 * t) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = 30 * x ^ (2 * ε) := by
        dsimp [t]
        rw [show (2 : ℝ) * ε = ε + ε by ring, Real.rpow_add hx0]
        ring
  rw [Real.norm_eq_abs, abs_of_pos hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hlogSmall
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  calc
    _ ≤ (30 * x ^ (2 * ε)) * Real.log x := mul_le_mul_of_nonneg_right hcount' hlog.le
    _ ≤ (30 * x ^ (2 * ε)) * (η / 30 * x ^ (1 - 2 * ε)) :=
      mul_le_mul_of_nonneg_left hlogSmall (by positivity)
    _ = η * x := by
      rw [show (30 * x ^ (2 * ε)) * (η / 30 * x ^ (1 - 2 * ε)) =
        η * (x ^ (2 * ε) * x ^ (1 - 2 * ε)) by ring, ← Real.rpow_add hx0,
        show 2 * ε + (1 - 2 * ε) = 1 by ring, Real.rpow_one]

def residuePrimes (b : ℤ) (x : ℝ) (q : ℕ) : Finset ℕ :=
  (intervalPrimes x).filter fun p => ResidueObstruction b p q

theorem residuePrimes_card_eq_ncard (b : ℤ) (x : ℝ) (hx : 0 ≤ x)
    {q : ℕ} (hq : q.Prime) :
    (residuePrimes b x q).card =
      ({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ q ∣ p - 1 ∧
        (b : ZMod p) ^ ((p - 1) / q) = 1} : Set ℕ).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, residuePrimes, intervalPrimes, Finset.mem_filter, Finset.mem_Ioc,
    Nat.floor_lt hx, Nat.le_floor_iff (by positivity : 0 ≤ 2 * x), ResidueObstruction,
    Set.mem_ofPred_eq, hq, true_and]
  tauto

private theorem sum_Ioc_reciprocal_products {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (∑ q ∈ Finset.Ioc m n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
      1 / (m : ℝ) - 1 / (n : ℝ) := by
  have hterm (q : ℕ) (hq : m < q) :
      (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
        1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
    have hq1 : 1 ≤ q := by omega
    have hq2 : 0 < q := by omega
    have hqm : 0 < q - 1 := by omega
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq1]
      simp
    rw [hcast]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq2)
    have hqmR : (q : ℝ) - 1 ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hqm)
    field_simp
    ring
  induction n, hmn using Nat.le_induction with
  | base => simp
  | @succ n hmn ih =>
      rw [Finset.sum_Ioc_succ_top hmn]
      have hn : 0 < n := lt_of_lt_of_le hm hmn
      have hlast := hterm (n + 1) (by omega)
      rw [ih, hlast]
      push_cast
      ring

/-- Only the fixed-width single-field input is assumed. The reciprocal factors telescope over
all integers, giving the required `O(1/Y)` tail without any prime-tail estimate. -/
theorem residue_sum_eventually {b : ℤ} {ε δ C : ℝ} {q₀ : ℕ}
    (hεδ : ε < δ) (hC : 0 < C)
    (hSplit : ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, q.Prime → q₀ ≤ q → (q : ℝ) ≤ x ^ ε →
      ((residuePrimes b x q).card : ℝ) ≤
        C * (x / Real.log x / ((q : ℝ) * ((q : ℝ) - 1)) + x ^ (1 - δ)))
    (Y : ℝ) (hY : (q₀ : ℝ) ≤ Y) (hY2 : 2 ≤ Y) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x in atTop, ((residueExceptions b ε Y x).card : ℝ) ≤
      (2 * C / Y + η) * (x / Real.log x) := by
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hεδ)).bound
    (show 0 < η / C by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall, hSplit] with x hx hlogsmall hxSplit
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have ht : 0 ≤ x / Real.log x := (div_pos hx0 hlog).le
  let m := ⌊Y⌋₊
  let n := ⌊x ^ ε⌋₊
  let Q := (Finset.Ioc m n).filter Nat.Prime
  have hY0 : 0 ≤ Y := by linarith
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_floor_iff hY0 |>.mpr (by exact_mod_cast hY2))
  have hn0 : 0 ≤ x ^ ε := by positivity
  have hQ (q : ℕ) (hq : q ∈ Q) := Finset.mem_filter.mp hq
  have hcover : residueExceptions b ε Y x ⊆ Q.biUnion (residuePrimes b x) := by
    intro p hp
    obtain ⟨hpI, q, hy, hqx, hobs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hY0).mpr hy, (Nat.le_floor_iff hn0).mpr hqx⟩, hobs.1⟩,
      Finset.mem_filter.mpr ⟨hpI, hobs⟩⟩
  have hcard : ((residueExceptions b ε Y x).card : ℝ) ≤ ∑ q ∈ Q, ((residuePrimes b x q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  by_cases hmn : m ≤ n
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hrecip : ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 / Y := by
      have hsub : Q ⊆ Finset.Ioc m n := Finset.filter_subset _ _
      have htail :
          (∑ q ∈ Finset.Ioc m n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (m : ℝ) := by
        rw [sum_Ioc_reciprocal_products (by omega) hmn]
        have hn0 : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
      calc
        _ ≤ ∑ q ∈ Finset.Ioc m n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by
            intro q hq hqQ
            have hqpos : 2 ≤ q := by
              have := Finset.mem_Ioc.mp hq
              omega
            have hqminus : 1 ≤ q - 1 := by omega
            have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ q)]
              simp
            rw [← hcast]
            have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
            have hqmR : 0 < ((q - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < q - 1 by omega)
            positivity)
        _ ≤ 1 / (m : ℝ) := htail
        _ ≤ 2 / Y := by
          rw [div_le_div_iff₀ hmR (by linarith : 0 < Y)]
          have hfloor : Y < (m : ℝ) + 1 := by
            simpa [m] using (Nat.lt_floor_add_one Y)
          nlinarith
    have hN : (Q.card : ℝ) ≤ x ^ ε := by
      have hcardQ : Q.card ≤ n := (Finset.card_filter_le ..).trans (by simp)
      exact (show (Q.card : ℝ) ≤ n by exact_mod_cast hcardQ).trans (Nat.floor_le hn0)
    have herr : C * (x ^ ε * x ^ (1 - δ)) ≤ η * (x / Real.log x) := by
      simp only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hlogsmall
      have h := mul_le_mul_of_nonneg_left hlogsmall (show 0 ≤ C * x ^ (ε + (1 - δ)) by positivity)
      rw [← mul_div_assoc, le_div_iff₀ hlog, ← Real.rpow_add hx0]
      calc
        _ ≤ (C * x ^ (ε + (1 - δ))) * (η / C * x ^ (δ - ε)) := h
        _ = η * x := by
          rw [show (C * x ^ (ε + (1 - δ))) * (η / C * x ^ (δ - ε)) =
            η * (x ^ (ε + (1 - δ)) * x ^ (δ - ε)) by field_simp,
            ← Real.rpow_add hx0, show ε + (1 - δ) + (δ - ε) = 1 by ring, Real.rpow_one]
    calc
      _ ≤ ∑ q ∈ Q, ((residuePrimes b x q).card : ℝ) := hcard
      _ ≤ ∑ q ∈ Q, C * (x / Real.log x / ((q : ℝ) * ((q : ℝ) - 1)) + x ^ (1 - δ)) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqI, hqp⟩ := hQ q hq
        obtain ⟨hqm, hqn⟩ := Finset.mem_Ioc.mp hqI
        have hyq := (Nat.floor_lt hY0).mp hqm
        exact hxSplit q hqp (by exact_mod_cast hY.trans hyq.le) ((Nat.le_floor_iff hn0).mp hqn)
      _ = C * ((x / Real.log x) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
          (Q.card : ℝ) * x ^ (1 - δ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
        simp [div_eq_mul_inv]
      _ ≤ C * ((x / Real.log x) * (2 / Y) + x ^ ε * x ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hrecip ht)
          (mul_le_mul_of_nonneg_right hN (by positivity))) hC.le
      _ ≤ _ := by
        rw [mul_add, add_mul]
        convert add_le_add_left herr (C * (x / Real.log x * (2 / Y))) using 1 <;> ring
  · have hQempty : Q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have h := Finset.mem_Ioc.mp (hQ q hq).1
      omega
    rw [hQempty, Finset.sum_empty] at hcard
    exact hcard.trans (by positivity)

/-- Conditional exponent-one bound from the candidate lower estimate (Bhargava (33))
 and the summed residue/splitting estimate with a `1/Y` tail. -/
theorem strict_of_count_estimates {b : ℤ} {ε A C Y₀ : ℝ}
    (hb : 1 < |b|) (hε : 0 < ε) (hε' : 2 * ε < 1) (hA : 0 < A) (hC : 0 < C)
    (hCandidates : ∀ Y ≥ Y₀, ∀ᶠ x in atTop,
      A * ε / Real.log Y * (x / Real.log x) ≤ ((candidates b ε Y x).card : ℝ))
    (hResidue : ∀ Y ≥ Y₀, ∀ η > (0 : ℝ), ∀ᶠ x in atTop,
      ((residueExceptions b ε Y x).card : ℝ) ≤
        (C / Y + η) * (x / Real.log x)) :
    ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ≤ ((openPrimes b x).card : ℝ) := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0 < A * ε / (4 * C) by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  let Y := max Y₀ (max 2 T)
  have hYY : Y₀ ≤ Y := le_max_left ..
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYL : 0 < Real.log Y := Real.log_pos (by linarith)
  have hYpos : 0 < Y := by linarith
  have hYsmall := hT Y ((le_max_right _ _).trans (le_max_right _ _))
  simp only [Real.norm_eq_abs, abs_of_pos hYL, id_eq, abs_of_pos hYpos] at hYsmall
  let B := A * ε / Real.log Y
  have hB : 0 < B := by dsimp [B]; positivity
  have htail : C / Y ≤ B / 4 := by
    have hs : Real.log Y * (4 * C) ≤ A * ε * Y :=
      (le_div_iff₀ (show 0 < 4 * C by positivity)).mp (by rwa [div_mul_eq_mul_div] at hYsmall)
    dsimp [B]
    rw [div_div, div_le_div_iff₀ hYpos (by positivity)]
    nlinarith
  apply strict_of_halfOpen
  have hev : ∀ᶠ x in atTop, 2 ≤ x ∧
      (B / 2) * x / Real.log x ≤ ((halfOpenPrimes b x).card : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hCandidates Y hYY,
      hResidue Y hYY (B / 8) (by positivity), powerExceptions_eventually b hb hε hε' (B / 8) (by positivity)]
      with x hx hc hr hp
    refine ⟨hx, ?_⟩
    have hs : 0 ≤ x / Real.log x :=
      div_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hr' := hr.trans (mul_le_mul_of_nonneg_right
      (show C / Y + B / 8 ≤ B / 4 + B / 8 by linarith) hs)
    have hcard : ((candidates b ε Y x).card : ℝ) ≤ (halfOpenPrimes b x).card +
        (powerExceptions b ε x).card + (residueExceptions b ε Y x).card := by
      exact_mod_cast card_candidates_le b ε Y x
    change B * (x / Real.log x) ≤ _ at hc
    rw [mul_div_assoc]
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨B / 2, max 2 X, by positivity, le_max_left _ _, fun x hx => ?_⟩
  exact (hX x ((le_max_right _ _).trans hx)).2

/-- The remaining two inputs, presented in the scales needed for exponent one. -/
def CandidateEstimate (b : ℤ) (ε : ℝ) : Prop :=
  ∃ A Y₀ : ℝ, 0 < A ∧ ∀ Y ≥ Y₀, ∀ᶠ x in atTop,
    A * ε / Real.log Y * (x / Real.log x) ≤ ((candidates b ε Y x).card : ℝ)

/-- Absorb the vanishing error in the Bhargava candidate lower bound, with the
cutoff fixed before taking the limit. `F` can be the archived structured count
once its pointwise comparison has been supplied. -/
theorem candidateEstimate_of_vanishing_error {b : ℤ} {ε A Y₀ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (F : ℝ → ℝ → ℝ)
    (hcompare : ∀ Y ≥ max Y₀ 2, ∀ᶠ x in atTop,
      F Y x ≤ ((candidates b ε Y x).card : ℝ))
    (hcount : ∀ Y ≥ max Y₀ 2, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, (A * ε / Real.log Y + e x) * (x / Real.log x) ≤ F Y x) :
    CandidateEstimate b ε := by
  refine ⟨A / 2, max Y₀ 2, by positivity, fun Y hY => ?_⟩
  obtain ⟨e, he, hbound⟩ := hcount Y hY
  have hY2 : 2 ≤ Y := (le_max_right ..).trans hY
  set k := A * ε / Real.log Y with hk
  have hkpos : 0 < k := by rw [hk]; exact div_pos (mul_pos hA hε) (Real.log_pos (by linarith))
  have hev : ∀ᶠ x in atTop, -(k / 2) < e x :=
    he.eventually (eventually_gt_nhds (by linarith : -(k / 2) < (0 : ℝ)))
  filter_upwards [hcompare Y hY, hbound, hev, eventually_ge_atTop (2 : ℝ)] with x hc hb he hx
  have hk' : A / 2 * ε / Real.log Y = k / 2 := by rw [hk]; ring
  rw [hk']
  exact (mul_le_mul_of_nonneg_right (show k / 2 ≤ k + e x by linarith)
    (div_nonneg (by linarith) (Real.log_nonneg (by linarith)))).trans (hb.trans hc)

/-- Specialization of the error-absorption bridge to Bhargava's archived count. -/
theorem candidateEstimate_of_structured_count {b : ℤ} {ε A Y₀ : ℝ}
    (hε : 0 < ε) (hA : 0 < A)
    (hcount : ∀ Y ≥ Y₀, 1 < Y → ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, (A * ε / Real.log Y + e x) * (x / Real.log x) ≤
        structuredCandidateCount b ε Y x) : CandidateEstimate b ε := by
  apply candidateEstimate_of_vanishing_error (Y₀ := Y₀) hε hA (structuredCandidateCount b ε)
  · intro Y hY
    have hY2 := (le_max_right Y₀ (2 : ℝ)).trans hY
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact structuredCandidateCount_le b ε (by linarith) hx
  · intro Y hY
    have hY2 := (le_max_right Y₀ (2 : ℝ)).trans hY
    exact hcount Y ((le_max_left ..).trans hY) (by linarith)

/-- Lower bound supplied by the single-long-factor statistic *after* restricting to
admissible classes. No factorization law conditioned on Kummer splitting is required. -/
def LongFactorEstimate (b : ℤ) (η : ℝ) : Prop :=
  ∃ A Y₀ : ℝ, 0 < A ∧ ∀ Y ≥ Y₀, ∀ᶠ x in atTop,
    A / Real.log Y * (x / Real.log x) ≤ ((longFactorCandidates b η Y x).card : ℝ)

theorem candidateEstimate_of_longFactor {b : ℤ} {η ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1 / 10) (hηε : η < ε)
    (h : LongFactorEstimate b η) : CandidateEstimate b ε := by
  obtain ⟨A, Y₀, hA, hcount⟩ := h
  have hε : 0 < ε := hη.trans hηε
  refine ⟨A / ε, Y₀, div_pos hA hε, fun Y hY => ?_⟩
  filter_upwards [hcount Y hY, longFactorCandidates_eventually_subset b hη hη₁ hηε]
    with x hx hs
  rw [div_mul_cancel₀ _ hε.ne']
  exact hx.trans (by exact_mod_cast Finset.card_le_card (hs Y))

def SingleFieldEstimate (b : ℤ) (ε δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ᶠ x : ℝ in atTop, ∀ q : ℕ,
    q.Prime → q₀ ≤ q → (q : ℝ) ≤ x ^ ε →
    ((residuePrimes b x q).card : ℝ) ≤
      C * (x / Real.log x / ((q : ℝ) * ((q : ℝ) - 1)) + x ^ (1 - δ))

/-- Exact input adapter for the widened Xu splitting statement. -/
theorem singleFieldEstimate_of_ncard_le_x {b : ℤ} {ε δ : ℝ} (hε : ε ≤ 1)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∃ X : ℝ, ∀ x ≥ X, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      (q : ℝ) ≤ x →
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ q ∣ p - 1 ∧
         (b : ZMod p) ^ ((p - 1) / q) = 1} : Set ℕ).ncard : ℝ) ≤
        C * (x / ((q : ℝ) * ((q : ℝ) - 1) * Real.log x) + x ^ (1 - δ))) :
    SingleFieldEstimate b ε δ := by
  obtain ⟨C, hC, q₀, X, h⟩ := h
  refine ⟨C, hC, q₀, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro q hq hq₀ hqx
  have hqx' : (q : ℝ) ≤ x := hqx.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hε)
  rw [residuePrimes_card_eq_ncard b x (by linarith) hq, div_div, mul_comm (Real.log x)]
  exact h x hx q hq hq₀ hqx'

/-- Normalize the degree-weighted estimate supplied by smoothed prime-ideal
counting. In the polynomial range `q ≤ x^ε ≤ x`, the discriminant factor
`log (2q)` costs at most `2 log x`, uniformly in the auxiliary prime. -/
theorem singleFieldEstimate_of_weighted {b : ℤ} {ε δ : ℝ} (hε : ε ≤ 1)
    {D E : ℝ} (hD : 0 < D) (hE : 0 ≤ E) (q₀ : ℕ)
    (h : ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, q.Prime → q₀ ≤ q → (q : ℝ) ≤ x →
      let n : ℝ := (q : ℝ) * ((q : ℝ) - 1)
      ((residuePrimes b x q).card : ℝ) * (n * Real.log x) ≤
        D * x + E * x ^ (1 - δ) * n * Real.log (2 * q)) :
    SingleFieldEstimate b ε δ := by
  refine ⟨D + 2 * E, by linarith, q₀, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hbound hx
  intro q hq hq₀ hqx
  have hx₀ : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq₀' : (0 : ℝ) < q := by linarith
  have hq₁ : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let n : ℝ := (q : ℝ) * ((q : ℝ) - 1)
  have hn : 0 < n := mul_pos hq₀' hq₁
  have hqx' : (q : ℝ) ≤ x := hqx.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hε)
  have hlogq : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hq₀'.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx, Real.log_le_log hq₀' hqx']
  have hraw := hbound q hq hq₀ hqx'
  change ((residuePrimes b x q).card : ℝ) * (n * Real.log x) ≤ _ at hraw
  change ((residuePrimes b x q).card : ℝ) ≤
    (D + 2 * E) * (x / Real.log x / n + x ^ (1 - δ))
  apply (le_div_iff₀ (mul_pos hn hlog)).2 at hraw
  calc
    _ ≤ _ := hraw
    _ = D * (x / Real.log x / n) + E * x ^ (1 - δ) *
          (Real.log (2 * (q : ℝ)) / Real.log x) := by
      field_simp
      dsimp [n]
      ring
    _ ≤ D * (x / Real.log x / n) + E * x ^ (1 - δ) * 2 := by
      gcongr
      exact (div_le_iff₀ hlog).2 hlogq
    _ ≤ _ := by
      have ht : 0 ≤ x / Real.log x / n := by positivity
      have hu : 0 ≤ x ^ (1 - δ) := by positivity
      nlinarith [mul_nonneg hE ht, mul_nonneg hD.le hu]

/-- Conditional endpoint at the exact leaderboard target. The two estimates are explicit
hypotheses, not axioms or part of the target. -/
theorem target_of_estimates
    (h : ∀ b : ℤ, b ≠ -1 → ¬ IsSquare b →
      ∃ ε δ : ℝ, 0 < ε ∧ 2 * ε < 1 ∧ ε < δ ∧
        CandidateEstimate b ε ∧ SingleFieldEstimate b ε δ) : Target := by
  intro b hb hs
  obtain ⟨ε, δ, hε, hε', hεδ, ⟨A, YA, hA, hCand⟩, ⟨C, hC, q₀, hSplit⟩⟩ := h b hb hs
  let Y₀ := max YA (max 2 (q₀ : ℝ))
  have hY (Y : ℝ) (hY : Y₀ ≤ Y) : YA ≤ Y ∧ 2 ≤ Y ∧ (q₀ : ℝ) ≤ Y :=
    ⟨(le_max_left ..).trans hY, (le_max_left ..).trans ((le_max_right ..).trans hY),
      (le_max_right ..).trans ((le_max_right ..).trans hY)⟩
  exact strict_of_count_estimates (abs_gt_one_of_admissible b hb hs) hε hε' hA
    (show 0 < 2 * C by positivity) (Y₀ := Y₀) (fun Y hY₀ => hCand Y (hY Y hY₀).1)
    (fun Y hY₀ => residue_sum_eventually hεδ hC hSplit Y (hY Y hY₀).2.2 (hY Y hY₀).2.1)

/-- Conditional endpoint using Rogerhu's long predecessor factor route in place of
Bhargava's controlled predecessor estimate. -/
theorem target_of_longFactor_and_splitting
    (h : ∀ b : ℤ, b ≠ -1 → ¬ IsSquare b →
      ∃ η ε δ : ℝ, 0 < η ∧ η < 1 / 10 ∧ η < ε ∧ 2 * ε < 1 ∧ ε < δ ∧
        LongFactorEstimate b η ∧ SingleFieldEstimate b ε δ) : Target := by
  apply target_of_estimates
  intro b hb hs
  obtain ⟨η, ε, δ, hη, hη₁, hηε, hε₁, hεδ, hlong, hsplit⟩ := h b hb hs
  exact ⟨ε, δ, hη.trans hηε, hε₁, hεδ, candidateEstimate_of_longFactor hη hη₁ hηε hlong,
    hsplit⟩

end

#print axioms order_eq_iff_no_obstruction
#print axioms controlled_exception
#print axioms powerExceptions_eventually
#print axioms residue_sum_eventually
#print axioms candidateEstimate_of_structured_count
#print axioms uniform_bound_of_choice_paths
#print axioms singleFieldEstimate_of_ncard_le_x
#print axioms singleFieldEstimate_of_weighted
#print axioms target_of_estimates
#print axioms target_of_longFactor_and_splitting

end PrimitiveRootPrimes
