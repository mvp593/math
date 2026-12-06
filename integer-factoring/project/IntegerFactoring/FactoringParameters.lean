/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactoringSchedule
import IntegerFactoring.CandidateLocalCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Ring

namespace IntegerFactoring

/-- The bounded binary search uses the same degree as the upstream schedule. -/
theorem factoringDegree_eq_nthRoot (bits : Nat) :
    factoringDegree bits = Nat.nthRoot 3 (bits / factoringLog bits) := by
  have hz : 0 < factoringLog bits := by simp [factoringLog]
  obtain ⟨hlo, hhi⟩ := factoringDegree_floor bits
  exact (Nat.nthRoot_eq_of_le_of_lt
    ((Nat.le_div_iff_mul_le hz).mpr hlo) ((Nat.div_lt_iff_lt_mul hz).mpr hhi)).symm

/-- Test a bounded candidate against a supplied divisor list. A scan can
share the same list across all candidates in its range. -/
def trialPrimeOn (n : Nat) (divisors : List Nat) : Bool :=
  decide (2 ≤ n) && divisors.all (fun d => decide (d < 2 ∨ n ≤ d ∨ n % d ≠ 0))

theorem trialPrimeOn_spec {n : Nat} {divisors : List Nat}
    (hdiv : ∀ d, 2 ≤ d → d < n → d ∈ divisors) :
    trialPrimeOn n divisors = true ↔ n.Prime := by
  simp only [trialPrimeOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hlt hdvd => ?_⟩
    have hm := h d (hdiv d hd hlt)
    have hrem := (hm.resolve_left (Nat.not_lt_of_ge hd)).resolve_left (Nat.not_le_of_gt hlt)
    exact hrem (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl hd
    by_cases hlt : d < n
    · exact Or.inr (Or.inr (fun hmod => h d (Nat.le_of_not_gt hd) hlt (Nat.dvd_of_mod_eq_zero hmod)))
    · exact Or.inr (Or.inl (Nat.le_of_not_gt hlt))

def factoringPrimesThrough (bound : Nat) : List Nat :=
  let values := List.range (bound + 1)
  values.filter (fun n => trialPrimeOn n values)

theorem mem_factoringPrimesThrough {bound p : Nat} :
    p ∈ factoringPrimesThrough bound ↔ p ≤ bound ∧ p.Prime := by
  have spec (hp : p ≤ bound) : trialPrimeOn p (List.range (bound + 1)) = true ↔ p.Prime :=
    trialPrimeOn_spec (fun d _ hlt => List.mem_range.mpr (by omega))
  simp only [factoringPrimesThrough, List.mem_filter, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun hp => ⟨hp.1, (spec hp.1).mp hp.2⟩, fun hp => ⟨hp.1, (spec hp.1).mpr hp.2⟩⟩

def factoringPrimorial (degree : Nat) : Nat := (factoringPrimesThrough degree).prod

theorem factoringPrimorial_eq_primorial (degree : Nat) :
    factoringPrimorial degree = primorial degree := by
  have hset : (factoringPrimesThrough degree).toFinset = Nat.primesLE degree := by
    ext p
    simp only [List.mem_toFinset, mem_factoringPrimesThrough, Nat.mem_primesLE]
  have hnd : (factoringPrimesThrough degree).Nodup := (List.nodup_range).filter _
  rw [factoringPrimorial, primorial_eq_prod_primesLE, ← hset]
  simpa only [List.map_id, id_eq] using (List.prod_toFinset id hnd).symm

theorem factoringPrimorial_pos (degree : Nat) : 0 < factoringPrimorial degree := by
  rw [factoringPrimorial_eq_primorial]
  exact primorial_pos _

theorem factoringPrimorial_even {degree : Nat} (hd : 2 ≤ degree) :
    2 * (factoringPrimorial degree / 2) = factoringPrimorial degree := by
  have h : 2 ∣ factoringPrimorial degree := by
    rw [factoringPrimorial_eq_primorial]
    exact Nat.prime_two.dvd_primorial_iff.mpr hd
  have hr := Nat.mod_add_div (factoringPrimorial degree) 2
  simpa only [Nat.mod_eq_zero_of_dvd h, Nat.zero_add] using hr

theorem factoringPrimorial_half_pos {degree : Nat} (hd : 2 ≤ degree) :
    0 < factoringPrimorial degree / 2 := by
  have he := factoringPrimorial_even hd
  have hp := factoringPrimorial_pos degree
  omega

theorem factoringPrimorial_half_odd {degree : Nat} (hd : 2 ≤ degree) :
    Odd (factoringPrimorial degree / 2) := by
  let primes := Nat.primesLE degree
  have hmem : 2 ∈ primes := Nat.mem_primesLE.mpr ⟨hd, Nat.prime_two⟩
  have hp := Finset.prod_erase_mul (s := primes) (fun p : Nat => p) hmem
  have he : (∏ p ∈ primes.erase 2, p) = factoringPrimorial degree / 2 := by
    rw [factoringPrimorial_eq_primorial, primorial_eq_prod_primesLE]
    change _ = (∏ p ∈ primes, p) / 2
    rw [← hp, Nat.mul_div_cancel _ (by decide)]
  rw [← he, ← Nat.coprime_two_left, Nat.coprime_prod_right_iff]
  intro p h
  obtain ⟨hne, hprime⟩ := Finset.mem_erase.mp h
  exact (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primesLE hprime)).mpr hne.symm

def factoringTargetBound (bits : Nat) : Nat := 2 ^ factoringTargetBits bits

/-- The saturation cutoff in binary, before allocating unary slots. -/
def factoringIndexCount (bits : Nat) : Nat :=
  2 ^ (factoringTargetBits bits + bits * Nat.clog 2 (6 * bits) / factoringTargetBits bits)

def factoringIndexCap (bits : Nat) : List Unit :=
  List.replicate (factoringIndexCount bits) ()

theorem factoringIndexCap_length (bits : Nat) :
    (factoringIndexCap bits).length = factoringTargetBound bits *
      2 ^ (bits * Nat.clog 2 (6 * bits) / factoringTargetBits bits) := by
  simp only [factoringIndexCap, factoringIndexCount, factoringTargetBound, List.length_replicate, Nat.pow_add]

theorem factoringIndexCap_two_le {bits : Nat} (hb : 0 < bits) :
    2 ≤ (factoringIndexCap bits).length := by
  have hβ : 0 < factoringTargetBits bits := by
    unfold factoringTargetBits factoringHeight
    exact Nat.mul_pos (by decide) (Nat.mul_pos (factoringDegree_pos hb) (by simp [factoringLog]))
  unfold factoringIndexCap factoringIndexCount
  rw [List.length_replicate]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
    (Nat.le_trans (show 1 ≤ factoringTargetBits bits from hβ) (Nat.le_add_right _ _))

theorem factoringIndexExponent_le {bits : Nat} (hb : 0 < bits) :
    bits * Nat.clog 2 (6 * bits) / factoringTargetBits bits ≤ factoringScale bits := by
  let d := factoringDegree bits
  let z := factoringLog bits
  let β := factoringTargetBits bits
  let v := factoringScale bits
  have hd : 0 < d := factoringDegree_pos hb
  have hz : 0 < z := by simp [z, factoringLog]
  have hβ : 0 < β := by
    change 0 < 1000 * (d * z)
    exact Nat.mul_pos (by decide) (Nat.mul_pos hd hz)
  have hlog : Nat.clog 2 (6 * bits) ≤ z + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    have hbits : bits ≤ 2 ^ z := Nat.lt_log2_self.le
    calc
      6 * bits ≤ 6 * 2 ^ z := Nat.mul_le_mul_left _ hbits
      _ = 2 ^ z * 6 := Nat.mul_comm ..
      _ ≤ 2 ^ z * 2 ^ 3 := Nat.mul_le_mul_left _ (by decide)
  have hbits : bits ≤ 8 * d ^ 3 * z := by
    have hcube : (d + 1) ^ 3 ≤ (2 * d) ^ 3 := Nat.pow_le_pow_left (by omega) _
    rw [Nat.mul_pow] at hcube
    exact (factoringDegree_floor bits).2.le.trans (Nat.mul_le_mul_right _ hcube)
  have hnumerator : bits * Nat.clog 2 (6 * bits) ≤ v * β := by
    calc
      _ ≤ (8 * d ^ 3 * z) * (4 * z) := Nat.mul_le_mul hbits (hlog.trans (by omega))
      _ = 32 * d ^ 3 * z ^ 2 := by ring
      _ ≤ 1000 * d ^ 3 * z ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = v * β := by
        change 1000 * d ^ 3 * z ^ 2 = (d * (d * z)) * (1000 * (d * z))
        ring
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hβ).mpr
  change bits * Nat.clog 2 (6 * bits) < v.succ * β
  rw [Nat.succ_mul v β]
  exact hnumerator.trans_lt (Nat.lt_add_of_pos_right hβ)

theorem factoringIndexCap_length_le {bits : Nat} (hb : 0 < bits) :
    (factoringIndexCap bits).length ≤ 2 ^ (1001 * factoringScale bits) := by
  have h := Nat.le_mul_of_pos_left (factoringHeight bits) (factoringDegree_pos hb)
  have he := factoringIndexExponent_le hb
  unfold factoringIndexCap factoringIndexCount
  rw [List.length_replicate]
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
  unfold factoringTargetBits at he ⊢
  change factoringHeight bits ≤ factoringScale bits at h
  omega

def factoringPrimeWindow (lower upper : Nat) : List Nat :=
  (factoringPrimesThrough upper).filter (fun p => decide (lower < p))

def factoringTargetPrimes (bits : Nat) : List Nat :=
  factoringPrimeWindow (2 ^ (factoringTargetBits bits - 1)) (factoringTargetBound bits)

theorem mem_factoringTargetPrimes {bits p : Nat} :
    p ∈ factoringTargetPrimes bits ↔ p.Prime ∧
      2 ^ (factoringTargetBits bits - 1) < p ∧ p ≤ factoringTargetBound bits := by
  simp only [factoringTargetPrimes, factoringPrimeWindow, List.mem_filter, mem_factoringPrimesThrough,
    decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2, h.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩⟩

theorem factoringTargetPrimes_toFinset (bits : Nat) : (factoringTargetPrimes bits).toFinset =
    Nat.primesLE (2 ^ factoringTargetBits bits) \ Nat.primesLE (2 ^ (factoringTargetBits bits - 1)) := by
  ext p
  simp only [List.mem_toFinset, mem_factoringTargetPrimes, factoringTargetBound, Finset.mem_sdiff,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨hhi, hp⟩, fun h => Nat.not_le_of_gt hlo h.1⟩
  · rintro ⟨⟨hhi, hp⟩, hno⟩
    exact ⟨hp, Nat.lt_of_not_ge (fun h => hno ⟨h, hp⟩), hhi⟩

theorem factoringTargetBits_grows (lower : Nat) :
    ∃ cutoff, ∀ bits ≥ cutoff, lower ≤ factoringTargetBits bits := by
  obtain ⟨cutoff, hdegree⟩ := factoringDegree_grows lower
  refine ⟨cutoff, fun bits hbits => ?_⟩
  have hlog : 0 < factoringLog bits := by simp [factoringLog]
  calc
    lower ≤ factoringDegree bits := hdegree bits hbits
    _ ≤ factoringHeight bits := Nat.le_mul_of_pos_right _ hlog
    _ ≤ factoringTargetBits bits := Nat.le_mul_of_pos_left _ (by decide)

theorem factoringTarget_degree_lt {bits p : Nat} (hb : 0 < bits)
    (hp : p ∈ factoringTargetPrimes bits) : factoringDegree bits < p := by
  have hh : factoringDegree bits ≤ factoringHeight bits :=
    Nat.le_mul_of_pos_right _ (by simp [factoringLog])
  have hd := factoringDegree_pos hb
  have he : factoringDegree bits ≤ factoringTargetBits bits - 1 := by
    unfold factoringTargetBits
    omega
  calc
    factoringDegree bits < 2 ^ factoringDegree bits := Nat.lt_two_pow_self
    _ ≤ 2 ^ (factoringTargetBits bits - 1) := Nat.pow_le_pow_right (by decide) he
    _ < p := (mem_factoringTargetPrimes.mp hp).2.1

theorem factoringTarget_coprime_primorial {bits p : Nat} (hb : 0 < bits)
    (hp : p ∈ factoringTargetPrimes bits) : p.Coprime (factoringPrimorial (factoringDegree bits)) := by
  have prime := (mem_factoringTargetPrimes.mp hp).1
  rw [factoringPrimorial_eq_primorial, prime.coprime_iff_not_dvd, prime.dvd_primorial_iff]
  exact Nat.not_le_of_gt (factoringTarget_degree_lt hb hp)

/-- Count ceiling divisions by three, preserving the count once the
quotient is at most one. -/
def ceilThirdStep (state : Nat × Nat) : Nat × Nat :=
  if 1 < state.1 then ((state.1 + 3 - 1) / 3, state.2 + 1) else state

theorem ceilThirdFold_bounds (slots : List Bool) (state : Nat × Nat) :
    let out := slots.foldl (fun s _ => ceilThirdStep s) state
    out.1 ≤ state.1 ∧ out.2 ≤ state.2 + slots.length := by
  induction slots generalizing state with
  | nil => simp
  | cons _ slots ih =>
    have hs : (ceilThirdStep state).1 ≤ state.1 ∧ (ceilThirdStep state).2 ≤ state.2 + 1 := by
      unfold ceilThirdStep
      split <;> (try dsimp only) <;> omega
    obtain ⟨h₁, h₂⟩ := ih (ceilThirdStep state)
    exact ⟨Nat.le_trans h₁ hs.1, by
      simp only [List.foldl_cons, List.length_cons]
      omega⟩

theorem ceilThirdFold_count (slots : List Bool) (state : Nat × Nat) :
    (slots.foldl (fun s _ => ceilThirdStep s) state).2 = state.2 + min slots.length (Nat.clog 3 state.1) := by
  induction slots generalizing state with
  | nil => simp
  | cons _ slots ih =>
    rw [List.foldl_cons, ih]
    by_cases h : 1 < state.1
    · have he := Nat.clog_of_one_lt (by decide : 1 < (3 : Nat)) h
      simp only [ceilThirdStep, if_pos h, List.length_cons]
      omega
    · have he := Nat.clog_of_right_le_one (b := 3) (Nat.le_of_not_gt h)
      simp [ceilThirdStep, h, he]

theorem clog_three_le_bitLength (n : Nat) : Nat.clog 3 n ≤ n.bits.length := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.size_eq_bits_len]
  exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 3) _)

/-- The amplitude floor used by every target prime in the fixed window. -/
def factoringAmplitude (n : Nat) : Nat :=
  let bits := factoringLog n
  6 * factoringGuard bits * factoringTargetBound bits * factoringPrimorial (factoringDegree bits) *
    factoringRootBase n * factoringBracketBudget bits

def factoringLeadingExponent (n : Nat) : Nat :=
  let bits := factoringLog n
  let degree := factoringDegree bits
  let baseline := (factoringPrimorial degree / 2) * (factoringWidth bits) ^ degree
  max 1 (Nat.clog 3 ((factoringAmplitude n - 1) / baseline + 1))

def factoringLeadingCoefficient (n : Nat) : Nat :=
  (factoringPrimorial (factoringDegree (factoringLog n)) / 2) * 3 ^ factoringLeadingExponent n

theorem factoringLeadingCoefficient_pos {n : Nat} (hd : 2 ≤ factoringDegree (factoringLog n)) :
    0 < factoringLeadingCoefficient n := by
  exact Nat.mul_pos (factoringPrimorial_half_pos hd) (Nat.pow_pos (by decide))

theorem factoringLeadingCoefficient_odd {n : Nat} (hd : 2 ≤ factoringDegree (factoringLog n)) :
    Odd (factoringLeadingCoefficient n) := by
  exact (factoringPrimorial_half_odd hd).mul ((by decide : Odd (3 : Nat)).pow)

theorem factoringLeadingCoefficient_amplitude {n : Nat} (hd : 2 ≤ factoringDegree (factoringLog n)) :
    factoringAmplitude n ≤ factoringLeadingCoefficient n *
      (factoringWidth (factoringLog n)) ^ factoringDegree (factoringLog n) := by
  let bits := factoringLog n
  let degree := factoringDegree bits
  let width := factoringWidth bits
  let half := factoringPrimorial degree / 2
  let base := half * width ^ degree
  let demand := factoringAmplitude n
  let quot := (demand - 1) / base + 1
  have hb : 0 < base := Nat.mul_pos (factoringPrimorial_half_pos hd) (Nat.pow_pos (Nat.two_pow_pos _))
  have hrem := Nat.mod_lt (demand - 1) hb
  have hmod := Nat.mod_add_div (demand - 1) base
  have hquot : demand ≤ base * quot := by
    dsimp only [quot]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow : quot ≤ 3 ^ factoringLeadingExponent n :=
    (Nat.le_pow_clog (by decide) quot).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  calc
    _ ≤ base * quot := hquot
    _ ≤ base * 3 ^ factoringLeadingExponent n := Nat.mul_le_mul_left _ hpow
    _ = _ := by unfold factoringLeadingCoefficient; dsimp only [base, half, degree, width, bits]; ac_rfl

theorem factoringLeadingCoefficient_amplitude_upper (n : Nat) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    let scale := (factoringWidth bits) ^ degree
    factoringLeadingCoefficient n * scale ≤
      3 * (factoringAmplitude n + (factoringPrimorial degree / 2) * scale) := by
  let bits := factoringLog n
  let degree := factoringDegree bits
  let scale := (factoringWidth bits) ^ degree
  let half := factoringPrimorial degree / 2
  let base := half * scale
  let demand := factoringAmplitude n
  let quot := (demand - 1) / base + 1
  have hquot : base * quot ≤ demand + base := by
    have h := Nat.mod_add_div (demand - 1) base
    dsimp only [quot]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow : 3 ^ max 1 (Nat.clog 3 quot) ≤ 3 * quot := by
    by_cases h : 1 < quot
    · have hpos := Nat.clog_pos (by decide : 1 < (3 : Nat)) h
      have hlt := Nat.pow_pred_clog_lt_self 3 h
      rw [max_eq_right hpos]
      have he := Nat.succ_pred_eq_of_pos hpos
      calc
        _ = (3 : Nat) ^ (Nat.clog 3 quot).pred * 3 := by rw [← Nat.pow_succ, he]
        _ ≤ quot * 3 := Nat.mul_le_mul_right _ hlt.le
        _ = _ := Nat.mul_comm _ _
    · have hq : quot = 1 := Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.succ_le_succ (Nat.zero_le _))
      simp [hq]
  change factoringLeadingCoefficient n * scale ≤ 3 * (demand + base)
  calc
    _ = base * 3 ^ max 1 (Nat.clog 3 quot) := by
      change (half * 3 ^ max 1 (Nat.clog 3 quot)) * scale = (half * scale) * 3 ^ max 1 (Nat.clog 3 quot)
      ac_rfl
    _ ≤ base * (3 * quot) := Nat.mul_le_mul_left _ hpow
    _ = 3 * (base * quot) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hquot

theorem factoringLeadingCoefficient_target_coprime {n target : Nat}
    (hd : 3 ≤ factoringDegree (factoringLog n)) (htarget : target ∈ factoringTargetPrimes (factoringLog n)) :
    target.Coprime (factoringLeadingCoefficient n) := by
  have hb : 0 < factoringLog n := by simp [factoringLog]
  have hp := (mem_factoringTargetPrimes.mp htarget).1
  have hP := factoringTarget_coprime_primorial hb htarget
  have h3 : 3 < target := hd.trans_lt (factoringTarget_degree_lt hb htarget)
  have he := factoringPrimorial_even (show 2 ≤ factoringDegree (factoringLog n) by omega)
  have hhalf : target.Coprime (factoringPrimorial (factoringDegree (factoringLog n)) / 2) := by
    rw [← he] at hP
    exact (Nat.coprime_mul_iff_right.mp hP).2
  have hthree : target.Coprime 3 :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt h3) (Nat.le_of_dvd (by decide) h))
  exact Nat.coprime_mul_iff_right.mpr ⟨hhalf, hthree.pow_right _⟩

theorem factoringLeadingCoefficient_target_amplitude {n target : Nat}
    (hd : 2 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n)) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    6 * factoringGuard bits * (factoringPrimorial degree * target) * factoringRootBase n *
        factoringBracketBudget bits ≤
      factoringLeadingCoefficient n * (factoringWidth bits) ^ degree := by
  let bits := factoringLog n
  let P := factoringPrimorial (factoringDegree bits)
  have h := Nat.mul_le_mul_left P (mem_factoringTargetPrimes.mp htarget).2.2
  have hcap : P * target ≤ factoringTargetBound bits * P := by
    rw [Nat.mul_comm (factoringTargetBound bits) P]
    exact h
  apply Nat.le_trans _ (factoringLeadingCoefficient_amplitude hd)
  unfold factoringAmplitude
  dsimp only [bits, P] at hcap ⊢
  calc
    _ ≤ (6 * factoringGuard (factoringLog n) *
          (factoringTargetBound (factoringLog n) * factoringPrimorial (factoringDegree (factoringLog n)))) *
          factoringRootBase n * factoringBracketBudget (factoringLog n) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcap))
    _ = _ := by ac_rfl

def factoringNarrowBound (bits : Nat) : Nat := 2 * bits ^ 2 * factoringBoxScale bits

def factoringCoefficientBox (bits : Nat) : List Perturbation :=
  let u := List.range' 1 (2 * factoringBracketBudget bits)
  let v := List.range' 1 (factoringNarrowBound bits)
  coefficientBox u v u v

theorem factoringCoefficientBox_side_bound {bits : Nat} {p : Perturbation}
    (hp : p ∈ factoringCoefficientBox bits) (second : Bool) :
    let uv := if second then p.2 else p.1
    uv.1 + uv.2 * factoringWidth bits ≤ 4 * factoringBracketBudget bits := by
  have side (u v : Nat) (hu : u ∈ List.range' 1 (2 * factoringBracketBudget bits))
      (hv : v ∈ List.range' 1 (2 * bits ^ 2 * factoringBoxScale bits)) :
      u + v * factoringWidth bits ≤ 4 * factoringBracketBudget bits := by
    have hu' : u ≤ 2 * factoringBracketBudget bits := by
      have := (List.mem_range'_1.mp hu).2
      omega
    have hv' : v ≤ 2 * bits ^ 2 * factoringBoxScale bits := by
      have := (List.mem_range'_1.mp hv).2
      omega
    calc
      _ ≤ 2 * factoringBracketBudget bits + (2 * bits ^ 2 * factoringBoxScale bits) * factoringWidth bits :=
        Nat.add_le_add hu' (Nat.mul_le_mul_right _ hv')
      _ = _ := by
        unfold factoringBracketBudget
        simp only [Nat.mul_assoc]
        omega
  obtain ⟨hl, hr⟩ := coefficientBox_mem.mp hp
  cases second
  · exact side _ _ hl.1 hl.2
  · exact side _ _ hr.1 hr.2

theorem factoringCoefficientBox_length (bits : Nat) :
    (factoringCoefficientBox bits).length =
      (2 * factoringBracketBudget bits * (2 * bits ^ 2 * factoringBoxScale bits)) *
      (2 * factoringBracketBudget bits * (2 * bits ^ 2 * factoringBoxScale bits)) := by
  simp only [factoringCoefficientBox, factoringNarrowBound, coefficientBox_length, List.length_range']

theorem factoringTargetPrimes_length_le (bits : Nat) :
    (factoringTargetPrimes bits).length ≤ factoringTargetBound bits + 1 := by
  unfold factoringTargetPrimes factoringPrimeWindow factoringPrimesThrough
  exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans_eq List.length_range)

/-- The enumeration count for the fixed target window and four coefficient
coordinates, before evaluating any of the candidates. -/
theorem factoringCandidateCount_le {bits : Nat} (hb : 0 < bits) :
    (factoringTargetPrimes bits).length * (factoringCoefficientBox bits).length ≤
      2 ^ (421013 * factoringScale bits) := by
  let z := factoringLog bits
  let h := factoringHeight bits
  let v := factoringScale bits
  let narrow := 1 + 2 * z + 100000 * v
  let wide := narrow + 10000 * h
  have hd := factoringDegree_pos hb
  have hz : 0 < z := by simp [z, factoringLog]
  have hzh : z ≤ h := Nat.le_mul_of_pos_left _ hd
  have hhv : h ≤ v := Nat.le_mul_of_pos_left _ hd
  have hv : 0 < v := (Nat.lt_of_lt_of_le hz hzh).trans_le hhv
  have hbz : bits ≤ 2 ^ z := Nat.lt_log2_self.le
  have hb2 : bits ^ 2 ≤ 2 ^ (2 * z) := by
    rw [Nat.mul_comm 2 z, Nat.pow_mul]
    exact Nat.pow_le_pow_left hbz _
  have hshort : 2 * bits ^ 2 * factoringBoxScale bits ≤ 2 ^ narrow := by
    change 2 * bits ^ 2 * 2 ^ (100000 * v) ≤ 2 ^ (1 + 2 * z + 100000 * v)
    rw [Nat.pow_add 2 (1 + 2 * z) (100000 * v), Nat.pow_add 2 1 (2 * z), Nat.pow_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb2)
  have hwide : 2 * factoringBracketBudget bits ≤ 2 ^ wide := by
    calc
      _ = (2 * bits ^ 2 * factoringBoxScale bits) * factoringWidth bits := by
        unfold factoringBracketBudget
        ac_rfl
      _ ≤ 2 ^ narrow * 2 ^ (10000 * h) := Nat.mul_le_mul_right _ hshort
      _ = _ := (Nat.pow_add ..).symm
  have hcell : 2 * factoringBracketBudget bits * (2 * bits ^ 2 * factoringBoxScale bits) ≤
      2 ^ (wide + narrow) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hwide hshort
  have hbox : (factoringCoefficientBox bits).length ≤ 2 ^ ((wide + narrow) + (wide + narrow)) := by
    rw [factoringCoefficientBox_length, Nat.pow_add]
    exact Nat.mul_le_mul hcell hcell
  have hwindow : (factoringTargetPrimes bits).length ≤ 2 ^ (1000 * h + 1) := by
    refine (factoringTargetPrimes_length_le bits).trans ?_
    change 2 ^ (1000 * h) + 1 ≤ 2 ^ (1000 * h + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    have := Nat.two_pow_pos (1000 * h)
    omega
  calc
    _ ≤ 2 ^ (1000 * h + 1) * 2 ^ ((wide + narrow) + (wide + narrow)) :=
      Nat.mul_le_mul hwindow hbox
    _ = 2 ^ (1000 * h + 1 + ((wide + narrow) + (wide + narrow))) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [wide, narrow]; omega)

/-- One common schedule covers the CRT moduli and the cofactor. The
primorial is at most four to the power of the degree. -/
def factoringCandidateSlots (n target : Nat) : List Bool :=
  List.replicate (max (factoringLog n) (max (2 * factoringDegree (factoringLog n) + 1)
    (factoringLog target))) true

theorem factoringCandidateSlots_bounds (n target : Nat) :
    let bound := 2 ^ (factoringCandidateSlots n target).length
    n < bound ∧ factoringPrimorial (factoringDegree (factoringLog n)) / 2 < bound ∧ target < bound := by
  let bits := factoringLog n
  let d := factoringDegree bits
  have hlen : (factoringCandidateSlots n target).length = max bits (max (2 * d + 1) (factoringLog target)) :=
    List.length_replicate
  have hP : factoringPrimorial d ≤ 2 ^ (2 * d) := by
    rw [factoringPrimorial_eq_primorial, Nat.pow_mul]
    exact primorial_le_four_pow d
  have hsmall : factoringPrimorial d / 2 < 2 ^ (2 * d + 1) := by
    exact (Nat.div_le_self _ _).trans_lt
      (hP.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  dsimp only
  rw [hlen]
  refine ⟨Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)), ?_, ?_⟩
  · exact hsmall.trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
  · exact Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _)))

/-- Construct the two field polynomials using the cofactor's fixed
parameters and the selected target and perturbation. -/
def factoringCandidateFields (n target : Nat) (p : Perturbation) :
    Option (List Int × List Int) :=
  let bits := factoringLog n
  let degree := factoringDegree bits
  constructCandidatePolynomials n (factoringRootBase n) degree (factoringWidth bits)
    (factoringPrimorial degree) target (factoringLeadingCoefficient n) (factoringCandidateSlots n target) p

def factoringCRTModulus (n target : Nat) : Nat :=
  factoringPrimorial (factoringDegree (factoringLog n)) * target

/-- In the large-degree branch the CRT modulus is smaller than the
cofactor. A nontrivial GCD therefore immediately yields a divisor. -/
theorem factoringCRTModulus_lt {n target : Nat} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n)) :
    factoringCRTModulus n target < n := by
  let bits := factoringLog n
  let d := factoringDegree bits
  let z := factoringLog bits
  let h := factoringHeight bits
  have hd : 10004 ≤ d := hlarge
  have hh : d ≤ h := Nat.le_mul_of_pos_right _ (by simp [z, factoringLog])
  have hmul : 10004 * h ≤ d * h := Nat.mul_le_mul_right _ hd
  have hpow : d * h ≤ d ^ 3 * z := by
    calc
      d * h ≤ d ^ 2 * h := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = _ := by
        change d ^ 2 * (d * z) = d ^ 3 * z
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
  have hsize : 2 * d + 1000 * h + 1 < bits := by
    have hf := (factoringDegree_floor bits).1
    change d ^ 3 * z ≤ bits at hf
    omega
  have hbits : 2 * d + 1000 * h < n.log2 := by
    change 2 * d + 1000 * h + 1 < n.log2 + 1 at hsize
    omega
  have hP : factoringPrimorial d ≤ 2 ^ (2 * d) := by
    rw [factoringPrimorial_eq_primorial, Nat.pow_mul]
    exact primorial_le_four_pow d
  have hT : target ≤ 2 ^ (1000 * h) := (mem_factoringTargetPrimes.mp htarget).2.2
  calc
    _ ≤ 2 ^ (2 * d) * 2 ^ (1000 * h) := Nat.mul_le_mul hP hT
    _ = 2 ^ (2 * d + 1000 * h) := (Nat.pow_add ..).symm
    _ < 2 ^ n.log2 := Nat.pow_lt_pow_right (by decide) hbits
    _ ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)

def factoringCandidateFieldsOrDivisor (n target : Nat) (p : Perturbation) :
    Option (Sum Nat (List Int × List Int)) :=
  match properGcd n (factoringCRTModulus n target) with
  | some d => some (.inl d)
  | none => (factoringCandidateFields n target p).map Sum.inr

theorem factoringCandidateFieldsOrDivisor_sound {n target d : Nat} {p : Perturbation}
    (h : factoringCandidateFieldsOrDivisor n target p = some (.inl d)) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  cases hg : properGcd n (factoringCRTModulus n target) with
  | none =>
    cases hf : factoringCandidateFields n target p <;> simp [factoringCandidateFieldsOrDivisor, hg, hf] at h
  | some a =>
    have he : a = d := by simpa [factoringCandidateFieldsOrDivisor, hg] using h
    subst a
    exact properGcd_sound hg

theorem factoringCandidateFieldsOrDivisor_coprime {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (h : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    (factoringCRTModulus n target).gcd n = 1 ∧ factoringCandidateFields n target p = some fields := by
  cases hg : properGcd n (factoringCRTModulus n target) with
  | some d => simp [factoringCandidateFieldsOrDivisor, hg] at h
  | none =>
    have hpos : 0 < factoringCRTModulus n target :=
      Nat.mul_pos (factoringPrimorial_pos _) (mem_factoringTargetPrimes.mp htarget).1.pos
    have hcop := properGcd_none_eq_one_of_lt hn hpos (factoringCRTModulus_lt hn hlarge htarget) hg
    refine ⟨(Nat.gcd_comm _ _).trans hcop, ?_⟩
    cases hf : factoringCandidateFields n target p with
    | none => simp [factoringCandidateFieldsOrDivisor, hg, hf] at h
    | some pair =>
      have he : pair = fields := by simpa [factoringCandidateFieldsOrDivisor, hg, hf] using h
      simpa [hf] using congrArg some he

theorem factoringCandidateFields_root {n target : Nat} {p : Perturbation} {out : List Int × List Int}
    (hn : 0 < n) (hco : (factoringCRTModulus n target).gcd n = 1)
    (h : factoringCandidateFields n target p = some out) :
    let base := Int.ofNat (factoringRootBase n)
    Int.ofNat n ∣ polynomialValue base out.1 ∧ Int.ofNat n ∣ polynomialValue base out.2 := by
  unfold factoringCandidateFields at h
  exact constructCandidatePolynomials_root hn (by simp [factoringRootBase]) hco
    (factoringCandidateSlots_bounds n target).1 (factoringRootBase_spec n hn).2.1 h

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
