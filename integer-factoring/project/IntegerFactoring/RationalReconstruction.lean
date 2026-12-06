/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ModularArithmetic

namespace IntegerFactoring

abbrev ConvergentState := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
abbrev ReconstructedFraction := Int × Nat

/-- Euclidean remainders, preceding convergent, current convergent. -/
def convergentInitial (a b : Nat) : ConvergentState := ((a, b), (0, 1), (1, 0))

def convergentStep (s : ConvergentState) : ConvergentState :=
  if s.1.2 = 0 then s else
    let q := s.1.1 / s.1.2
    (euclidStep s.1, s.2.2, (q * s.2.2.1 + s.2.1.1, q * s.2.2.2 + s.2.1.2))

theorem convergentStep_remainders (s : ConvergentState) :
    (convergentStep s).1 = euclidStep s.1 := by
  by_cases h : s.1.2 = 0 <;> simp [convergentStep, euclidStep, h]

def convergentInvariant (a b : Nat) (s : ConvergentState) : Prop :=
  s.1.1 * s.2.2.1 + s.1.2 * s.2.1.1 = a ∧
    s.1.1 * s.2.2.2 + s.1.2 * s.2.1.2 = b

theorem convergentInitial_invariant (a b : Nat) : convergentInvariant a b (convergentInitial a b) := by
  simp [convergentInvariant, convergentInitial]

theorem convergentStep_invariant {a b : Nat} {s : ConvergentState} (h : convergentInvariant a b s) :
    convergentInvariant a b (convergentStep s) := by
  by_cases hz : s.1.2 = 0
  · simpa [convergentStep, hz] using h
  rw [convergentStep, if_neg hz, euclidStep, if_neg hz]
  have he (p r : Nat) :
      s.1.2 * (s.1.1 / s.1.2 * p + r) + (s.1.1 % s.1.2) * p =
        s.1.1 * p + s.1.2 * r := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    calc
      _ = (s.1.2 * (s.1.1 / s.1.2) + s.1.1 % s.1.2) * p + s.1.2 * r := by
        rw [Nat.add_mul]
        ac_rfl
      _ = _ := by rw [Nat.div_add_mod]
  exact ⟨(he _ _).trans h.1, (he _ _).trans h.2⟩

def convergentUnimodular (s : ConvergentState) : Prop :=
  s.2.2.1 * s.2.1.2 + 1 = s.2.1.1 * s.2.2.2 ∨
    s.2.1.1 * s.2.2.2 + 1 = s.2.2.1 * s.2.1.2

theorem convergentInitial_unimodular (a b : Nat) : convergentUnimodular (convergentInitial a b) :=
  Or.inr rfl

theorem convergentStep_unimodular {s : ConvergentState} (h : convergentUnimodular s) :
    convergentUnimodular (convergentStep s) := by
  by_cases hz : s.1.2 = 0
  · simpa [convergentStep, hz] using h
  rw [convergentStep, if_neg hz]
  let j := s.1.1 / s.1.2
  let c := j * s.2.2.1 * s.2.2.2
  have ha : (j * s.2.2.1 + s.2.1.1) * s.2.2.2 = c + s.2.1.1 * s.2.2.2 := by
    rw [Nat.add_mul]
  have hb : s.2.2.1 * (j * s.2.2.2 + s.2.1.2) = c + s.2.2.1 * s.2.1.2 := by
    rw [Nat.mul_add]
    congr 1
    dsimp only [c]
    ac_rfl
  change (j * s.2.2.1 + s.2.1.1) * s.2.2.2 + 1 = s.2.2.1 * (j * s.2.2.2 + s.2.1.2) ∨
    s.2.2.1 * (j * s.2.2.2 + s.2.1.2) + 1 = (j * s.2.2.1 + s.2.1.1) * s.2.2.2
  rw [ha, hb]
  rcases h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem convergentUnimodular_coprime {s : ConvergentState} (h : convergentUnimodular s) :
    s.2.2.1.gcd s.2.2.2 = 1 := by
  let d := s.2.2.1.gcd s.2.2.2
  let a := s.2.2.1 * s.2.1.2
  let b := s.2.1.1 * s.2.2.2
  have ha : d ∣ a := by
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_left s.2.2.1 s.2.2.2
    exact ⟨v * s.2.1.2, by dsimp only [a]; rw [hv, Nat.mul_assoc]⟩
  have hb : d ∣ b := by
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right s.2.2.1 s.2.2.2
    refine ⟨v * s.2.1.1, ?_⟩
    calc
      b = s.2.1.1 * (d * v) := congrArg (s.2.1.1 * ·) hv
      _ = _ := by ac_rfl
  have hd : d ∣ 1 := by
    rcases h with h | h
    · have hdiff : b - a = 1 := by change a + 1 = b at h; omega
      exact hdiff ▸ Nat.dvd_sub hb ha
    · have hdiff : a - b = 1 := by change b + 1 = a at h; omega
      exact hdiff ▸ Nat.dvd_sub ha hb
  exact Nat.dvd_antisymm hd (Nat.one_dvd _)

/-- Collect the successive convergents in order, skipping inactive slots. -/
def convergentTrace : List Bool → ConvergentState → ConvergentState × List (Nat × Nat)
  | [], s => (s, [])
  | _ :: rest, s =>
    let next := convergentStep s
    let tail := convergentTrace rest next
    (tail.1, if s.1.2 = 0 then tail.2 else next.2.2 :: tail.2)

/-- Accumulate the convergents in reverse order during a left fold. -/
def convergentTraceStep (s : ConvergentState × List (Nat × Nat)) :
    ConvergentState × List (Nat × Nat) :=
  let next := convergentStep s.1
  (next, if s.1.1.2 = 0 then s.2 else next.2.2 :: s.2)

theorem convergentTrace_foldl (slots : List Bool) (s : ConvergentState) (seen : List (Nat × Nat)) :
    slots.foldl (fun st _ => convergentTraceStep st) (s, seen) =
      ((convergentTrace slots s).1, (convergentTrace slots s).2.reverse ++ seen) := by
  induction slots generalizing s seen with
  | nil => rfl
  | cons _ rest ih =>
    change rest.foldl (fun st _ => convergentTraceStep st) (convergentTraceStep (s, seen)) = _
    by_cases h : s.1.2 = 0
    · simpa [convergentTraceStep, convergentTrace, h] using ih (convergentStep s) seen
    · simpa [convergentTraceStep, convergentTrace, h, List.reverse_cons, List.append_assoc] using
        ih (convergentStep s) ((convergentStep s).2.2 :: seen)

/-- All stored integers in a convergent state are bounded, including the
initial constants 0 and 1 and the state after the final division. -/
def convergentStateBound (B : Nat) (s : ConvergentState) : Prop :=
  s.1.1 ≤ B ∧ s.1.2 ≤ B ∧ s.2.1.1 ≤ B ∧ s.2.1.2 ≤ B ∧ s.2.2.1 ≤ B ∧ s.2.2.2 ≤ B

theorem convergentTrace_state_bound {a b B : Nat} (slots : List Bool) (s : ConvergentState)
    (ha : a ≤ B) (hb : b ≤ B) (hi : convergentInvariant a b s) (hs : convergentStateBound B s) :
    convergentStateBound B (convergentTrace slots s).1 := by
  induction slots generalizing s with
  | nil => exact hs
  | cons _ rest ih =>
    let next := convergentStep s
    have hn := convergentStep_invariant hi
    change convergentStateBound B (convergentTrace rest next).1
    apply ih next hn
    by_cases hz : s.1.2 = 0
    · simpa [next, convergentStep, hz] using hs
    · have hpos : 0 < s.1.2 := Nat.pos_of_ne_zero hz
      have hlead : next.1.1 = s.1.2 := by simp [next, convergentStep, euclidStep, hz]
      have hrem : next.1.2 = s.1.1 % s.1.2 := by simp [next, convergentStep, euclidStep, hz]
      have hnPos : 0 < next.1.1 := hlead ▸ hpos
      have hp := Nat.le_trans (Nat.le_mul_of_pos_left next.2.2.1 hnPos)
        (hn.1 ▸ Nat.le_add_right _ _)
      have hq := Nat.le_trans (Nat.le_mul_of_pos_left next.2.2.2 hnPos)
        (hn.2 ▸ Nat.le_add_right _ _)
      exact ⟨hlead.symm ▸ hs.2.1, hrem.symm ▸ Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hpos)) hs.2.1,
        by simpa [next, convergentStep, hz] using hs.2.2.2.2.1,
        by simpa [next, convergentStep, hz] using hs.2.2.2.2.2,
        Nat.le_trans hp ha, Nat.le_trans hq hb⟩

def twoConvergentSlots : List Bool → List Bool
  | [] => []
  | _ :: rest => false :: false :: twoConvergentSlots rest

theorem twoConvergentSlots_eq_flatMap (slots : List Bool) :
    twoConvergentSlots slots = slots.flatMap (fun _ => [false, false]) := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    change false :: false :: twoConvergentSlots xs = false :: false :: xs.flatMap (fun _ => [false, false])
    rw [ih]

theorem convergentTrace_terminates (slots : List Bool) (s : ConvergentState) :
    (convergentTrace (twoConvergentSlots slots) s).1.1 = euclidWord s.1 slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons _ rest ih =>
    change (convergentTrace (twoConvergentSlots rest) (convergentStep (convergentStep s))).1.1 =
      euclidWord (euclidRound s.1) rest
    rw [ih, convergentStep_remainders, convergentStep_remainders, euclidRound]

theorem convergentTrace_length (slots : List Bool) (s : ConvergentState) :
    (convergentTrace slots s).2.length ≤ slots.length := by
  induction slots generalizing s with
  | nil => exact Nat.le_refl _
  | cons _ rest ih =>
    unfold convergentTrace
    dsimp only
    have h := ih (convergentStep s)
    split
    · exact Nat.le_trans h (Nat.le_succ _)
    · exact Nat.succ_le_succ h

theorem convergentTrace_final_invariant {a b : Nat} (slots : List Bool) (s : ConvergentState)
    (hinv : convergentInvariant a b s) : convergentInvariant a b (convergentTrace slots s).1 := by
  induction slots generalizing s with
  | nil => exact hinv
  | cons _ _ ih => exact ih _ (convergentStep_invariant hinv)

private theorem convergentTrace_stopped (slots : List Bool) (s : ConvergentState) (hz : s.1.2 = 0) :
    convergentTrace slots s = (s, []) := by
  induction slots with
  | nil => rfl
  | cons _ rest ih => simp [convergentTrace, convergentStep, hz, ih]

theorem convergentTrace_last_mem (slots : List Bool) (s : ConvergentState)
    (hn : s.1.2 ≠ 0) (hz : (convergentTrace slots s).1.1.2 = 0) :
    (convergentTrace slots s).1.2.2 ∈ (convergentTrace slots s).2 := by
  induction slots generalizing s with
  | nil => exact (hn hz).elim
  | cons _ rest ih =>
    let next := convergentStep s
    by_cases he : next.1.2 = 0
    · change (convergentTrace rest next).1.2.2 ∈
        (if s.1.2 = 0 then (convergentTrace rest next).2 else next.2.2 :: (convergentTrace rest next).2)
      rw [if_neg hn, convergentTrace_stopped rest next he]
      exact List.mem_cons.mpr (Or.inl rfl)
    · change (convergentTrace rest next).1.1.2 = 0 at hz
      change (convergentTrace rest next).1.2.2 ∈
        (if s.1.2 = 0 then (convergentTrace rest next).2 else next.2.2 :: (convergentTrace rest next).2)
      rw [if_neg hn]
      exact List.mem_cons.mpr (Or.inr (ih next he hz))

theorem convergentTrace_exact {a b : Nat} (rounds : List Bool) (hb : b ≠ 0) (hlen : b < 2 ^ rounds.length) :
    let out := convergentTrace (twoConvergentSlots rounds) (convergentInitial a b)
    out.1.2.2 ∈ out.2 ∧ 0 < out.1.2.2.2 ∧ out.1.2.2.1 * b = out.1.2.2.2 * a := by
  let initial := convergentInitial a b
  let out := convergentTrace (twoConvergentSlots rounds) initial
  have hz : out.1.1.2 = 0 := by
    change (convergentTrace (twoConvergentSlots rounds) initial).1.1.2 = 0
    rw [convergentTrace_terminates, euclidWord_spec rounds initial.1 hlen]
  have hi := convergentTrace_final_invariant (twoConvergentSlots rounds) initial (convergentInitial_invariant a b)
  change out.1.1.1 * out.1.2.2.1 + out.1.1.2 * out.1.2.1.1 = a ∧
    out.1.1.1 * out.1.2.2.2 + out.1.1.2 * out.1.2.1.2 = b at hi
  rw [hz, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hi
  refine ⟨convergentTrace_last_mem _ _ hb hz, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hn
    change out.1.2.2.2 = 0 at hn
    exact hb (by simpa only [hn, Nat.mul_zero] using hi.2.symm)
  · change out.1.2.2.1 * b = out.1.2.2.2 * a
    rw [← hi.1, ← hi.2]
    ac_rfl

theorem convergentTrace_entry_bounds {a b : Nat} (slots : List Bool) (s : ConvergentState)
    (hinv : convergentInvariant a b s) {r : Nat × Nat} (hr : r ∈ (convergentTrace slots s).2) :
    r.1 ≤ a ∧ r.2 ≤ b := by
  induction slots generalizing s with
  | nil => cases hr
  | cons _ rest ih =>
    let next := convergentStep s
    have hi := convergentStep_invariant hinv
    unfold convergentTrace at hr
    dsimp only at hr
    split at hr
    · exact ih next hi hr
    · rename_i hn
      rcases List.mem_cons.mp hr with he | hm
      · subst r
        have hd : 0 < next.1.1 := by
          change 0 < (convergentStep s).1.1
          rw [convergentStep_remainders, euclidStep, if_neg hn]
          exact Nat.pos_of_ne_zero hn
        exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (hi.1 ▸ Nat.le_add_right _ _),
          Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (hi.2 ▸ Nat.le_add_right _ _)⟩
      · exact ih next hi hm

theorem convergentTrace_entry_coprime (slots : List Bool) (s : ConvergentState)
    (hinv : convergentUnimodular s) {r : Nat × Nat} (hr : r ∈ (convergentTrace slots s).2) :
    r.1.gcd r.2 = 1 := by
  induction slots generalizing s with
  | nil => cases hr
  | cons _ rest ih =>
    let next := convergentStep s
    have hi := convergentStep_unimodular hinv
    unfold convergentTrace at hr
    dsimp only at hr
    split at hr
    · exact ih next hi hr
    · rcases List.mem_cons.mp hr with rfl | hm
      · exact convergentUnimodular_coprime hi
      · exact ih next hi hm

def prependQuotient (q : Nat) (p : Nat × Nat) : Nat × Nat := (q * p.1 + p.2, p.1)

private def mapConvergentState (q : Nat) (s : ConvergentState) : ConvergentState :=
  (s.1, prependQuotient q s.2.1, prependQuotient q s.2.2)

private theorem convergentStep_map (q : Nat) (s : ConvergentState) :
    convergentStep (mapConvergentState q s) = mapConvergentState q (convergentStep s) := by
  by_cases hz : s.1.2 = 0
  · simp [convergentStep, mapConvergentState, hz]
  · simp only [convergentStep, mapConvergentState, hz, if_false, prependQuotient]
    congr 2
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    ac_rfl

private theorem convergentTrace_map (q : Nat) (slots : List Bool) (s : ConvergentState) :
    convergentTrace slots (mapConvergentState q s) =
      (mapConvergentState q (convergentTrace slots s).1,
        (convergentTrace slots s).2.map (prependQuotient q)) := by
  induction slots generalizing s with
  | nil => rfl
  | cons _ slots ih =>
    rw [convergentTrace, convergentTrace, convergentStep_map]
    dsimp only
    rw [ih]
    by_cases hz : s.1.2 = 0 <;> simp [mapConvergentState, hz]

/-- Recursive continued fractions expressed as natural numerator and
denominator pairs. Indices beyond termination return the last pair. -/
def naturalConvergentPair (a b : Nat) : Nat → Nat × Nat
  | 0 => (a / b, 1)
  | k + 1 => if a % b = 0 then (a / b, 1)
      else prependQuotient (a / b) (naturalConvergentPair b (a % b) k)

theorem naturalConvergentPair_pos (a b k : Nat) (hb : 0 < b) :
    0 < (naturalConvergentPair a b k).2 ∧ (b ≤ a → 0 < (naturalConvergentPair a b k).1) := by
  have hdiv (x y : Nat) (hy : 0 < y) (hxy : y ≤ x) : 0 < x / y :=
    (Nat.le_div_iff_mul_le hy).mpr (by simpa only [Nat.one_mul] using hxy)
  induction k generalizing a b with
  | zero => exact ⟨Nat.zero_lt_one, hdiv a b hb⟩
  | succ k ih =>
    by_cases hr : a % b = 0
    · rw [naturalConvergentPair, if_pos hr]
      exact ⟨Nat.zero_lt_one, hdiv a b hb⟩
    · have htail := ih b (a % b) (Nat.pos_of_ne_zero hr)
      have hn := htail.2 (Nat.le_of_lt (Nat.mod_lt _ hb))
      rw [naturalConvergentPair, if_neg hr]
      exact ⟨hn, fun _ => Nat.lt_of_lt_of_le htail.1 (Nat.le_add_left _ _)⟩

private theorem convergentStep_initial_map {a b : Nat} (hb : b ≠ 0) :
    convergentStep (convergentInitial a b) =
      mapConvergentState (a / b) (convergentInitial b (a % b)) := by
  simp [convergentStep, convergentInitial, mapConvergentState, prependQuotient, euclidStep, hb]

/-- A completed executable trace contains the recursive convergent at every
index, including indices beyond the last Euclidean division. -/
theorem naturalConvergentPair_mem_trace (a b k : Nat) (slots : List Bool) (hb : b ≠ 0)
    (hz : (convergentTrace slots (convergentInitial a b)).1.1.2 = 0) :
    naturalConvergentPair a b k ∈ (convergentTrace slots (convergentInitial a b)).2 := by
  induction k generalizing a b slots with
  | zero =>
    cases slots with
    | nil => exact (hb hz).elim
    | cons bit rest =>
      simp [naturalConvergentPair, convergentTrace, convergentInitial, convergentStep, hb]
  | succ k ih =>
    cases slots with
    | nil => exact (hb hz).elim
    | cons bit rest =>
      by_cases hr : a % b = 0
      · simp [naturalConvergentPair, convergentTrace, convergentInitial, convergentStep, hb, hr]
      · rw [naturalConvergentPair, if_neg hr]
        have hz' : (convergentTrace rest (convergentInitial b (a % b))).1.1.2 = 0 := by
          change (convergentTrace rest (convergentStep (convergentInitial a b))).1.1.2 = 0 at hz
          rw [convergentStep_initial_map hb, convergentTrace_map] at hz
          exact hz
        have hrec := ih b (a % b) rest hr hz'
        change _ ∈ (convergentTrace (bit :: rest) (convergentInitial a b)).2
        rw [convergentTrace]
        rw [convergentStep_initial_map hb]
        dsimp only
        rw [convergentTrace_map]
        simp only [convergentInitial, hb, if_false]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hrec, rfl⟩)

def signedConvergents (n : Int) (d : Nat) (rounds : List Bool) : List ReconstructedFraction :=
  ((convergentTrace (twoConvergentSlots rounds) (convergentInitial n.natAbs d)).2).map fun r =>
    ((if n < 0 then -Int.ofNat r.1 else Int.ofNat r.1), r.2)

theorem signedConvergents_coprime {n : Int} {d : Nat} {rounds : List Bool} {r : ReconstructedFraction}
    (h : r ∈ signedConvergents n d rounds) : r.1.natAbs.gcd r.2 = 1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  have hg := convergentTrace_entry_coprime (twoConvergentSlots rounds) _
    (convergentInitial_unimodular n.natAbs d) hq
  by_cases hn : n < 0 <;> simpa [hn, Int.natAbs_neg] using hg

/-- An exact error test for an approximation of `n/d`, using tolerance
`1 / toleranceDen` and a bound on the reconstructed denominator. -/
def reconstructionPasses (n : Int) (d maxDen toleranceDen : Nat) (r : ReconstructedFraction) : Prop :=
  0 < d ∧ 0 < r.2 ∧ r.2 ≤ maxDen ∧
    (n * Int.ofNat r.2 - r.1 * Int.ofNat d).natAbs * toleranceDen ≤ d * r.2

instance (n : Int) (d maxDen toleranceDen : Nat) (r : ReconstructedFraction) :
    Decidable (reconstructionPasses n d maxDen toleranceDen r) := by
  unfold reconstructionPasses
  infer_instance

def reconstructCoordinate (n : Int) (d maxDen toleranceDen : Nat) (rounds : List Bool) :
    Option ReconstructedFraction :=
  ((signedConvergents n d rounds).filter fun r => decide (reconstructionPasses n d maxDen toleranceDen r)).head?

private theorem head?_mem_of_some {α : Type} {xs : List α} {a : α} (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons x rest =>
    have hx : x = a := Option.some.inj h
    subst a
    exact List.mem_cons.mpr (Or.inl rfl)

theorem reconstructCoordinate_sound {n : Int} {d maxDen toleranceDen : Nat} {rounds : List Bool}
    {r : ReconstructedFraction} (h : reconstructCoordinate n d maxDen toleranceDen rounds = some r) :
    r ∈ signedConvergents n d rounds ∧ reconstructionPasses n d maxDen toleranceDen r := by
  obtain ⟨hm, hv⟩ := List.mem_filter.mp (head?_mem_of_some h)
  exact ⟨hm, of_decide_eq_true hv⟩

theorem reconstructCoordinate_complete {n : Int} {d maxDen toleranceDen : Nat} {rounds : List Bool}
    {r : ReconstructedFraction} (hm : r ∈ signedConvergents n d rounds)
    (hp : reconstructionPasses n d maxDen toleranceDen r) :
    ∃ out, reconstructCoordinate n d maxDen toleranceDen rounds = some out := by
  let kept := (signedConvergents n d rounds).filter fun x => decide (reconstructionPasses n d maxDen toleranceDen x)
  have hk : r ∈ kept := List.mem_filter.mpr ⟨hm, decide_eq_true hp⟩
  change ∃ out, kept.head? = some out
  cases he : kept with
  | nil => rw [he] at hk; cases hk
  | cons x xs => exact ⟨x, rfl⟩

/-- An error window narrower than the minimum separation of bounded
denominators identifies one rational value. -/
theorem reconstruction_unique {n : Int} {d Q T : Nat} {r s : ReconstructedFraction}
    (hr : reconstructionPasses n d Q T r) (hs : reconstructionPasses n d Q T s)
    (hT : 2 * Q * Q < T) : r.1 * Int.ofNat s.2 = s.1 * Int.ofNat r.2 := by
  obtain ⟨hd, _, hrQ, hrT⟩ := hr
  obtain ⟨_, _, hsQ, hsT⟩ := hs
  let er := n * Int.ofNat r.2 - r.1 * Int.ofNat d
  let es := n * Int.ofNat s.2 - s.1 * Int.ofNat d
  let cross := s.1 * Int.ofNat r.2 - r.1 * Int.ofNat s.2
  have hid : Int.ofNat d * cross = er * Int.ofNat s.2 - es * Int.ofNat r.2 := by
    dsimp only [cross, er, es]
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have hc : n * Int.ofNat r.2 * Int.ofNat s.2 = n * Int.ofNat s.2 * Int.ofNat r.2 := by ac_rfl
    have h1 : Int.ofNat d * (s.1 * Int.ofNat r.2) = s.1 * Int.ofNat d * Int.ofNat r.2 := by ac_rfl
    have h2 : Int.ofNat d * (r.1 * Int.ofNat s.2) = r.1 * Int.ofNat d * Int.ofNat s.2 := by ac_rfl
    rw [hc, h1, h2]
    omega
  have hdiff : d * cross.natAbs ≤ er.natAbs * s.2 + es.natAbs * r.2 := by
    have h := Int.natAbs_sub_le (er * Int.ofNat s.2) (es * Int.ofNat r.2)
    rw [← hid, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h
    exact h
  have hmult : (er.natAbs * s.2 + es.natAbs * r.2) * T ≤ (2 * Q * Q) * d := by
    change er.natAbs * T ≤ d * r.2 at hrT
    change es.natAbs * T ≤ d * s.2 at hsT
    calc
      _ = (er.natAbs * T) * s.2 + (es.natAbs * T) * r.2 := by rw [Nat.add_mul]; ac_rfl
      _ ≤ (d * r.2) * s.2 + (d * s.2) * r.2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hrT) (Nat.mul_le_mul_right _ hsT)
      _ = (2 * (r.2 * s.2)) * d := by
        rw [Nat.two_mul, Nat.add_mul]
        ac_rfl
      _ ≤ (2 * Q * Q) * d := by
        rw [Nat.mul_assoc 2 Q Q]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hrQ hsQ))
  by_cases hc : cross = 0
  · exact (Int.sub_eq_zero.mp hc).symm
  · have hpos : 1 ≤ cross.natAbs := Int.natAbs_pos.mpr hc
    have hfirst : d ≤ d * cross.natAbs := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hpos
    have hle := Nat.le_trans (Nat.mul_le_mul_right T (Nat.le_trans hfirst hdiff)) hmult
    have hlt := Nat.mul_lt_mul_of_pos_right hT hd
    rw [Nat.mul_comm d T] at hle
    exact (Nat.not_lt_of_ge hle hlt).elim

theorem reducedFraction_eq_of_cross {r s : ReconstructedFraction} (hd : 0 < r.2)
    (hr : r.1.natAbs.gcd r.2 = 1) (hs : s.1.natAbs.gcd s.2 = 1)
    (h : r.1 * Int.ofNat s.2 = s.1 * Int.ofNat r.2) : r = s := by
  have hnum : r.1.natAbs * s.2 = s.1.natAbs * r.2 := by
    have hh := congrArg Int.natAbs h
    change (r.1 * Int.ofNat s.2).natAbs = (s.1 * Int.ofNat r.2).natAbs at hh
    rw [Int.natAbs_mul, Int.natAbs_mul] at hh
    exact hh
  have hden : s.2 = r.2 := calc
    s.2 = (r.1.natAbs * s.2).gcd (r.2 * s.2) := by rw [Nat.gcd_mul_right, hr, Nat.one_mul]
    _ = (s.1.natAbs * r.2).gcd (s.2 * r.2) := by rw [hnum, Nat.mul_comm r.2 s.2]
    _ = r.2 := by rw [Nat.gcd_mul_right, hs, Nat.one_mul]
  have hd' : Int.ofNat r.2 ≠ 0 := fun hz => Nat.ne_of_gt hd (Int.ofNat.inj hz)
  rw [hden] at h
  have hn : r.1 = s.1 := by
    have hz : (r.1 - s.1) * Int.ofNat r.2 = 0 := by rw [Int.sub_mul, h, Int.sub_self]
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz).resolve_right hd')
  exact Prod.ext hn hden.symm

/-- When a reduced fraction in the computed trace passes the narrow window,
the search returns that exact integer numerator and denominator. -/
theorem reconstructCoordinate_exact {n : Int} {d Q T : Nat} {rounds : List Bool}
    {r : ReconstructedFraction} (hT : 2 * Q * Q < T)
    (hm : r ∈ signedConvergents n d rounds) (hp : reconstructionPasses n d Q T r) :
    reconstructCoordinate n d Q T rounds = some r := by
  obtain ⟨out, hout⟩ := reconstructCoordinate_complete hm hp
  obtain ⟨hmem, hpass⟩ := reconstructCoordinate_sound hout
  have he := reducedFraction_eq_of_cross hp.2.1 (signedConvergents_coprime hm)
    (signedConvergents_coprime hmem) (reconstruction_unique hp hpass hT)
  simpa only [he] using hout

def commonDenominator (xs : List ReconstructedFraction) : Nat :=
  xs.foldr (fun r d => r.2.lcm d) 1

theorem commonDenominator_dvd {xs : List ReconstructedFraction} {r : ReconstructedFraction}
    (h : r ∈ xs) : r.2 ∣ commonDenominator xs := by
  induction xs with
  | nil => cases h
  | cons first rest ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)

theorem commonDenominator_dvd_of {xs : List ReconstructedFraction} {m : Nat}
    (h : ∀ r ∈ xs, r.2 ∣ m) : commonDenominator xs ∣ m := by
  induction xs with
  | nil => exact Nat.one_dvd _
  | cons r rs ih =>
    exact Nat.lcm_dvd (h r (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private def denominatorProduct (xs : List ReconstructedFraction) : Nat :=
  xs.foldr (fun r d => r.2 * d) 1

theorem commonDenominator_dvd_product (xs : List ReconstructedFraction) :
    commonDenominator xs ∣ denominatorProduct xs := by
  induction xs with
  | nil => exact Nat.dvd_refl 1
  | cons r rest ih =>
    change r.2.lcm (commonDenominator rest) ∣ r.2 * denominatorProduct rest
    apply Nat.lcm_dvd
    · exact ⟨_, rfl⟩
    · obtain ⟨z, hz⟩ := ih
      refine ⟨r.2 * z, ?_⟩
      rw [hz]
      ac_rfl

theorem commonDenominator_pos (xs : List ReconstructedFraction) (h : ∀ r ∈ xs, 0 < r.2) :
    0 < commonDenominator xs := by
  have hp : 0 < denominatorProduct xs := by
    induction xs with
    | nil => exact Nat.zero_lt_one
    | cons r rest ih =>
      exact Nat.mul_pos (h r (by simp)) (ih (fun x hx => h x (by simp [hx])))
  obtain ⟨q, hq⟩ := commonDenominator_dvd_product xs
  by_cases hz : commonDenominator xs = 0
  · rw [hq, hz, Nat.zero_mul] at hp
    omega
  · exact Nat.pos_of_ne_zero hz

theorem commonDenominator_bound (xs : List ReconstructedFraction) (Q : Nat)
    (h : ∀ r ∈ xs, 0 < r.2 ∧ r.2 ≤ Q) : commonDenominator xs ≤ Q ^ xs.length := by
  have hp : 0 < denominatorProduct xs ∧ denominatorProduct xs ≤ Q ^ xs.length := by
    induction xs with
    | nil => exact ⟨Nat.zero_lt_one, Nat.le_refl 1⟩
    | cons r rest ih =>
      obtain ⟨hpos, hle⟩ := h r (by simp)
      obtain ⟨htpos, htle⟩ := ih (fun x hx => h x (by simp [hx]))
      change 0 < r.2 * denominatorProduct rest ∧ r.2 * denominatorProduct rest ≤ Q ^ (rest.length + 1)
      rw [Nat.pow_succ, Nat.mul_comm (Q ^ rest.length)]
      exact ⟨Nat.mul_pos hpos htpos, Nat.mul_le_mul hle htle⟩
  exact Nat.le_trans (Nat.le_of_dvd hp.1 (commonDenominator_dvd_product xs)) hp.2

/-- Clear one coefficient using an integer multiple of its denominator. -/
def clearFraction (scale : Nat) (r : ReconstructedFraction) : Int :=
  r.1 * Int.ofNat (scale / r.2)

theorem clearFraction_mul_den {scale : Nat} {r : ReconstructedFraction} (h : r.2 ∣ scale) :
    clearFraction scale r * Int.ofNat r.2 = r.1 * Int.ofNat scale := by
  have hm : Int.ofNat (scale / r.2) * Int.ofNat r.2 = Int.ofNat scale :=
    congrArg Int.ofNat (Nat.div_mul_cancel h)
  rw [clearFraction, Int.mul_assoc, hm]

/-- The reconstruction LCM supplies integer coefficients for all coordinates. -/
def clearedFractionCoefficients (xs : List ReconstructedFraction) : List Int :=
  xs.map (clearFraction (commonDenominator xs))

theorem clearedFractionCoefficients_length (xs : List ReconstructedFraction) :
    (clearedFractionCoefficients xs).length = xs.length := by simp [clearedFractionCoefficients]

theorem clearedFractionCoefficients_spec {xs : List ReconstructedFraction}
    {r : ReconstructedFraction} {z : Int} (h : (r, z) ∈ xs.zip (clearedFractionCoefficients xs)) :
    z * Int.ofNat r.2 = r.1 * Int.ofNat (commonDenominator xs) := by
  have hz : ∀ (ys : List ReconstructedFraction) (m : Nat) {r : ReconstructedFraction} {z : Int},
      (r, z) ∈ ys.zip (ys.map (clearFraction m)) → r ∈ ys ∧ z = clearFraction m r := by
    intro ys m r z h
    induction ys with
    | nil => cases h
    | cons a tail ih =>
      change (r, z) ∈ (a, clearFraction m a) :: _ at h
      rcases List.mem_cons.mp h with he | ht
      · cases he
        exact ⟨List.mem_cons.mpr (Or.inl rfl), rfl⟩
      · obtain ⟨hm, he⟩ := ih ht
        exact ⟨List.mem_cons_of_mem _ hm, he⟩
  obtain ⟨hm, rfl⟩ := hz xs (commonDenominator xs) h
  exact clearFraction_mul_den (commonDenominator_dvd hm)

def signedScaleNumerator (scale n : Int) : Int := if scale < 0 then -n else n

def reconstructVector (scale : Int) (nums : List Int) (maxDen toleranceDen : Nat) (rounds : List Bool) :
    Option (List ReconstructedFraction) :=
  nums.mapM fun n => reconstructCoordinate (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen rounds

theorem mapM_option_eq_checked_map {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f = (if (xs.map f).all Option.isSome then some ((xs.map f).filterMap id) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    change (f x >>= fun a => xs.mapM f >>= fun as => some (a :: as)) = _
    rw [ih]
    cases hx : f x <;> cases ht : (xs.map f).all Option.isSome <;>
      simp [hx, ht, List.filterMap_cons, Bind.bind, Option.bind]

theorem reconstructVector_sound {scale : Int} {nums : List Int} {maxDen toleranceDen : Nat} {rounds : List Bool}
    {out : List ReconstructedFraction} (h : reconstructVector scale nums maxDen toleranceDen rounds = some out) :
    out.length = nums.length ∧ (∀ r ∈ out, 0 < r.2) ∧ ∀ ⦃n : Int⦄ ⦃r : ReconstructedFraction⦄,
      (n, r) ∈ nums.zip out → reconstructionPasses (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen r := by
  induction nums generalizing out with
  | nil =>
    simp only [reconstructVector, List.mapM_nil, Pure.pure, Option.some.injEq] at h
    subst out
    simp
  | cons n rest ih =>
    rw [reconstructVector, List.mapM_cons] at h
    change (reconstructCoordinate (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen rounds >>= fun first =>
      reconstructVector scale rest maxDen toleranceDen rounds >>= fun tail => some (first :: tail)) = some out at h
    cases hf : reconstructCoordinate (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen rounds with
    | none => simp [hf, Bind.bind, Option.bind] at h
    | some first =>
      cases ht : reconstructVector scale rest maxDen toleranceDen rounds with
      | none => simp [hf, ht, Bind.bind, Option.bind] at h
      | some tail =>
        have he : first :: tail = out := by simpa [hf, ht, Bind.bind, Option.bind] using h
        subst out
        obtain ⟨hlen, hp, hs⟩ := ih ht
        have hfirst := (reconstructCoordinate_sound hf).2
        refine ⟨congrArg (· + 1) hlen, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hfirst.2.1
          · exact hp r hr
        · intro a r hr
          rw [List.zip_cons_cons] at hr
          rcases List.mem_cons.mp hr with he | he
          · cases he
            exact hfirst
          · exact hs he

theorem reconstructVector_complete {scale : Int} {nums : List Int} {maxDen toleranceDen : Nat} {rounds : List Bool}
    (h : ∀ n ∈ nums, ∃ r, r ∈ signedConvergents (signedScaleNumerator scale n) scale.natAbs rounds ∧
      reconstructionPasses (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen r) :
    ∃ out, reconstructVector scale nums maxDen toleranceDen rounds = some out := by
  induction nums with
  | nil => exact ⟨[], rfl⟩
  | cons n rest ih =>
    obtain ⟨r, hm, hp⟩ := h n (by simp)
    obtain ⟨first, hf⟩ := reconstructCoordinate_complete hm hp
    obtain ⟨tail, ht⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨first :: tail, ?_⟩
    rw [reconstructVector, List.mapM_cons]
    change (reconstructCoordinate (signedScaleNumerator scale n) scale.natAbs maxDen toleranceDen rounds >>= fun first =>
      reconstructVector scale rest maxDen toleranceDen rounds >>= fun tail => some (first :: tail)) = _
    simp [hf, ht, Bind.bind, Option.bind]

/-- Successful coordinate witnesses determine the entire recovered vector,
in the same order as the solver's numerators. -/
theorem reconstructVector_exact {scale : Int} {nums : List Int} {Q T : Nat} {rounds : List Bool}
    {out : List ReconstructedFraction} (hT : 2 * Q * Q < T) (hlen : nums.length = out.length)
    (hw : ∀ ⦃n : Int⦄ ⦃r : ReconstructedFraction⦄, (n, r) ∈ nums.zip out →
      r ∈ signedConvergents (signedScaleNumerator scale n) scale.natAbs rounds ∧
      reconstructionPasses (signedScaleNumerator scale n) scale.natAbs Q T r) :
    reconstructVector scale nums Q T rounds = some out := by
  induction nums generalizing out with
  | nil =>
    cases out with
    | nil => rfl
    | cons r rs => simp at hlen
  | cons n ns ih =>
    cases out with
    | nil => simp at hlen
    | cons r rs =>
      have hh := hw (List.mem_cons.mpr (Or.inl rfl))
      have hf := reconstructCoordinate_exact hT hh.1 hh.2
      have ht := ih (by simpa using hlen) (by
        intro a b h
        exact hw (List.mem_cons_of_mem _ h))
      rw [reconstructVector, List.mapM_cons]
      change (reconstructCoordinate (signedScaleNumerator scale n) scale.natAbs Q T rounds >>= fun first =>
        reconstructVector scale ns Q T rounds >>= fun tail => some (first :: tail)) = _
      simp [hf, ht, Bind.bind, Option.bind]

def reconstructedExponent (scale : Int) (nums : List Int) (maxDen toleranceDen : Nat) (rounds : List Bool) : Option Nat :=
  (reconstructVector scale nums maxDen toleranceDen rounds).map commonDenominator

theorem reconstructedExponent_sound {scale : Int} {nums : List Int} {maxDen toleranceDen : Nat}
    {rounds : List Bool} {e : Nat} (h : reconstructedExponent scale nums maxDen toleranceDen rounds = some e) :
    0 < e ∧ ∃ out, reconstructVector scale nums maxDen toleranceDen rounds = some out ∧ ∀ r ∈ out, r.2 ∣ e := by
  cases he : reconstructVector scale nums maxDen toleranceDen rounds with
  | none => simp [reconstructedExponent, he] at h
  | some out =>
    have heq : commonDenominator out = e := by simpa [reconstructedExponent, he] using h
    subst e
    exact ⟨commonDenominator_pos out (reconstructVector_sound he).2.1, out, rfl, fun _ hr => commonDenominator_dvd hr⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
