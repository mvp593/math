/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateCertificates
import IntegerFactoring.FactoringParameters
import IntegerFactoring.PrimeProductCoverage
import IntegerFactoring.Presieve
import IntegerFactoring.PrimeRecognition

namespace IntegerFactoring

open Groundwork

/-- Preserve a verified divisor from the sweep, or split using its order records. -/
def splitCandidateAnswers (n : Nat) (cap : List Unit) (bases : List Nat)
    (answers : TargetAnswers) : Option Nat :=
  answers.elim some (fun records => splitFromVerifiedOrders n records cap bases)

set_option maxHeartbeats 1000000 in
theorem splitCandidateAnswers_polyT :
    PolyT (fun p : Nat × List Unit × List Nat × TargetAnswers =>
      splitCandidateAnswers p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := Nat × List Unit × List Nat × TargetAnswers
  let Q := P × List (Nat × Nat)
  have q := PolyT.id' (α := Q)
  have context := PolyT.fst q
  have args : PolyT (fun q : Q => (q.1.1, q.2, q.1.2.1, q.1.2.2.1)) :=
    PolyT.prodMk (PolyT.fst context) (PolyT.prodMk (PolyT.snd q)
      (PolyT.prodMk (PolyT.fst (PolyT.snd context)) (PolyT.fst (PolyT.snd (PolyT.snd context)))))
  have right : PolyT (fun q : Q => splitFromVerifiedOrders q.1.1 q.2 q.1.2.1 q.1.2.2.1) :=
    PolyT.comp (f := fun p : Nat × List (Nat × Nat) × List Unit × List Nat =>
      splitFromVerifiedOrders p.1 p.2.1 p.2.2.1 p.2.2.2) splitFromVerifiedOrders_polyT args
  exact (PolyT.sumElim (f := fun (_ : P) d => some d)
    (g := fun (p : P) records => splitFromVerifiedOrders p.1 records p.2.1 p.2.2.1)
    (PolyT.snd (PolyT.snd (PolyT.snd PolyT.id'))) (PolyT.some' (PolyT.snd PolyT.id')) right).congr
      (fun _ => rfl)

def searchCandidateDivisor (n : Nat) (evaluate : Nat → Perturbation → Option CandidateAnswer)
    (targets : List Nat) (box : List Perturbation) (cap : List Unit) (bases : List Nat) : Option Nat :=
  splitCandidateAnswers n cap bases (searchCertificates n evaluate targets box)

theorem searchCandidateDivisor_sound {n d : Nat} {evaluate : Nat → Perturbation → Option CandidateAnswer}
    {targets : List Nat} {box : List Perturbation} {cap : List Unit} {bases : List Nat}
    (h : searchCandidateDivisor n evaluate targets box cap bases = some d) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  cases hs : searchCertificates n evaluate targets box with
  | inl a =>
    have ha : a = d := by simpa [searchCandidateDivisor, splitCandidateAnswers, hs] using h
    exact searchCertificates_divisor_sound (ha ▸ hs)
  | inr records =>
    apply splitFromVerifiedOrders_sound (cap := cap) (bases := bases) (records := records)
    simpa [searchCandidateDivisor, splitCandidateAnswers, hs] using h

set_option maxHeartbeats 1000000 in
theorem searchCandidateDivisor_polyT {α : Type} [Enc α]
    (evaluate : α → Nat → Nat → Perturbation → Option CandidateAnswer)
    (he : PolyT (fun p : α × Nat × Nat × Perturbation => evaluate p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    PolyT (fun p : α × Nat × List Nat × List Perturbation × List Unit × List Nat =>
      searchCandidateDivisor p.2.1 (evaluate p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := α × Nat × List Nat × List Perturbation × List Unit × List Nat
  have certArgs : PolyT (fun p : P => (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) := by fun_prop
  have cert : PolyT (fun p : P => searchCertificates p.2.1 (evaluate p.1 p.2.1)
      p.2.2.1 p.2.2.2.1) := PolyT.comp (searchCertificates_polyT evaluate he) certArgs
  have number : PolyT (fun p : P => p.2.1) := by fun_prop
  have cap : PolyT (fun p : P => p.2.2.2.2.1) := by fun_prop
  have bases : PolyT (fun p : P => p.2.2.2.2.2) := by fun_prop
  exact PolyT.comp splitCandidateAnswers_polyT
    (PolyT.prodMk number (PolyT.prodMk cap (PolyT.prodMk bases cert)))

/-- The local index proof can use any subset of targets known to have a hit. -/
private theorem localOrder_dvd_of_hits {n p : Nat} [Fact p.Prime] (hn : 1 < n) (hpn : p ∣ n)
    {evaluate : Nat → Perturbation → Option CandidateAnswer} {targets good : List Nat}
    {box : List Perturbation} {records : List (Nat × Nat)} {cap : List Unit}
    (hsearch : searchCertificates n evaluate targets box = Sum.inr records)
    (hhit : ∀ a ∈ good, a ∈ targets ∧ ∃ v ∈ box, verifyCandidate n a (evaluate a v) ≠ none)
    (hindex : (Subgroup.closure (listedUnits p good)).index ≤ cap.length) :
    p - 1 ∣ verifiedSaturatedExponent n records cap := by
  apply prime_sub_one_dvd_verifiedSaturatedExponent hn hpn records cap (listedUnits p good) ?_ hindex
  intro g hg
  obtain ⟨a, ha, hcast⟩ := hg
  obtain ⟨htarget, v, hv, hgood⟩ := hhit a ha
  obtain ⟨e, he⟩ := searchCertificates_covers_target hsearch htarget hv hgood
  exact ⟨(a, e), he, (searchCertificates_record_sound hsearch he).2, hcast⟩

/-- Verified hits of small local index suffice on a cofactor with two distinct odd prime divisors. -/
theorem searchCandidateDivisor_of_hits {p q n : Nat} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hn : 1 < n)
    {evaluate : Nat → Perturbation → Option CandidateAnswer} {targets good : List Nat}
    {box : List Perturbation} {cap : List Unit} {bases : List Nat}
    (hhit : ∀ a ∈ good, a ∈ targets ∧ ∃ v ∈ box, verifyCandidate n a (evaluate a v) ≠ none)
    (hip : (Subgroup.closure (listedUnits p good)).index ≤ cap.length)
    (hiq : (Subgroup.closure (listedUnits q good)).index ≤ cap.length)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    searchCandidateDivisor n evaluate targets box cap bases ≠ none := by
  cases hs : searchCertificates n evaluate targets box with
  | inl d => simp [searchCandidateDivisor, splitCandidateAnswers, hs]
  | inr records =>
    simpa only [searchCandidateDivisor, hs, splitCandidateAnswers, Sum.elim_inr] using
      (splitFromVerifiedOrders_of_unit_generation hp hq (by omega) hne hpn hqn records cap bases
        (localOrder_dvd_of_hits hn hpn hs hhit hip) (localOrder_dvd_of_hits hn hqn hs hhit hiq) hgen)

/-- The preparation routine receives the actual CRT fields for each scheduled tuple. -/
def evaluateFactoringCandidate (n : Nat)
    (recover : Nat → (List Int × List Int) → Option CandidateAnswer)
    (target : Nat) (v : Perturbation) : Option CandidateAnswer :=
  match factoringCandidateFieldsOrDivisor n target v with
  | none => none
  | some (.inl d) => some (.inl d)
  | some (.inr fields) => recover target fields

def searchFactoringDivisor (n : Nat)
    (recover : Nat → (List Int × List Int) → Option CandidateAnswer)
    (bases : List Nat) : Option Nat :=
  searchCandidateDivisor n (evaluateFactoringCandidate n recover) (factoringTargetPrimes (factoringLog n))
    (factoringCoefficientBox (factoringLog n)) (factoringIndexCap (factoringLog n)) bases

theorem searchFactoringDivisor_sound {n d : Nat}
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {bases : List Nat}
    (h : searchFactoringDivisor n recover bases = some d) : 2 ≤ d ∧ d < n ∧ d ∣ n :=
  searchCandidateDivisor_sound h

theorem searchFactoringDivisor_of_hits {p q n : Nat} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hn : 1 < n)
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer}
    {good bases : List Nat}
    (hhit : ∀ a ∈ good, a ∈ factoringTargetPrimes (factoringLog n) ∧
      ∃ v ∈ factoringCoefficientBox (factoringLog n),
        verifyCandidate n a (evaluateFactoringCandidate n recover a v) ≠ none)
    (hip : (Subgroup.closure (listedUnits p good)).index ≤ (factoringIndexCap (factoringLog n)).length)
    (hiq : (Subgroup.closure (listedUnits q good)).index ≤ (factoringIndexCap (factoringLog n)).length)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    searchFactoringDivisor n recover bases ≠ none :=
  searchCandidateDivisor_of_hits hp hq hne hpn hqn hn hhit hip hiq hgen

/-- The prime count supplies both index bounds once the sweep covers the good targets. -/
theorem searchFactoringDivisor_of_dense_hits {p q n : Nat} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hn : 1 < n)
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {good bases : List Nat}
    (hhit : ∀ a ∈ good, a ∈ factoringTargetPrimes (factoringLog n) ∧
      ∃ v ∈ factoringCoefficientBox (factoringLog n),
        verifyCandidate n a (evaluateFactoringCandidate n recover a v) ≠ none)
    (hdense : factoringTargetBound (factoringLog n) ≤
      3 * factoringTargetBits (factoringLog n) * good.toFinset.card)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    searchFactoringDivisor n recover bases ≠ none := by
  let b := factoringLog n
  let β := factoringTargetBits b
  have hb : 0 < b := by simp [b, factoringLog]
  have hβ : 0 < β := Nat.mul_pos (by decide)
    (Nat.mul_pos (factoringDegree_pos hb) (by simp [factoringLog]))
  let search := searchCertificates n (evaluateFactoringCandidate n recover)
    (factoringTargetPrimes b) (factoringCoefficientBox b)
  change splitCandidateAnswers n (factoringIndexCap b) bases search ≠ none
  cases hs : search with
  | inl d => simp [splitCandidateAnswers]
  | inr records =>
    have localIndex (r : Nat) [Fact r.Prime] (hrn : r ∣ n) :
        (Subgroup.closure (listedUnits r good)).index ≤ (factoringIndexCap b).length := by
      have hunit (a : Nat) (ha : a ∈ good) : a.Coprime r := by
        obtain ⟨htarget, v, hv, hgood⟩ := hhit a ha
        obtain ⟨e, he⟩ := searchCertificates_covers_target hs htarget hv hgood
        have hc := (searchCertificates_record_sound hs he).2
        have he0 : e ≠ 0 := (of_decide_eq_true hc :
          e ≠ 0 ∧ modularPower n a e = 1).1
        have hpow := verifyOrder_pow (by omega : n ≠ 0) hc
        have hrpow : a ^ e % r = 1 % r := by
          rw [← Nat.mod_mod_of_dvd (a ^ e) hrn, hpow]
        have heq : (a : ZMod r) ^ e = 1 := by
          simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ r).mpr hrpow
        rw [Nat.coprime_comm, (Fact.out : r.Prime).coprime_iff_not_dvd]
        intro hdiv
        have hz := (ZMod.natCast_eq_zero_iff a r).mpr hdiv
        rw [hz, zero_pow he0] at heq
        exact zero_ne_one heq
      have hi := listedPrime_index_le (Nat.zero_lt_of_lt hn) hrn (Nat.lt_log2_self (n := n)) hβ good
        (fun a ha => (mem_factoringTargetPrimes.mp (hhit a ha).1).1)
        (fun a ha => (mem_factoringTargetPrimes.mp (hhit a ha).1).2.2) hunit hdense
      rw [factoringIndexCap_length]
      exact hi
    exact splitFromVerifiedOrders_of_unit_generation hp hq (by omega) hne hpn hqn records
      (factoringIndexCap b) bases
      (localOrder_dvd_of_hits hn hpn hs hhit (localIndex p hpn))
      (localOrder_dvd_of_hits hn hqn hs hhit (localIndex q hqn)) hgen

/-- The scheduled first pass uses both of the upstream presieve cutoffs. -/
def factoringPresieve (n : Nat) : Option Nat :=
  let bits := factoringLog n
  boundedPresieve n (factoringRootBase n) (factoringIndexCap bits).length (factoringWidth bits)

theorem factoringPresieve_forces_large {n d : Nat} (h : factoringPresieve n = none)
    (hd : 2 ≤ d) (hlt : d < n) (hdiv : d ∣ n) : (factoringIndexCap (factoringLog n)).length < d :=
  boundedPresieve_forces_large h hd hlt hdiv

def tryFactoringDivisor (n : Nat)
    (recover : Nat → (List Int × List Int) → Option CandidateAnswer)
    (bases : List Nat) : Option Nat :=
  (perfectPowerDivisor n).orElse (fun _ =>
    if checkPrimeAfterPower n bases then none
    else (factoringPresieve n).orElse (fun _ => searchFactoringDivisor n recover bases))

theorem tryFactoringDivisor_sound {n d : Nat}
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {bases : List Nat}
    (h : tryFactoringDivisor n recover bases = some d) : 2 ≤ d ∧ d < n ∧ d ∣ n := by
  cases hp : perfectPowerDivisor n with
  | some a => exact perfectPowerDivisor_sound (by simpa [tryFactoringDivisor, hp] using h)
  | none =>
    cases hc : checkPrimeAfterPower n bases with
    | true => simp [tryFactoringDivisor, hp, hc] at h
    | false =>
      cases hs : factoringPresieve n with
      | none => exact searchFactoringDivisor_sound (by simpa [tryFactoringDivisor, hp, hc, hs] using h)
      | some a =>
        have ha : a = d := by simpa [tryFactoringDivisor, hp, hc, hs] using h
        have hd : factoringPresieve n = some d := ha ▸ hs
        exact boundedPresieve_sound hd

theorem tryFactoringDivisor_of_survivor {n : Nat}
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {bases : List Nat}
    (hprime : perfectPowerDivisor n = none → checkPrimeAfterPower n bases = false)
    (hsearch : perfectPowerDivisor n = none → factoringPresieve n = none →
      searchFactoringDivisor n recover bases ≠ none) :
    tryFactoringDivisor n recover bases ≠ none := by
  cases hp : perfectPowerDivisor n with
  | some a => simp [tryFactoringDivisor, hp]
  | none =>
    cases hs : factoringPresieve n with
    | none => simpa [tryFactoringDivisor, hp, hprime hp, hs] using hsearch hp hs
    | some a => simp [tryFactoringDivisor, hp, hprime hp, hs]

/-- The guard stages handle perfect powers and even inputs. On a surviving
composite, dense hits and generating bases suffice for the scheduled search. -/
def DenseFactoringHits (n : Nat)
    (recover : Nat → (List Int × List Int) → Option CandidateAnswer) : Prop :=
  ∃ good : List Nat,
    (factoringTargetBound (factoringLog n) ≤
      3 * factoringTargetBits (factoringLog n) * good.toFinset.card) ∧
    ∀ a ∈ good, a ∈ factoringTargetPrimes (factoringLog n) ∧
      ∃ v ∈ factoringCoefficientBox (factoringLog n),
        verifyCandidate n a (evaluateFactoringCandidate n recover a v) ≠ none

theorem denseFactoringHits_of_window_count {n : Nat}
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer}
    (hcount : let β := factoringTargetBits (factoringLog n)
      2 ^ β ≤ 3 * β * (Nat.primesLE (2 ^ β) \ Nat.primesLE (2 ^ (β - 1))).card)
    (hhit : ∀ a ∈ factoringTargetPrimes (factoringLog n),
      ∃ v ∈ factoringCoefficientBox (factoringLog n),
        verifyCandidate n a (evaluateFactoringCandidate n recover a v) ≠ none) :
    DenseFactoringHits n recover := by
  refine ⟨factoringTargetPrimes (factoringLog n), ?_, fun a ha => ⟨ha, hhit a ha⟩⟩
  rw [factoringTargetBound, factoringTargetPrimes_toFinset]
  exact hcount

theorem tryFactoringDivisor_of_dense_coverage {n : Nat} (hn : 2 ≤ n) (hcomposite : ¬n.Prime)
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {bases : List Nat}
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤)
    (hcoverage : factoringPresieve n = none → DenseFactoringHits n recover) :
    tryFactoringDivisor n recover bases ≠ none := by
  apply tryFactoringDivisor_of_survivor
  · intro hpowers
    cases h : checkPrimeAfterPower n bases with
    | false => rfl
    | true => exact (hcomposite ((checkPrimeAfterPower_correct bases hpowers hgen).mp h)).elim
  intro hpowers hsieve
  have hn2 : 2 < n := by
    by_contra! h
    have heq : n = 2 := by omega
    exact hcomposite (by simpa [heq] using Nat.prime_two)
  have hodd : ¬ 2 ∣ n := by
    intro hd
    have hs := factoringPresieve_forces_large hsieve (by decide) hn2 hd
    have hcap := factoringIndexCap_two_le (bits := factoringLog n) (by simp [factoringLog])
    omega
  obtain ⟨p, q, hprimep, hprimeq, hpq, hpn, hqn⟩ := primeFactors_pair_of_no_power hn hcomposite hpowers
  letI : Fact p.Prime := ⟨hprimep⟩
  letI : Fact q.Prime := ⟨hprimeq⟩
  have aboveTwo (r : Nat) (hr : r.Prime) (hd : r ∣ n) : 2 < r := by
    by_contra! h
    have heq : r = 2 := by have := hr.two_le; omega
    exact hodd (heq ▸ hd)
  obtain ⟨good, hdense, hhits⟩ := hcoverage hsieve
  exact searchFactoringDivisor_of_dense_hits (aboveTwo p hprimep hpn) (aboveTwo q hprimeq hqn)
    hpq hpn hqn (by omega) hhits hdense hgen

theorem tryFactoringDivisor_spec {n : Nat}
    {recover : Nat → (List Int × List Int) → Option CandidateAnswer} {bases : List Nat}
    (hcomplete : ¬ n.Prime → tryFactoringDivisor n recover bases ≠ none) :
    (tryFactoringDivisor n recover bases).elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n) := by
  cases h : tryFactoringDivisor n recover bases with
  | none => exact Classical.byContradiction (fun hc => hcomplete hc h)
  | some d => exact tryFactoringDivisor_sound h

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
