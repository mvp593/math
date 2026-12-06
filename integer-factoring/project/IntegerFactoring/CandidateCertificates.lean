/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateEnumerationMachine
import IntegerFactoring.ExponentSaturationMachine

namespace IntegerFactoring

open Groundwork

def candidatePasses (n target : ℕ) (answer : CandidateAnswer) : Bool :=
  answer.elim (fun d => decide (2 ≤ d ∧ d < n ∧ n % d = 0))
    (fun e => verifyOrder n (target, e))

/-- A reconstructed exponent must pass modular verification before the search
can stop. A proposed factor must be proper and divide the input. -/
def verifyCandidate (n target : ℕ) (proposal : Option CandidateAnswer) : Option CandidateAnswer :=
  proposal.elim none (fun answer => if candidatePasses n target answer then some answer else none)

theorem verifyCandidate_spec {n target : ℕ} {proposal : Option CandidateAnswer} {answer : CandidateAnswer} :
    verifyCandidate n target proposal = some answer ↔
      proposal = some answer ∧ candidatePasses n target answer = true := by
  cases proposal with
  | none => simp [verifyCandidate]
  | some r =>
    by_cases h : r = answer
    · subst answer
      cases he : candidatePasses n target r <;> simp [verifyCandidate, he]
    · cases he : candidatePasses n target r <;> simp [verifyCandidate, he, h]

/-- Evaluate candidate tuples until the first verified output for this target. -/
def searchTarget (n target : ℕ) (evaluate : ℕ → Perturbation → Option CandidateAnswer)
    (box : List Perturbation) : Option CandidateAnswer :=
  (scanCandidates (fun v => verifyCandidate n target (evaluate target v)) box).1

def searchCertificates (n : ℕ) (evaluate : ℕ → Perturbation → Option CandidateAnswer)
    (targets : List ℕ) (box : List Perturbation) : TargetAnswers :=
  collectTargets (fun target => searchTarget n target evaluate box) targets

theorem searchCertificates_congr_on (n : Nat) {evaluate evaluate' : Nat → Perturbation → Option CandidateAnswer}
    {targets : List Nat} {box : List Perturbation}
    (h : ∀ a ∈ targets, ∀ p ∈ box, evaluate a p = evaluate' a p) :
    searchCertificates n evaluate targets box = searchCertificates n evaluate' targets box := by
  have htarget (a : Nat) (ha : a ∈ targets) : searchTarget n a evaluate box = searchTarget n a evaluate' box := by
    simp only [searchTarget, scanCandidates_result]
    exact congrArg List.head? (List.filterMap_congr rfl (fun p hp => by rw [h a ha p hp]))
  clear h
  unfold searchCertificates
  induction targets with
  | nil => rfl
  | cons a as ih =>
    have ha := htarget a (List.mem_cons_self)
    have has := ih (fun b hb => htarget b (List.mem_cons_of_mem a hb))
    simp only [collectTargets, ha, has]

theorem searchCertificates_divisor_sound {n d : ℕ} {evaluate : ℕ → Perturbation → Option CandidateAnswer}
    {targets : List ℕ} {box : List Perturbation}
    (h : searchCertificates n evaluate targets box = Sum.inl d) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  obtain ⟨a, _, ha⟩ := collectTargets_divisor_source h
  obtain ⟨v, _, hv⟩ := scanCandidates_source ha
  have hc := (verifyCandidate_spec.mp hv).2
  have hcheck : 2 ≤ d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hc
  exact ⟨hcheck.1, hcheck.2.1, Nat.dvd_of_mod_eq_zero hcheck.2.2⟩

theorem searchCertificates_record_sound {n : ℕ} {evaluate : ℕ → Perturbation → Option CandidateAnswer}
    {targets : List ℕ} {box : List Perturbation} {records : List (ℕ × ℕ)}
    (h : searchCertificates n evaluate targets box = Sum.inr records) {a e : ℕ}
    (hrec : (a, e) ∈ records) :
    a ∈ targets ∧ verifyOrder n (a, e) = true := by
  obtain ⟨ha, hhit⟩ := (collectTargets_order_iff h a e).mp hrec
  obtain ⟨_, _, hv⟩ := scanCandidates_source hhit
  exact ⟨ha, (verifyCandidate_spec.mp hv).2⟩

/-- With a successful tuple at a particular target, the sweep either already
returned a divisor or retained a verified exponent at that target. -/
theorem searchCertificates_covers_target {n a : ℕ} {evaluate : ℕ → Perturbation → Option CandidateAnswer}
    {targets : List ℕ} {box : List Perturbation} {records : List (ℕ × ℕ)}
    (h : searchCertificates n evaluate targets box = Sum.inr records)
    (ha : a ∈ targets) {v : Perturbation} (hv : v ∈ box)
    (hgood : verifyCandidate n a (evaluate a v) ≠ none) :
    ∃ e, (a, e) ∈ records := by
  have hh : searchTarget n a evaluate box ≠ none := scanCandidates_of_hit hv hgood
  cases hs : searchTarget n a evaluate box with
  | none => exact (hh hs).elim
  | some ans =>
    cases ans with
    | inl d =>
      obtain ⟨_, hf⟩ := collectTargets_of_divisor_hit
        (visit := fun a => searchTarget n a evaluate box) ha hs
      change searchCertificates n evaluate targets box = _ at hf
      rw [h] at hf
      cases hf
    | inr e => exact ⟨e, (collectTargets_order_iff h a e).mpr ⟨ha, hs⟩⟩

/-- Enumerate the four positive intervals using unary caps of the two widths. -/
def coefficientBoxFromCaps (cap : List Unit × List Unit) : List Perturbation :=
  coefficientBox (saturationIndices cap.1) (saturationIndices cap.2)
    (saturationIndices cap.1) (saturationIndices cap.2)

theorem coefficientBoxFromCaps_polyT : PolyT coefficientBoxFromCaps := by
  have input := PolyT.id' (α := List Unit × List Unit)
  have ha : PolyT (fun p : List Unit × List Unit => saturationIndices p.1) :=
    PolyT.comp saturationIndices_polyT (PolyT.fst input)
  have hb : PolyT (fun p : List Unit × List Unit => saturationIndices p.2) :=
    PolyT.comp saturationIndices_polyT (PolyT.snd input)
  exact cartesian_polyT (cartesian_polyT ha hb) (cartesian_polyT ha hb)

private theorem candidatePasses_polyT :
    PolyT (fun p : ℕ × ℕ × CandidateAnswer => candidatePasses p.1 p.2.1 p.2.2) := by
  let P := Nat × Nat × CandidateAnswer
  have h := PolyT.id' (α := P × Nat)
  have context := PolyT.fst h
  have n := PolyT.fst context
  have proposed := PolyT.snd h
  have divisor := PolyT.decide_and (PolyT.decide_le (PolyT.const 2) proposed)
    (PolyT.decide_and (PolyT.decide_lt proposed n) (PolyT.decide_eq (PolyT.mod n proposed) (PolyT.const 0)))
  have order := PolyT.comp verifyOrder_polyT
    (PolyT.prodMk n (PolyT.prodMk (PolyT.fst (PolyT.snd context)) proposed))
  exact PolyT.sumElim (f := fun (p : P) d => decide (2 ≤ d ∧ d < p.1 ∧ p.1 % d = 0))
    (g := fun (p : P) e => verifyOrder p.1 (p.2.1, e))
    (PolyT.snd (PolyT.snd (PolyT.id' (α := P)))) divisor order

private theorem verifyCandidate_polyT :
    PolyT (fun p : ℕ × ℕ × Option CandidateAnswer => verifyCandidate p.1 p.2.1 p.2.2) := by
  let P := Nat × Nat × Option CandidateAnswer
  have input := PolyT.id' (α := P × CandidateAnswer)
  have context := PolyT.fst input
  have answer := PolyT.snd input
  have passed := PolyT.comp candidatePasses_polyT (PolyT.prodMk (PolyT.fst context)
    (PolyT.prodMk (PolyT.fst (PolyT.snd context)) answer))
  exact PolyT.optionElim (f := fun (p : P) a => if candidatePasses p.1 p.2.1 a then some a else none)
    (PolyT.snd (PolyT.snd (PolyT.id' (α := P)))) (PolyT.const none)
    (PolyT.ite' (PolyT.decide_eq_true passed) (PolyT.some' answer) (PolyT.const none))

private theorem replyDivisor_polyT : PolyT replyDivisor := by
  have h : PolyT (fun p : ℕ × Option CandidateAnswer =>
      p.2.elim none (fun ans => ans.elim some (fun _ => none))) := by
    exact PolyT.optionElim (by fun_prop) (by fun_prop)
      (PolyT.sumElim (by fun_prop) (by fun_prop) (by fun_prop))
  exact h.congr (fun p => by
    obtain ⟨_, result⟩ := p
    cases result with
    | none => rfl
    | some r => cases r <;> rfl)

private theorem replyRecord_polyT : PolyT replyRecord := by
  have h : PolyT (fun p : ℕ × Option CandidateAnswer =>
      p.2.elim none (fun ans => ans.elim (fun _ => none) (fun e => some (p.1, e)))) := by
    exact PolyT.optionElim (by fun_prop) (by fun_prop)
      (PolyT.sumElim (by fun_prop) (by fun_prop) (by fun_prop))
  exact h.congr (fun p => by
    obtain ⟨_, result⟩ := p
    cases result with
    | none => rfl
    | some r => cases r <;> rfl)

private theorem collectReplies_polyT : PolyT collectReplies := by
  let reject := fun replies : List (ℕ × Option CandidateAnswer) => (replies.filterMap replyDivisor).head?
  have hd : PolyT reject := PolyT.head?
    (PolyT.filterMap (PolyT.comp replyDivisor_polyT (by fun_prop)) PolyT.id')
  have hr : PolyT (fun replies : List (ℕ × Option CandidateAnswer) =>
      replies.filterMap replyRecord) :=
    PolyT.filterMap (PolyT.comp replyRecord_polyT (by fun_prop)) PolyT.id'
  have h : PolyT (fun replies =>
      (reject replies).elim (Sum.inr (replies.filterMap replyRecord)) Sum.inl) :=
    PolyT.optionElim hd (PolyT.inr' hr) (by fun_prop)
  exact h.congr (fun replies => by
    cases hs : (replies.filterMap replyDivisor).head? <;>
      simp only [reject, collectReplies, hs, Option.elim])

/-- The sweep reduces to the coefficient evaluator on one tuple. The compiled
fold scans the full finite box, so its budget is the exhaustive count. -/
theorem searchCertificates_polyT {α : Type} [Enc α]
    (evaluate : α → ℕ → ℕ → Perturbation → Option CandidateAnswer)
    (he : PolyT (fun p : α × ℕ × ℕ × Perturbation =>
      evaluate p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    PolyT (fun p : α × ℕ × List ℕ × List Perturbation =>
      searchCertificates p.2.1 (evaluate p.1 p.2.1) p.2.2.1 p.2.2.2) := by
  let P := α × ℕ × List ℕ × List Perturbation
  let Q := P × ℕ
  let visit := fun q : Q => searchTarget q.1.2.1 q.2 (evaluate q.1.1 q.1.2.1) q.1.2.2.2
  have tick := PolyT.id' (α := Q × Perturbation)
  have q := PolyT.fst tick
  have p := PolyT.fst q
  have number := PolyT.fst (PolyT.snd p)
  have target := PolyT.snd q
  have heval : PolyT (fun x : Q × Perturbation =>
      evaluate x.1.1.1 x.1.1.2.1 x.1.2 x.2) :=
    PolyT.comp he (PolyT.prodMk (PolyT.fst p) (PolyT.prodMk number (PolyT.prodMk target (PolyT.snd tick))))
  have htry : PolyT (fun x : Q × Perturbation =>
      verifyCandidate x.1.1.2.1 x.1.2 (evaluate x.1.1.1 x.1.1.2.1 x.1.2 x.2)) :=
    PolyT.comp verifyCandidate_polyT
      (PolyT.prodMk number (PolyT.prodMk target heval))
  have traversal := PolyT.fst (PolyT.id' (α := Q))
  have hraw : PolyT (fun q : Q =>
      (q.1.2.2.2.filterMap (fun v =>
        verifyCandidate q.1.2.1 q.2 (evaluate q.1.1 q.1.2.1 q.2 v))).head?) :=
    PolyT.head? (PolyT.filterMap (f := fun (q : Q) v =>
      verifyCandidate q.1.2.1 q.2 (evaluate q.1.1 q.1.2.1 q.2 v)) htry
      (PolyT.snd (PolyT.snd (PolyT.snd traversal))))
  have hv : PolyT visit := hraw.congr (fun q => (scanCandidates_result _ _).symm)
  have hrecords : PolyT (fun p : P => p.2.2.1.map (fun a => (a, visit (p, a)))) :=
    PolyT.map (f := fun (p : P) a => (a, visit (p, a)))
      (PolyT.prodMk (PolyT.snd (PolyT.id' (α := Q))) hv)
      (PolyT.fst (PolyT.snd (PolyT.snd (PolyT.id' (α := P)))))
  exact (PolyT.comp collectReplies_polyT hrecords).congr
    (fun p => (collectTargets_eq_collectReplies _ _).symm)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
