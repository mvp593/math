/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.WordMachine
import IntegerFactoring.FactoringScheduleMachine
import IntegerFactoring.DivisorAdapter
import ToTuring.Lib.Nat1b

namespace IntegerFactoring

open Computability Filter Groundwork Turing

private def unaryBudget (exponent : Nat) : List Unit := List.replicate (2 ^ exponent) ()

private abbrev paddedWordProgram (exponent : List Bool → Nat)
    (work : List Bool × List Unit → List Bool) : Stepped (List Bool) (List Bool) where
  σ := (List Bool × List Unit) ⊕ List Bool
  init x := .inl (x, [()])
  step s := s.elim
    (fun p => if exponent p.1 ≤ p.2.length.log2 then .inr (work p) else .inl (p.1, p.2 ++ p.2))
    Sum.inr
  out s := s.elim (fun _ => none) some

private def paddedWordProgram_isPolyT {exponent : List Bool → Nat} {work : List Bool × List Unit → List Bool}
    (he : PolyT exponent) (hw : PolyT work) : IsPolyT (paddedWordProgram exponent work) where
  enc := inferInstanceAs (Enc ((List Bool × List Unit) ⊕ List Bool))
  carried := inferInstanceAs (Carried ((List Bool × List Unit) ⊕ List Bool))
  init := PolyT.inl' (PolyT.prodMk PolyT.id' (PolyT.const [()]))
  step := (by
    let P := List Bool × List Unit
    let State := P ⊕ List Bool
    let stepPending (p : P) : State :=
      if exponent p.1 ≤ p.2.length.log2 then .inr (work p) else .inl (p.1, p.2 ++ p.2)
    have hp := PolyT.id' (α := P)
    have hwritten := PolyT.snd hp
    have hlog := PolyT.log2' (PolyT.length hwritten)
    have hexp := PolyT.comp he (PolyT.fst hp)
    have hbranch : PolyT stepPending :=
      PolyT.ite' (PolyT.decide_le hexp hlog) (PolyT.inr' hw)
        (PolyT.inl' (PolyT.prodMk (PolyT.fst hp) (PolyT.append hwritten hwritten)))
    have hin : PolyT (fun p : State × P => stepPending p.2) :=
      PolyT.comp hbranch (PolyT.snd PolyT.id')
    have hout : PolyT (fun p : State × List Bool => (.inr p.2 : State)) :=
      PolyT.inr' (PolyT.snd PolyT.id')
    exact PolyT.sumElim (f := fun _ => stepPending) (g := fun _ => Sum.inr) PolyT.id' hin hout)
  out := (by
    let State := (List Bool × List Unit) ⊕ List Bool
    have hout : PolyT (fun p : State × List Bool => some p.2) :=
      PolyT.some' (PolyT.snd PolyT.id')
    exact PolyT.sumElim (f := fun _ _ => none) (g := fun _ => some)
      (PolyT.id' (α := State)) (PolyT.const none) hout)

private theorem size_word (x : List Bool) : size x = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [size_list, List.map_cons, List.sum_cons, size_bool, List.length_cons] at ih ⊢
    omega

private theorem size_unaryBudget (k : Nat) : size (unaryBudget k) = 2 * 2 ^ k + 1 := by
  simp [unaryBudget, size_list, Nat.mul_comm]

private theorem paddedWordProgram_reaches (exponent : List Bool → Nat)
    (work : List Bool × List Unit → List Bool) (x : List Bool) :
    ∀ (rounds k : Nat), k + rounds = exponent x →
      (paddedWordProgram exponent work).Reaches
        (size x + size (unaryBudget (exponent x)) + size (work (x, unaryBudget (exponent x))) + 2)
        (work (x, unaryBudget (exponent x))) (.inl (x, unaryBudget k)) (rounds + 1)
  | 0, k, hk => by
    have he : k = exponent x := by omega
    subst k
    refine .step rfl ?_ ?_
    · simp only [size_inl, size_prod, Prod.fst, Prod.snd]
      omega
    · have hstep : (paddedWordProgram exponent work).step (.inl (x, unaryBudget (exponent x))) =
          .inr (work (x, unaryBudget (exponent x))) := by
        simp [paddedWordProgram, unaryBudget, Nat.log2_two_pow]
      rw [hstep]
      refine .halt rfl ?_
      rw [size_inr]
      omega
  | rounds + 1, k, hk => by
    have hnext : ¬ exponent x ≤ k := by omega
    refine .step rfl ?_ ?_
    · simp only [size_inl, size_prod, Prod.fst, Prod.snd, size_unaryBudget]
      have hpow : 2 ^ k ≤ 2 ^ exponent x := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hdouble : unaryBudget k ++ unaryBudget k = unaryBudget (k + 1) := by
        simp only [unaryBudget, List.replicate_append_replicate, Nat.pow_succ, Nat.mul_two]
      have he : (paddedWordProgram exponent work).step (.inl (x, unaryBudget k)) =
          .inl (x, unaryBudget (k + 1)) := by
        have hl : (unaryBudget k).length.log2 = k := by simp [unaryBudget, Nat.log2_two_pow]
        simp only [paddedWordProgram, Sum.elim_inl, hl, if_neg hnext, hdouble]
      rw [he]
      exact paddedWordProgram_reaches exponent work x rounds (k + 1) (by omega)

private theorem exists_paddedWord_machine {exponent : List Bool → Nat} {work : List Bool × List Unit → List Bool}
    (he : PolyT exponent) (hw : PolyT work) :
    ∃ (M : TM2ComputableAux Bool Bool) (c : Nat), (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ x : List Bool, let y := work (x, unaryBudget (exponent x))
        Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun) (some (y.map M.outputAlphabet.invFun))
          (c * (exponent x + 2) * (3 * x.length + 2 * 2 ^ exponent x + 2 * y.length + 6) ^ c)) := by
  letI := paddedWordProgram_isPolyT he hw
  obtain ⟨M, c, hfin, hrun⟩ := exists_wordStepped_machine (paddedWordProgram exponent work)
  refine ⟨M, c, hfin, ?_⟩
  intro x y
  let S := size x + size (unaryBudget (exponent x)) + size y + 2
  have hreach : (paddedWordProgram exponent work).Runs x (exponent x + 1) S y :=
    paddedWordProgram_reaches exponent work x (exponent x) 0 (by omega)
  have hy : y.length ≤ S := by dsimp only [S]; rw [size_word y]; omega
  have hlen : x.length + S + 1 = 3 * x.length + 2 * 2 ^ exponent x + 2 * y.length + 6 := by
    dsimp only [S]
    rw [size_word x, size_unaryBudget, size_word y]
    omega
  simpa only [hlen] using hrun x (exponent x + 1) S y hreach hy

/-- The unary schedule grows with the input, while computing its binary
exponent only requires polynomial time in the original input length. -/
def factoringBudgetExponent (A bits : Nat) : Nat := A * (factoringScale bits + 1)

private theorem factoringBudgetExponent_polyT (A : Nat) :
    PolyT (fun x : List Bool => factoringBudgetExponent A x.length) := by
  have hlen : PolyT (fun x : List Bool => x.length) := PolyT.length PolyT.id'
  have hd := PolyT.comp factoringDegree_polyT hlen
  have hz := PolyT.comp factoringLog_unary.poly hlen
  exact PolyT.mul (PolyT.const A) (PolyT.add (PolyT.mul hd (PolyT.mul hd hz)) (PolyT.const 1))

private theorem paddedClock_le (q a t b y e : Nat) (ht : 0 < t)
    (hb : b ≤ 2 ^ (a * t)) (hy : y ≤ 2 ^ (a * t)) (he : e ≤ a * t) :
    q * (e + 2) * (3 * b + 2 * 2 ^ e + 2 * y + 6) ^ q ≤
      2 ^ ((q + a + 2 + (a + 4) * q) * t) := by
  let H := (2 : Nat) ^ (a * t)
  have hH : 1 ≤ H := Nat.two_pow_pos _
  have hp : 2 ^ e ≤ H := Nat.pow_le_pow_right (by decide) he
  have hE : e ≤ H := Nat.lt_two_pow_self.le.trans hp
  change b ≤ H at hb
  change y ≤ H at hy
  have harg : 3 * b + 2 * 2 ^ e + 2 * y + 6 ≤ 16 * H := by omega
  have hcount : e + 2 ≤ 4 * H := by omega
  have hq : q ≤ 2 ^ (q * t) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ ht))
  have h4 : 4 * H ≤ 2 ^ ((a + 2) * t) := by
    calc
      _ = 2 ^ (a * t + 2) := by rw [Nat.pow_add]; norm_num [H, Nat.mul_comm]
      _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul]; omega
  have h16 : 16 * H ≤ 2 ^ ((a + 4) * t) := by
    calc
      _ = 2 ^ (a * t + 4) := by rw [Nat.pow_add]; norm_num [H, Nat.mul_comm]
      _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); rw [Nat.add_mul]; omega
  calc
    _ ≤ 2 ^ (q * t) * 2 ^ ((a + 2) * t) * (2 ^ ((a + 4) * t)) ^ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hq (hcount.trans h4)) (Nat.pow_le_pow_left (harg.trans h16) q)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring

/-- Assemble a single deterministic finite-alphabet TM2 from a padded
smallest-factor algorithm whose budget follows the integer search schedule. -/
theorem twoThirds_of_paddedFactoring (A : Nat) (work : Nat × List Unit → Nat) (hw : PolyT work)
    (hcorrect : ∀ n, work (n, List.replicate (2 ^ factoringBudgetExponent A n.size) ()) = n.minFac) :
    TwoThirdsBound := by
  let exponent (x : List Bool) := factoringBudgetExponent A x.length
  let bitsWork (p : List Bool × List Unit) := (work (PolyT.bval p.1, p.2)).bits
  have hconvert : PolyT (fun p : List Bool × List Unit => (PolyT.bval p.1, p.2)) :=
    PolyT.prodMk (PolyT.bval' (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')
  have hbits : PolyT bitsWork := PolyT.bits (PolyT.comp hw hconvert)
  obtain ⟨M, q, hfin, hrun⟩ := exists_paddedWord_machine (factoringBudgetExponent_polyT A) hbits
  let clock (n : Nat) :=
    q * (factoringBudgetExponent A n.size + 2) *
      (3 * n.size + 2 * 2 ^ factoringBudgetExponent A n.size + 2 * n.minFac.size + 6) ^ q
  have hwork (n : Nat) : bitsWork (encodeNat n, unaryBudget (exponent (encodeNat n))) =
      encodeNat n.minFac := by
    have hread : PolyT.bval (encodeNat n) = n := by rw [encodeNat_eq_bits, PolyT.bval_bits]
    change (work (PolyT.bval (encodeNat n),
      List.replicate (2 ^ factoringBudgetExponent A (encodeNat n).length) ())).bits = encodeNat n.minFac
    rw [hread, encodeNat_length, hcorrect, encodeNat_eq_bits]
  have runs (n : Nat) : Nonempty (TM2OutputsInTime M.tm ((encodeNat n).map M.inputAlphabet.invFun)
      (some ((encodeNat n.minFac).map M.outputAlphabet.invFun)) (clock n)) := by
    have observed := hrun (encodeNat n)
    have value : bitsWork (encodeNat n, unaryBudget (factoringBudgetExponent A (encodeNat n).length)) =
        encodeNat n.minFac := hwork n
    dsimp only at observed
    rw [value] at observed
    simpa only [encodeNat_length, clock] using observed
  let Q : TM2Computable encodeNat encodeNat Nat.minFac :=
    { toTM2ComputableAux := M
      outputsFun := fun n => (Classical.choice (runs n)).toTM2Outputs }
  let a := max 1 (2 * A)
  let C := q + a + 2 + (a + 4) * q
  apply twoThirds_of_schedule_steps Q hfin (C : ℝ) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (1 : Nat)] with n hn
  let t := factoringScale n.size
  have hbpos : 0 < n.size := Nat.size_pos.mpr hn
  have hd := factoringDegree_pos hbpos
  have hlog : factoringLog n.size ≤ t := calc
    _ ≤ factoringHeight n.size := Nat.le_mul_of_pos_left _ hd
    _ ≤ t := Nat.le_mul_of_pos_left _ hd
  have ht : 0 < t := (Nat.succ_pos n.size.log2).trans_le hlog
  have ha : 1 ≤ a := Nat.le_max_left _ _
  have hta : t ≤ a * t := Nat.le_mul_of_pos_left _ ha
  have hb : n.size ≤ 2 ^ (a * t) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (hlog.trans hta))
  have hy : n.minFac.size ≤ 2 ^ (a * t) :=
    (Nat.size_le_size (Nat.minFac_le hn)).trans hb
  have he : factoringBudgetExponent A n.size ≤ a * t := by
    calc
      _ ≤ A * (t + t) := Nat.mul_le_mul_left _ (by omega : t + 1 ≤ t + t)
      _ = (2 * A) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hsteps : (Q.outputsFun n).steps ≤ clock n := (Classical.choice (runs n)).steps_le_m
  have hrate := hsteps.trans (paddedClock_le q a t n.size n.minFac.size _ ht hb hy he)
  have hreal : ((Q.outputsFun n).steps : ℝ) ≤ (2 : ℝ) ^ (C * t : Nat) := by
    exact_mod_cast hrate
  simpa only [← Real.rpow_natCast, Nat.cast_mul] using hreal

set_option maxHeartbeats 800000 in
/-- Supply one padded divisor routine and use its original-input budget
for every cofactor on the traversal stack. -/
theorem twoThirds_of_paddedDivisor (A : Nat) (divisor : List Unit → Nat → Option Nat)
    (hdivisor : PolyT (fun p : List Unit × Nat => divisor p.1 p.2))
    (hcorrect : ∀ n m : Nat, 2 ≤ m → m ≤ n →
      let out := divisor (List.replicate (2 ^ factoringBudgetExponent A n.size) ()) m
      out.elim m.Prime (fun d => 2 ≤ d ∧ d < m ∧ d ∣ m)) :
    TwoThirdsBound := by
  let work (p : Nat × List Unit) := minimumFromDivisor (divisor p.2) p.1
  have input := PolyT.id' (α := Nat × List Unit)
  have args : PolyT (fun p : Nat × List Unit => (p.2, p.1)) :=
    PolyT.prodMk (PolyT.snd input) (PolyT.fst input)
  have hw : PolyT work := (PolyT.comp
    (f := fun p : List Unit × Nat => minimumFromDivisor (divisor p.1) p.2)
    (minimumFromDivisor_polyT divisor hdivisor) args).congr (fun _ => rfl)
  exact twoThirds_of_paddedFactoring A work hw (fun n => minimumFromDivisor_correct_on _ n (hcorrect n))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
