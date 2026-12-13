/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRemainder
import ScalingRunWords

/-! Bounded candidate search on the two finite binary polynomial banks. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

open private extendRunWords extendRunWords_easy extendRunWords_spec uniformWordSize from ScalingRunWords

private abbrev SearchState := List Word × (Bool × Word)

private def binarySelectionStep (p : SearchState × Word) : SearchState :=
  (p.1.1, bif p.1.2.1 || !binaryWordModulusTest (p.1.1,p.2) then p.1.2 else (true,p.2))

/-- Return the success flag and first passing candidate. The divisor bank
is shared by all candidate tests. -/
def binaryWordModulusSelect (p : List Word × List Word) : Bool × Word :=
  (p.1.foldl (fun s w => binarySelectionStep (s,w)) (p.2,(false,[]))).2

private theorem binarySelectionStep_divisors (s : SearchState) (w : Word) :
    (binarySelectionStep (s,w)).1 = s.1 := rfl

private theorem binarySelectionStep_size (s : SearchState) (w : Word) :
    size (binarySelectionStep (s,w)).2.2 ≤ size s.2.2 + size w := by
  cases h : s.2.1 || !binaryWordModulusTest (s.1,w) <;> simp [binarySelectionStep, h]

private theorem binarySelectionFold_bounds (l : List Word) (s : SearchState) :
    let t := l.foldl (fun s w => binarySelectionStep (s,w)) s
    t.1 = s.1 ∧ size t.2.2 ≤ size s.2.2 + size l := by
  induction l generalizing s with
  | nil => exact ⟨rfl, Nat.le_add_right ..⟩
  | cons w l ih =>
    obtain ⟨d, b⟩ := ih (binarySelectionStep (s,w))
    refine ⟨d.trans (binarySelectionStep_divisors s w), ?_⟩
    simp only [List.foldl_cons, size_cons]
    have fit := binarySelectionStep_size s w
    omega

theorem binaryWordModulusSelect_poly : Poly binaryWordModulusSelect := by
  have accept : Poly (fun p : SearchState × Word => binaryWordModulusTest (p.1.1,p.2)) :=
    (show Poly (fun p : SearchState × Word => (p.1.1,p.2)) by fun_prop).compose
      binaryWordModulusTest_poly
  have combine : Easy (fun z : Bool × Bool => z.1 || !z.2) := Easy.finite _
  have guard := ((show Poly (fun p : SearchState × Word => p.1.2.1) by fun_prop).pair
    accept).compose combine.poly
  have set := Poly.choose guard
    (show Poly (fun p : SearchState × Word => p.1.2) by fun_prop)
    (show Poly (fun p : SearchState × Word => (true,p.2)) by fun_prop)
  have step : Poly binarySelectionStep :=
    (show Poly (fun p : SearchState × Word => p.1.1) by fun_prop).pair set
  have fold := Poly.fold_left step 1 1 (by
    intro s l pre
    have h := binarySelectionFold_bounds l s.2
    dsimp only at h
    have prefixSize : size l ≤ size s.1 := by
      obtain ⟨tail, ht⟩ := pre
      rw [← ht]
      have := size_append_right l tail
      have := size_pos tail
      omega
    have one (b : Bool) : size b = 1 := by cases b <;> rfl
    simp only [size_prod, h.1, one, pow_one, Nat.one_mul]
    omega)
  have prepare : Poly (fun p : List Word × List Word => (p.1,(p.2,(false,([] : Word))))) := by
    fun_prop
  exact (prepare.compose fold).sndCompose

theorem binaryWordModulusSelect_bounded :
    ∃ C d : ℕ,
      let budget (p : List Word × List Word) := C * (size p + 1) ^ d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordModulusSelect p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := binaryWordModulusSelect_poly
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

theorem binaryWordModulusSelect_spec (candidates divisors : List Word) :
    binaryWordModulusSelect (candidates,divisors) =
      match candidates.find? (fun w => binaryWordModulusTest (divisors,w)) with
      | some w => (true,w)
      | none => (false,[]) := by
  have found (l : List Word) (w : Word) :
      (l.foldl (fun s w => binarySelectionStep (s,w)) (divisors,(true,w))).2 = (true,w) := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.foldl_cons]
      have same : binarySelectionStep ((divisors,(true,w)),q) = (divisors,(true,w)) := rfl
      rw [same]
      exact ih
  induction candidates with
  | nil => rfl
  | cons q l ih =>
    change (l.foldl (fun s w => binarySelectionStep (s,w))
      (binarySelectionStep ((divisors,(false,[])),q))).2 = _
    cases h : binaryWordModulusTest (divisors,q) with
    | false =>
      have same : binarySelectionStep ((divisors,(false,[])),q) = (divisors,(false,[])) := by
        simp [binarySelectionStep, h]
      rw [same]
      simpa [List.find?_cons, h, binaryWordModulusSelect] using ih
    | true =>
      have same : binarySelectionStep ((divisors,(false,[])),q) = (divisors,(true,q)) := by
        simp [binarySelectionStep, h]
      rw [same]
      simpa [List.find?_cons, h] using found l q

def binaryMonicWord (d : ℕ) (w : Fin (2 ^ d)) : Word :=
  binaryCoefficientWord (binaryModulusCoefficients d w)

def binaryModulusTrialCandidates (d : ℕ) : List Word :=
  (List.finRange (2 ^ d)).map (binaryMonicWord d)

private def binaryTrialDivisorsThrough (h : ℕ) : List Word :=
  (List.range h).flatMap (fun j => binaryModulusTrialCandidates (j + 1))

def binaryModulusTrialDivisors (d : ℕ) : List Word := binaryTrialDivisorsThrough (d / 2)

private theorem binaryModulusNondivisor_iff (d e : ℕ) (w : Fin (2 ^ d))
    (q : Fin (2 ^ e)) :
    (binaryWordRemainder (binaryMonicWord e q, binaryMonicWord d w)).any id = true ↔
      binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm w) %ₘ
        binaryMonicPolynomial e ((KernelComputableAddress.packSig e).symm q) ≠ 0 := by
  simpa only [binaryMonicWord, binaryModulusCoefficients_polynomial] using
    binaryWordMonicTest_iff (binaryModulusCoefficients e q) (binaryModulusCoefficients_leading e q)
      (binaryModulusCoefficients d w)

theorem binaryWordModulusTest_eq (d : ℕ) (hd : 0 < d) (w : Fin (2 ^ d)) :
    binaryWordModulusTest (binaryModulusTrialDivisors d, binaryMonicWord d w) =
      binaryModulusTest d w := by
  apply Bool.eq_iff_iff.mpr
  rw [binaryWordModulusTest_spec, binaryModulusTest_iff d hd,
    binaryMonicPolynomial_irreducible_iff d hd, List.all_eq_true]
  constructor
  · intro all e he hehalf lower
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    let q := KernelComputableAddress.packSig (j + 1) lower
    have hmem : (binaryMonicWord (j + 1) q) ∈ binaryModulusTrialDivisors d := by
      exact List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega),
        List.mem_map.2 ⟨q, List.mem_finRange _, rfl⟩⟩
    simpa [q] using (binaryModulusNondivisor_iff d (j + 1) w q).1 (all _ hmem)
  · intro h q hq
    obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 hq
    obtain ⟨word, _, rfl⟩ := List.mem_map.1 hmem
    exact (binaryModulusNondivisor_iff d (j + 1) w word).2
      (h (j + 1) (by omega) (Nat.succ_le_of_lt (List.mem_range.1 hj)) _)

/-- The tape search on the numbered banks returns the same first modulus
as the executable finite-field choice. -/
theorem binaryWordModulusSelect_eq (d : ℕ) (hd : 0 < d) :
    binaryWordModulusSelect (binaryModulusTrialCandidates d, binaryModulusTrialDivisors d) =
      match findBinaryShiftModulus d with
      | some w => (true,binaryMonicWord d w)
      | none => (false,[]) := by
  rw [binaryWordModulusSelect_spec]
  have hfind : (binaryModulusTrialCandidates d).find?
      (fun w => binaryWordModulusTest (binaryModulusTrialDivisors d,w)) =
        (findBinaryShiftModulus d).map (binaryMonicWord d) := by
    simp [binaryModulusTrialCandidates, findBinaryShiftModulus,
      binaryWordModulusTest_eq d hd]
  rw [hfind]
  cases findBinaryShiftModulus d <;> rfl

private theorem binaryDigit_phrase (n m i : ℕ) (hi : i < (phrase m n).length) :
    Bits.digit (phrase m n)[i] = KernelComputableAddress.digit 2 n i := by
  induction m generalizing n i with
  | zero => simp [phrase] at hi
  | succ m ih =>
    cases i with
    | zero =>
      change Bits.digit (if n % 2 = 0 then false else true) = _
      unfold KernelComputableAddress.digit
      have hmod := Nat.mod_lt n (by decide : 0 < 2)
      split <;> simp_all [Bits.digit]
    | succ i =>
      have hib : i < (phrase m (n / 2)).length := by
        rw [phrase_length] at hi ⊢
        omega
      change Bits.digit (phrase m (n / 2))[i] = _
      rw [ih _ _ hib]
      simp only [KernelComputableAddress.digit, Nat.div_div_eq_div_mul, pow_succ']

private theorem binaryDigit_coeff (x : ZMod 2) : Bits.digit (x == 1) = x.val := by
  decide +revert

theorem binaryMonicWord_eq_phrase (d : ℕ) (w : Fin (2 ^ d)) :
    binaryMonicWord d w = phrase d w.val ++ [true] := by
  apply List.ext_getElem
  · simp [binaryMonicWord, phrase_length]
  · intro i hleft hright
    apply (show Function.Injective Bits.digit from by intro b c; cases b <;> cases c <;> decide)
    change i < (binaryCoefficientWord (binaryModulusCoefficients d w)).length at hleft
    change Bits.digit (binaryCoefficientWord (binaryModulusCoefficients d w))[i] = _
    rw [binaryCoefficientWord_get]
    have hi : i < d + 1 := by simpa using hleft
    by_cases h : i < d
    · have hphrase : i < (phrase d w.val).length := by simpa [phrase_length] using h
      rw [List.getElem_append_left hphrase, binaryDigit_phrase _ _ _ hphrase,
        binaryDigit_coeff, binaryCoeff, dite_eq_left hi]
      simp only [binaryModulusCoefficients, Vector.getElem_ofFn]
      let j : Fin d := ⟨i,h⟩
      change (Fin.snoc (α := fun _ => ZMod 2) ((KernelComputableAddress.packSig d).symm w)
        1 j.castSucc).val = KernelComputableAddress.digit 2 w.val j.val
      rw [Fin.snoc_castSucc]
      conv_rhs => rw [← (KernelComputableAddress.packSig d).apply_symm_apply w,
        KernelComputableAddress.digit_packSig]
    · have eq : i = d := by omega
      subst i
      rw [binaryCoeff, dite_eq_left (Nat.lt_succ_self _), binaryModulusCoefficients_leading,
        List.getElem_append_right (phrase_length d w.val).le]
      simp [Bits.digit, phrase_length]

theorem binaryModulusTrialCandidates_scaling (d : ℕ) :
    binaryModulusTrialCandidates d = (scalingRunWords d).map (· ++ [true]) := by
  simp only [binaryModulusTrialCandidates, scalingRunWords, List.map_map, Function.comp_def]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [binaryMonicWord_eq_phrase]

private def binaryCandidatePrice (width : Tally) : ℕ :=
  12 * (width.length + 1) * 2 ^ width.length + size (scalingRunWords width.length)

private theorem binaryModulusTrialCandidates_task :
    Computes binaryCandidatePrice (fun width => binaryModulusTrialCandidates width.length) := by
  have append : Easy (fun l : List Word => l.map (· ++ [true])) := by fun_prop
  have command := scalingRunWords_task.compose (append.on (fun t : Tally => scalingRunWords t.length))
  refine command.conform (fun _ => rfl) (fun _ => rfl) ?_
  intro t
  change send ((scalingRunWords t.length).map (· ++ [true])) =
    send (binaryModulusTrialCandidates t.length)
  exact congrArg (send (X := List Word)) (binaryModulusTrialCandidates_scaling t.length).symm

/-- The full monic candidate bank is generated by the pinned binary counter,
with one final scan to append the leading coefficients. -/
theorem binaryModulusTrialCandidates_bounded :
    BoundedTask binaryCandidatePrice (fun width => size width + binaryCandidatePrice width)
      (fun width => send (X := Tally) width)
      (fun width => send (binaryModulusTrialCandidates width.length)) :=
  BoundedTask.of_time binaryModulusTrialCandidates_task

theorem binaryModulusTrialCandidates_size (d : ℕ) :
    size (binaryModulusTrialCandidates d) = (2 * d + 4) * 2 ^ d + 1 := by
  rw [binaryModulusTrialCandidates_scaling, uniformWordSize (d + 1)]
  · simp only [List.length_map, scalingRunWords_length]
    ring
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
    simp [phrase_length]

private theorem binaryTrialDivisorsThrough_succ (h : ℕ) :
    binaryTrialDivisorsThrough (h + 1) =
      binaryTrialDivisorsThrough h ++ binaryModulusTrialCandidates (h + 1) := by
  simp [binaryTrialDivisorsThrough, List.range_succ]

private theorem binaryTrialDivisorsThrough_size (h : ℕ) :
    size (binaryTrialDivisorsThrough h) ≤ (2 * h + 4) * 2 ^ (h + 1) + 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hadd := size_append_right (binaryTrialDivisorsThrough h) (binaryModulusTrialCandidates (h + 1))
    rw [← binaryTrialDivisorsThrough_succ, binaryModulusTrialCandidates_size] at hadd
    rw [show (2 : ℕ) ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) from Nat.pow_succ']
    nlinarith [Nat.zero_le (2 ^ (h + 1) : ℕ)]

private def binaryDivisorState (n : ℕ) : List Word × List Word :=
  (scalingRunWords n, binaryTrialDivisorsThrough n)

private def binaryDivisorStep (p : Unit × (List Word × List Word)) : List Word × List Word :=
  let next := extendRunWords p.2.1
  (next, p.2.2 ++ next.map (· ++ [true]))

private theorem binaryDivisorStep_easy : Easy binaryDivisorStep := by
  have grow : Easy (fun p : Unit × (List Word × List Word) => extendRunWords p.2.1) :=
    (show Easy (fun p : Unit × (List Word × List Word) => p.2.1) by fun_prop).compose extendRunWords_easy
  unfold binaryDivisorStep
  fun_prop

private def binaryDivisorStatePrice (n : ℕ) : ℕ := (8 * n + 16) * 2 ^ n + 8

private theorem binaryDivisorState_fits (n : ℕ) :
    size ((), binaryDivisorState n) + 2 ≤ binaryDivisorStatePrice n := by
  have h := binaryTrialDivisorsThrough_size n
  simp only [binaryDivisorStatePrice, binaryDivisorState, size_prod, scalingRunWords_size,
    show size () = 1 from rfl]
  rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n from Nat.pow_succ'] at h
  nlinarith [Nat.zero_le (n * 2 ^ n : ℕ), Nat.zero_le (2 ^ n : ℕ)]

private theorem binaryDivisorStatePrice_mono : Monotone binaryDivisorStatePrice := by
  intro i j hij
  unfold binaryDivisorStatePrice
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hij)) _

private theorem binaryDivisorFoldCost (ticks : Tally) :
    Task.foldCost (fun (_ : Unit) rest => size ((), binaryDivisorState rest.length) + 1) ticks ≤
      ticks.length * binaryDivisorStatePrice ticks.length + 1 := by
  induction ticks with
  | nil => simp [Task.foldCost]
  | cons tick ticks ih =>
    have h := binaryDivisorState_fits ticks.length
    simp only [Task.foldCost, List.length_cons]
    calc
      _ ≤ binaryDivisorStatePrice ticks.length + (ticks.length * binaryDivisorStatePrice ticks.length + 1) :=
        Nat.add_le_add (by omega) ih
      _ = (ticks.length + 1) * binaryDivisorStatePrice ticks.length + 1 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (binaryDivisorStatePrice_mono (by omega))) _

/-- Generate exactly the monic trial divisors of degrees `1` through `n`.
At each iteration reuse the binary word bank from the preceding degree. -/
theorem binaryTrialDivisorsThrough_task :
    Computes (fun ticks : Tally => 20 + size ticks +
      (ticks.length + 1) * binaryDivisorStatePrice ticks.length)
      (fun ticks => binaryTrialDivisorsThrough ticks.length) := by
  let seed : Unit → Tree := fun _ => send (binaryDivisorState 0)
  let cost (_ : Unit) (l : Tally) (_ : Unit) := size ((), binaryDivisorState l.length)
  let state (l : Tally) (_ : Unit) := send (binaryDivisorState l.length)
  let item (_ u : Unit) := send u
  have initial : Task (fun _ : {y : Unit // True} => 0)
      (fun y => seed y.val) (fun y => state [] y.val) := Task.self
  have step : Task (fun p : {p : Unit × Tally × Unit // True} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => .fork (item p.val.2.2 p.val.1) (state p.val.2.1 p.val.2.2))
      (fun p => state (p.val.1 :: p.val.2.1) p.val.2.2) := by
    refine (binaryDivisorStep_easy.on (fun p : {p : Unit × Tally × Unit // True} =>
      (p.val.1, binaryDivisorState p.val.2.1.length))).conform ?_ (fun _ => rfl) ?_
    · intro p
      cases p.val.1
      rfl
    · intro p
      simp only [binaryDivisorStep, binaryDivisorState, state, List.length_cons,
        extendRunWords_spec, binaryTrialDivisorsThrough_succ, binaryModulusTrialCandidates_scaling]
  have folded := Task.foldRight (p := item) (f := state) (seed := seed)
    (D := fun _ _ => True) (b := fun _ => 0) (a := cost)
    (fun _ _ _ _ => trivial) initial step
  have run := folded.on (fun ts : Tally => (⟨(ts, ()), trivial⟩ : {p : Tally × Unit // True}))
  have setup := (Task.supply (seed ()) (send : Tally → Tree)).compose
    (Task.exchange (fun _ : Tally => seed ()) (send : Tally → Tree))
  have compute := setup.compose (run.conform (fun _ => rfl)
    (fun ts => by simp only [item, Task.forest_send]) (fun _ => rfl))
  have finish := (Easy.snd : Easy (Prod.snd : List Word × List Word → List Word)).on
    (fun ticks : Tally => binaryDivisorState ticks.length)
  refine (compute.compose finish).mono ?_
  intro ticks
  have foldBound := binaryDivisorFoldCost ticks
  have finishBound := binaryDivisorState_fits ticks.length
  change 0 + ((seed ()).count + size ticks) +
    (0 + Task.foldCost (fun (_ : Unit) rest => size ((), binaryDivisorState rest.length) + 1) ticks) +
      size (binaryDivisorState ticks.length) ≤ _
  rw [show (seed ()).count = 5 by decide]
  change 1 + size (binaryDivisorState ticks.length) + 1 + 2 ≤ _ at finishBound
  rw [Nat.add_mul, Nat.one_mul]
  omega

private def binaryDivisorPrice (ticks : Tally) : ℕ :=
  20 + size ticks + (ticks.length + 1) * binaryDivisorStatePrice ticks.length

private def binarySearchBanks (d : ℕ) : List Word × List Word :=
  (binaryModulusTrialCandidates d, binaryModulusTrialDivisors d)

private theorem binarySearchBanks_task :
    Task (fun d : ℕ => binaryCandidatePrice (tally d) +
      (size (binaryModulusTrialCandidates d) + binaryDivisorPrice (tally (d / 2))))
      (fun d => send (tally d, tally (d / 2))) (fun d => send (binarySearchBanks d)) := by
  have cand := (binaryModulusTrialCandidates_task.on tally).left (fun d => send (tally (d / 2)))
  have divisors := (binaryTrialDivisorsThrough_task.on (fun d => tally (d / 2))).right
    (fun d => send (binaryModulusTrialCandidates d))
  have first : Task (fun d : ℕ => binaryCandidatePrice (tally d))
      (fun d => send (tally d, tally (d / 2)))
      (fun d => .fork (send (binaryModulusTrialCandidates d)) (send (tally (d / 2)))) :=
    cand.conform (fun _ => rfl) (fun _ => rfl) (fun d => by simp)
  have second : Task (fun d : ℕ => size (binaryModulusTrialCandidates d) +
      binaryDivisorPrice (tally (d / 2)))
      (fun d => .fork (send (binaryModulusTrialCandidates d)) (send (tally (d / 2))))
      (fun d => send (binarySearchBanks d)) :=
    divisors.conform (fun _ => rfl) (fun _ => rfl)
      (fun d => by simp [binarySearchBanks, binaryModulusTrialDivisors])
  exact first.compose second

def binarySearchScale (d : ℕ) : ℕ := (d + 1) * 2 ^ d

private theorem binarySearchBanks_size (d : ℕ) : size (binarySearchBanks d) ≤ 18 * binarySearchScale d := by
  have hhalf : d / 2 ≤ d := Nat.div_le_self _ _
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hhalf
  have hb : size (binaryModulusTrialDivisors d) ≤ (2 * d + 4) * (2 * 2 ^ d) + 1 := by
    apply (binaryTrialDivisorsThrough_size (d / 2)).trans
    rw [show (2 : ℕ) ^ (d / 2 + 1) = 2 * 2 ^ (d / 2) from Nat.pow_succ']
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hpow)) _
  simp only [binarySearchBanks, binarySearchScale, size_prod, binaryModulusTrialCandidates_size]
  nlinarith [Nat.one_le_two_pow (n := d), Nat.zero_le (d * 2 ^ d : ℕ)]

private theorem binarySearchBanks_budget : Dom binarySearchScale
    (fun d => binaryCandidatePrice (tally d) +
      (size (binaryModulusTrialCandidates d) + binaryDivisorPrice (tally (d / 2)))) := by
  refine ⟨2, 100, fun d => ?_⟩
  let S := binarySearchScale d
  have hS : d + 1 ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hSpos : 1 ≤ S := by omega
  have hhalf : d / 2 ≤ d := Nat.div_le_self _ _
  have hprice := binaryDivisorStatePrice_mono hhalf
  have hstate : binaryDivisorStatePrice d ≤ 24 * S := by
    dsimp only [binaryDivisorStatePrice, S, binarySearchScale]
    nlinarith [Nat.one_le_two_pow (n := d), Nat.zero_le (d * 2 ^ d : ℕ)]
  have hc : binaryCandidatePrice (tally d) + size (binaryModulusTrialCandidates d) ≤ 22 * S := by
    simp only [binaryCandidatePrice, tally_length, scalingRunWords_size, binaryModulusTrialCandidates_size,
      S, binarySearchScale]
    nlinarith [Nat.one_le_two_pow (n := d), Nat.zero_le (d * 2 ^ d : ℕ)]
  have hd : binaryDivisorPrice (tally (d / 2)) ≤ 20 + (2 * S + 1) + S * (24 * S) := by
    simp only [binaryDivisorPrice, size_tally, tally_length]
    exact Nat.add_le_add (Nat.add_le_add_left (by omega) _) (Nat.mul_le_mul (by omega) (hprice.trans hstate))
  change _ ≤ 100 * (S + 1) ^ 2
  nlinarith

/-- Run the complete trial-division selector on one machine. The header
contains unary `d` and `d/2`; work is polynomial in `(d+1) * 2^d`. -/
theorem binaryShiftModulusTape_task :
    ∃ C e : ℕ,
      let budget (d : {n : ℕ // 0 < n}) := C * (binarySearchScale d.val + 1) ^ e
      Task budget
        (fun d => send (tally d.val, tally (d.val / 2)))
        (fun d => send (match findBinaryShiftModulus d.val with
          | some w => (true,binaryMonicWord d.val w)
          | none => (false,([] : Word)))) := by
  obtain ⟨s, hdom, search⟩ := binaryWordModulusSelect_poly
  have sdom : Dom binarySearchScale (fun d => s (binarySearchBanks d)) := by
    have bound : Dom binarySearchScale (fun d => size (binarySearchBanks d)) :=
      ((Dom.const _ 18).mul (Dom.base _)).mono binarySearchBanks_size
    exact (hdom.map binarySearchBanks).sub bound
  obtain ⟨e, C, bound⟩ := binarySearchBanks_budget.add sdom
  refine ⟨C, e, ?_⟩
  have full := binarySearchBanks_task.compose (search.on binarySearchBanks)
  have task := (full.mono bound).on (fun d : {n : ℕ // 0 < n} => d.val)
  refine task.conform (fun _ => rfl) (fun _ => rfl) ?_
  intro d
  unfold binarySearchBanks
  rw [binaryWordModulusSelect_eq d.val d.property]
  cases findBinaryShiftModulus d.val <;> rfl

theorem binaryShiftModulusTape_bounded :
    ∃ C e : ℕ,
      let budget (d : {n : ℕ // 0 < n}) := C * (binarySearchScale d.val + 1) ^ e
      BoundedTask budget (fun d => size (tally d.val, tally (d.val / 2)) + budget d)
        (fun d => send (tally d.val, tally (d.val / 2)))
        (fun d => send (match findBinaryShiftModulus d.val with
          | some w => (true,binaryMonicWord d.val w)
          | none => (false,([] : Word)))) := by
  obtain ⟨C, e, task⟩ := binaryShiftModulusTape_task
  exact ⟨C, e, BoundedTask.of_time task⟩

/-- Connect the generated modulus to the exact field used by the Walsh
projection and its indexed shift order. -/
theorem walshShiftModulusTape_task :
    ∃ C e : ℕ,
      let header (k : ℕ) := (tally (walshShiftDegree k), tally (walshShiftDegree k / 2))
      let budget (k : ℕ) := C * (binarySearchScale (walshShiftDegree k) + 1) ^ e
      Task budget
        (fun k => send (header k))
        (fun k => send (true,binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k))) := by
  have pos (k : ℕ) : 0 < walshShiftDegree k := by
    change 0 < Nat.clog 2 (walshQueryCount k)
    rw [walshQueryCount_clog]
    omega
  obtain ⟨C, e, task⟩ := binaryShiftModulusTape_task
  refine ⟨C, e, (task.on (fun k => ⟨walshShiftDegree k,pos k⟩)).conform
    (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro k
  obtain ⟨w, hw, _⟩ := findBinaryShiftModulus_spec _ (pos k)
  simp [walshShiftModulusWord, hw]

theorem walshShiftModulusTape_bounded :
    ∃ C e : ℕ,
      let header (k : ℕ) := (tally (walshShiftDegree k), tally (walshShiftDegree k / 2))
      let budget (k : ℕ) := C * (binarySearchScale (walshShiftDegree k) + 1) ^ e
      BoundedTask budget (fun k => size (header k) + budget k)
        (fun k => send (header k))
        (fun k => send (true,binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k))) := by
  obtain ⟨C, e, task⟩ := walshShiftModulusTape_task
  exact ⟨C, e, BoundedTask.of_time task⟩

theorem walshShiftModulusTape_scale (k : ℕ) :
    binarySearchScale (walshShiftDegree k) ≤ 2 * walshQueryCount k ^ 2 := by
  let e := walshQueryExponent k
  have hsmall : e + 2 ≤ 1 + 2 ^ e := by have := Nat.lt_two_pow_self (n := e); omega
  unfold binarySearchScale walshShiftDegree
  rw [walshQueryCount_clog]
  change (e + 1 + 1) * 2 ^ (e + 1) ≤ 2 * (1 + 2 ^ e) ^ 2
  calc
    _ ≤ (1 + 2 ^ e) * (2 * (1 + 2 ^ e)) :=
      Nat.mul_le_mul hsmall (by rw [pow_succ]; omega)
    _ = _ := by ring

end AdaptiveTape

#print axioms AdaptiveTape.binaryWordModulusSelect_bounded
#print axioms AdaptiveTape.binaryWordModulusSelect_spec
#print axioms AdaptiveTape.binaryWordModulusSelect_eq
#print axioms AdaptiveTape.binaryModulusTrialCandidates_bounded
#print axioms AdaptiveTape.binaryTrialDivisorsThrough_task
#print axioms AdaptiveTape.binaryShiftModulusTape_bounded
#print axioms AdaptiveTape.walshShiftModulusTape_bounded
#print axioms AdaptiveTape.walshShiftModulusTape_scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
