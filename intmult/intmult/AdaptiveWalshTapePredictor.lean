/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPredictorRecurrence
import AdaptiveHermiteTapeArithmetic

/-! Evaluate the shifted Walsh predictor on binary registers, with one
iteration for each tick of the interpolation degree. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier
open private hermiteSignedMul_width hermiteSignedAdd_width from AdaptiveHermiteTapeArithmetic
open private walshPredictorNumeratorScan_succ from AdaptiveWalshPredictorRecurrence

private abbrev PredictorTapeRegisters := (Word × Word) × (Grid.S × Grid.S)
private abbrev PredictorTapeState := Grid.S × PredictorTapeRegisters

private def predictorTapeInit (x : Grid.S) : PredictorTapeState :=
  (x,(([],[true]),((false,[true]),(false,[true]))))

private def predictorTapeTerm (x : Grid.S) (i : Word) (old : Grid.S) : Grid.S :=
  hermiteSignedMul (old,hermiteSignedMul ((true,[false,true]),Grid.plus (x,(true,i))))

private def predictorTapeStep (p : PredictorTapeState × Unit) : PredictorTapeState :=
  let s := p.1
  let i := Bits.add (s.2.1.1,[true])
  let term := predictorTapeTerm s.1 s.2.1.1 s.2.2.1
  (s.1,((i,Carry.times0 (s.2.1.2,i)),
    (term,Grid.plus (hermiteSignedMul ((false,i),s.2.2.2),term))))

private theorem predictorTapeStep_poly : Poly predictorTapeStep := by
  have x : Easy (fun p : PredictorTapeState × Unit => p.1.1) := by fun_prop
  have i : Easy (fun p : PredictorTapeState × Unit => Bits.add (p.1.2.1.1,[true])) := by fun_prop
  have fact : Easy (fun p : PredictorTapeState × Unit => p.1.2.1.2) := by fun_prop
  have oldTerm : Easy (fun p : PredictorTapeState × Unit => p.1.2.2.1) := by fun_prop
  have oldNum : Easy (fun p : PredictorTapeState × Unit => p.1.2.2.2) := by fun_prop
  have delta : Easy (fun p : PredictorTapeState × Unit => Grid.plus (p.1.1,(true,p.1.2.1.1))) := by
    fun_prop
  have negTwo : Easy (fun _ : PredictorTapeState × Unit => ((true,[false,true]) : Grid.S)) := Easy.const _
  have sub := (negTwo.pair delta).poly.compose hermiteSignedMul_poly
  have term := (oldTerm.poly.pair sub).compose hermiteSignedMul_poly
  have denom := (fact.pair i).poly.compose Carry.polyTime
  have signedIndex : Easy (fun p : PredictorTapeState × Unit => (false,Bits.add (p.1.2.1.1,[true]))) :=
    by fun_prop
  have num := (signedIndex.pair oldNum).poly.compose hermiteSignedMul_poly
  have prep := x.poly.pair ((i.poly.pair denom).pair (term.pair num))
  have finish : Easy (fun p : PredictorTapeState =>
      (p.1,(p.2.1,(p.2.2.1,Grid.plus (p.2.2.2,p.2.2.1))))) := by fun_prop
  exact prep.compose finish.poly

private def predictorTapeFund (p : Tally × PredictorTapeState) : PredictorTapeState :=
  p.1.foldl (fun s u => predictorTapeStep (s,u)) p.2

private theorem predictorTapeFund_succ (s : PredictorTapeState) (n : ℕ) :
    predictorTapeFund (tally (n+1),s) = predictorTapeStep (predictorTapeFund (tally n,s),()) := by
  simp [predictorTapeFund, tally, List.replicate_add, List.foldl_append]

private theorem predictorTapeStep_term_width (s : PredictorTapeState) :
    (predictorTapeStep (s,())).2.2.1.2.length ≤ s.2.2.1.2.length + s.1.2.length + s.2.1.1.length + 3 := by
  have add := hermiteSignedAdd_width s.1 (true,s.2.1.1)
  change (Grid.plus (s.1,(true,s.2.1.1))).2.length ≤ s.1.2.length + s.2.1.1.length + 1 at add
  simp only [predictorTapeStep, predictorTapeTerm, hermiteSignedMul_width, List.length_cons,
    List.length_nil]
  omega

private theorem predictorTapeStep_num_width (s : PredictorTapeState) :
    (predictorTapeStep (s,())).2.2.2.2.length ≤ s.2.2.2.2.length +
      (predictorTapeStep (s,())).2.1.1.length + (predictorTapeStep (s,())).2.2.1.2.length + 1 := by
  have h := hermiteSignedAdd_width
    (hermiteSignedMul ((false,Bits.add (s.2.1.1,[true])),s.2.2.2))
    (predictorTapeTerm s.1 s.2.1.1 s.2.2.1)
  simp only [hermiteSignedMul_width] at h
  simpa [predictorTapeStep, Nat.add_comm] using h

private theorem predictorTapeFund_widths (s : PredictorTapeState) (cap n : ℕ)
    (_hcap : 0 < cap) (hx : s.1.2.length ≤ cap) (hi : s.2.1.1.length ≤ cap)
    (hd : s.2.1.2.length ≤ cap) (ht : s.2.2.1.2.length ≤ cap) (ha : s.2.2.2.2.length ≤ cap)
    (hn : n ≤ cap) :
    let t := predictorTapeFund (tally n,s)
    t.1 = s.1 ∧ t.2.1.1.length ≤ cap + 2*n ∧ t.2.1.2.length ≤ cap + (3*cap)*n ∧
      t.2.2.1.2.length ≤ cap + (7*cap)*n ∧
      t.2.2.2.2.length ≤ cap + (4*cap + 7*cap*cap + 1)*n := by
  induction n with
  | zero => simpa [predictorTapeFund, tally] using And.intro (Eq.refl s.1) (And.intro hi (And.intro hd (And.intro ht ha)))
  | succ n ih =>
    obtain ⟨same,index,den,term,num⟩ := ih (by omega)
    let t := predictorTapeFund (tally n,s)
    let next := predictorTapeStep (t,())
    change t.1 = s.1 at same
    change t.2.1.1.length ≤ cap + 2*n at index
    change t.2.1.2.length ≤ cap + (3*cap)*n at den
    change t.2.2.1.2.length ≤ cap + (7*cap)*n at term
    change t.2.2.2.2.length ≤ cap + (4*cap + 7*cap*cap + 1)*n at num
    have index' : next.2.1.1.length ≤ cap + 2*(n+1) := by
      change (Bits.add (t.2.1.1,[true])).length ≤ _
      rw [Bits.add_length]
      simp only [List.length_cons, List.length_nil]
      omega
    have den' : next.2.1.2.length ≤ cap + (3*cap)*(n+1) := by
      change (Carry.times0 (t.2.1.2,next.2.1.1)).length ≤ _
      rw [Carry.tm_length, Nat.mul_succ]
      omega
    have term' : next.2.2.1.2.length ≤ cap + (7*cap)*(n+1) := by
      have step := predictorTapeStep_term_width t
      change next.2.2.1.2.length ≤ t.2.2.1.2.length + t.1.2.length + t.2.1.1.length + 3 at step
      rw [same] at step
      rw [Nat.mul_succ]
      omega
    have termCap : next.2.2.1.2.length ≤ cap + 7*cap*cap := by
      exact term'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (7*cap) hn) cap)
    have num' : next.2.2.2.2.length ≤ cap + (4*cap + 7*cap*cap + 1)*(n+1) := by
      have step := predictorTapeStep_num_width t
      change next.2.2.2.2.length ≤ t.2.2.2.2.length + next.2.1.1.length + next.2.2.1.2.length + 1 at step
      rw [Nat.mul_succ]
      omega
    simp only [predictorTapeFund_succ]
    exact ⟨same,index',den',term',num'⟩

private theorem predictorTapeState_size (s : PredictorTapeState) :
    size s = 2*s.1.2.length + 2*s.2.1.1.length + 2*s.2.1.2.length +
      2*s.2.2.1.2.length + 2*s.2.2.2.2.length + 15 := by
  rw [size_prod s, size_prod s.2, size_prod s.2.1, size_prod s.2.2,
    Grid.sign_area s.1, Grid.sign_area s.2.2.1, Grid.sign_area s.2.2.2, size_word, size_word]
  dsimp only [Grid.dept]
  omega

private theorem predictorTally_eq (ticks : Tally) : ticks = tally ticks.length := by
  induction ticks with
  | nil => rfl
  | cons a ticks ih => cases a; exact congrArg (List.cons ()) ih

set_option maxHeartbeats 350000 in
private theorem predictorTapeFund_poly : Poly predictorTapeFund := by
  apply Poly.fold_left predictorTapeStep_poly 100 3
  intro p ticks hticks
  let cap := size p + 1
  have hs : size p = size p.1 + (2*p.2.1.2.length + 2*p.2.2.1.1.length +
      2*p.2.2.1.2.length + 2*p.2.2.2.1.2.length + 2*p.2.2.2.2.2.length + 16) := by
    rw [size_prod p, predictorTapeState_size p.2]
    omega
  have ht : ticks.length ≤ cap := by
    have ht := hticks.length_le
    have hb := size_tally p.1
    change ticks.length ≤ size p + 1
    omega
  obtain ⟨hx,hi,hd,htm,hn⟩ := predictorTapeFund_widths p.2 cap ticks.length
    (by change 0 < size p + 1; omega)
    (by change p.2.1.2.length ≤ size p + 1; omega)
    (by change p.2.2.1.1.length ≤ size p + 1; omega)
    (by change p.2.2.1.2.length ≤ size p + 1; omega)
    (by change p.2.2.2.1.2.length ≤ size p + 1; omega)
    (by change p.2.2.2.2.2.length ≤ size p + 1; omega) ht
  change size (predictorTapeFund (ticks,p.2)) ≤ _
  let t := predictorTapeFund (tally ticks.length,p.2)
  have hout : predictorTapeFund (ticks,p.2) = t :=
    congrArg (fun q : Tally => predictorTapeFund (q,p.2)) (predictorTally_eq ticks)
  rw [hout]
  change size t ≤ 100*cap^3
  change t.1 = p.2.1 at hx
  change t.2.1.1.length ≤ cap + 2*ticks.length at hi
  change t.2.1.2.length ≤ cap + (3*cap)*ticks.length at hd
  change t.2.2.1.2.length ≤ cap + (7*cap)*ticks.length at htm
  change t.2.2.2.2.length ≤ cap + (4*cap+7*cap*cap+1)*ticks.length at hn
  have hp : 1 ≤ cap := by change 1 ≤ size p + 1; omega
  have hcap2 : cap ≤ cap*cap := Nat.le_mul_of_pos_left cap hp
  have hcap3 : cap*cap ≤ (cap*cap)*cap := Nat.mul_le_mul_right cap hcap2
  have dCap := hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*cap) ht) cap)
  have termCap := htm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (7*cap) ht) cap)
  have nCap := hn.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (4*cap+7*cap*cap+1) ht) cap)
  have hiCap : t.2.1.1.length ≤ 3*cap := by omega
  have hxCap : t.1.2.length ≤ cap := by
    rw [hx]
    change p.2.1.2.length ≤ size p + 1
    omega
  rw [predictorTapeState_size t]
  simp only [pow_succ, pow_zero, one_mul]
  nlinarith only [dCap, termCap, nCap, hiCap, hxCap, hcap2, hcap3, hp]

private theorem predictorTapeTerm_value (x : Grid.S) (i : Word) (prev : Grid.S) :
    Grid.whole (predictorTapeTerm x i prev) = Grid.whole prev * (-2) * (Grid.whole x - value i) := by
  unfold predictorTapeTerm
  rw [hermiteSignedMul_value, hermiteSignedMul_value, Grid.plus_v]
  have c : Grid.whole (true,[false,true]) = -2 := by decide
  rw [c]
  rw [show Grid.whole (true,i) = -(value i : ℤ) by simp [Grid.whole, Grid.tag]]
  ring

private theorem predictorTapeFund_value (x : Grid.S) (n : ℕ) :
    let t := predictorTapeFund (tally n,predictorTapeInit x)
    t.1 = x ∧ value t.2.1.1 = n ∧ value t.2.1.2 = n.factorial ∧
      (Grid.whole t.2.2.1,Grid.whole t.2.2.2) = walshPredictorNumeratorScan (Grid.whole x) n := by
  induction n with
  | zero => simp [predictorTapeFund, tally, predictorTapeInit, Grid.whole, Grid.tag,
      Bits.value, Bits.digit, walshPredictorNumeratorScan]
  | succ n ih =>
    obtain ⟨same,index,den,both⟩ := ih
    let t := predictorTapeFund (tally n,predictorTapeInit x)
    let next := predictorTapeStep (t,())
    have index' : value next.2.1.1 = n+1 := by
      change value (Bits.add (t.2.1.1,[true])) = _
      rw [Bits.add_val, index]
      rfl
    have den' : value next.2.1.2 = (n+1).factorial := by
      change value (Carry.times0 (t.2.1.2,next.2.1.1)) = _
      rw [Carry.tm_value, den, index', Nat.factorial_succ, Nat.mul_comm]
    have ht := congrArg Prod.fst both
    have ha := congrArg Prod.snd both
    have term' : Grid.whole next.2.2.1 =
        (walshPredictorNumeratorStep (Grid.whole x) (walshPredictorNumeratorScan (Grid.whole x) n) n).1 := by
      change Grid.whole (predictorTapeTerm t.1 t.2.1.1 t.2.2.1) = _
      rw [predictorTapeTerm_value, same, index]
      dsimp only at ht ⊢
      rw [ht]
      rfl
    have num' : Grid.whole next.2.2.2 =
        (walshPredictorNumeratorStep (Grid.whole x) (walshPredictorNumeratorScan (Grid.whole x) n) n).2 := by
      change Grid.whole (Grid.plus (hermiteSignedMul ((false,next.2.1.1),t.2.2.2),next.2.2.1)) = _
      rw [Grid.plus_v, hermiteSignedMul_value, term']
      have hidx : Grid.whole (false,next.2.1.1) = (n+1 : ℤ) := by
        simp only [Grid.whole, Grid.tag, Bool.cond_false, one_mul, index', Nat.cast_add, Nat.cast_one]
      rw [hidx]
      dsimp only at ha ⊢
      rw [ha]
      rfl
    simp only [predictorTapeFund_succ]
    rw [walshPredictorNumeratorScan_succ]
    exact ⟨same,index',den',Prod.ext term' num'⟩

abbrev WalshPredictorTapeInput := (Grid.S × Tally) × Bool

/-- From the signed displacement, unary degree and phase, emit the exact
predictor as a signed numerator at denominator `degree!`. -/
def walshPredictorTape (p : WalshPredictorTapeInput) : HermiteFraction :=
  let t := predictorTapeFund (p.1.2,predictorTapeInit p.1.1)
  (bif p.2 then Grid.neg t.2.2.2 else t.2.2.2,t.2.1.2)

theorem walshPredictorTape_poly : Poly walshPredictorTape := by
  have prepare : Easy (fun p : WalshPredictorTapeInput => (p.1.2,predictorTapeInit p.1.1)) := by
    unfold predictorTapeInit
    fun_prop
  have pick : Easy (fun p : PredictorTapeState × Bool => p.2) := Easy.snd
  have num : Easy (fun p : PredictorTapeState × Bool => p.1.2.2.2) := by fun_prop
  have den : Easy (fun p : PredictorTapeState × Bool => p.1.2.1.2) := by fun_prop
  exact ((prepare.poly.compose predictorTapeFund_poly).pair Easy.snd.poly).compose
    ((Grid.easy_bool _ _ _ pick (num.compose Grid.easy_neg) num).pair den).poly

theorem walshPredictorTape_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshPredictorTapeInput) := C*(size p+1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshPredictorTape p)) := by
  obtain ⟨_,⟨e,C,bound⟩,run⟩ := walshPredictorTape_poly
  exact ⟨C,e,BoundedTask.of_time (run.mono bound)⟩

theorem walshPredictorTape_correct (phase : ZMod 2) (count : ℕ) (start : ℤ) (d : ℕ)
    (x : Grid.S) (hx : Grid.whole x = count - start) :
    let out := walshPredictorTape ((x,tally d),phase == 1)
    hermiteFractionValid out ∧ hermiteFractionValue out = (binaryPredictorValue phase count start d : ℚ) := by
  intro out
  obtain ⟨_,_,den,both⟩ := predictorTapeFund_value x d
  let t := predictorTapeFund (tally d,predictorTapeInit x)
  have decoded : Grid.whole t.2.2.2 = (walshPredictorNumeratorScan (Grid.whole x) d).2 :=
    congrArg Prod.snd both
  have sign (y : Grid.S) (b : Bool) : Grid.whole (bif b then Grid.neg y else y) = (-1 : ℤ)^digit b *
      Grid.whole y := by cases b <;> simp [digit, Grid.neg_r]
  have phaseEq (z : ZMod 2) : digit (z == 1) = z.val := by decide +revert
  have num : Grid.whole out.1 = (d.factorial : ℤ)*binaryPredictorValue phase count start d := by
    change Grid.whole (bif phase == 1 then Grid.neg t.2.2.2 else t.2.2.2) = _
    rw [sign, phaseEq, decoded, hx, walshPredictorNumeratorScan_value]
  have outDen : value out.2 = d.factorial := den
  refine ⟨by simpa only [hermiteFractionValid, outDen] using Nat.factorial_pos d, ?_⟩
  rw [hermiteFractionValue, num, outDen, Int.cast_mul, Int.cast_natCast, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast (Nat.factorial_ne_zero d)

#print axioms walshPredictorTape_bounded
#print axioms walshPredictorTape_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
