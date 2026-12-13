/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeGeneratedRow
import OAI.Computability.NearSquareRoot.BoundedProduct

/-! Select the exceptional Walsh rows at the current spectral sign word. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot OAI.LinearAlgebra.FiniteFourier

open private xorPrefix xorPrefix_get xorPrefix_length from AdaptiveWalshTapeRemainder

private def countTrueTally (w : Word) : Tally := (w.filter id).map (fun _ => ())

private theorem countTrueTally_poly : Poly countTrueTally := by
  have filter : Poly (List.filter (id : Bool → Bool)) := Poly.filter _ (by fun_prop)
  have mark : Easy (fun l : Word => l.map (fun _ => ())) := by fun_prop
  exact filter.compose mark.poly

/-- The unary count of differing entries in two sign words of the same width. -/
def tapeShiftedCount (p : Word × Word) : Tally := countTrueTally (binaryWordFieldAdd p)

theorem tapeShiftedCount_poly : Poly tapeShiftedCount :=
  binaryWordFieldAdd_easy.poly.compose countTrueTally_poly

private theorem ofFn_true_count {m : ℕ} (f : Fin m → Bool) :
    ((List.ofFn f).filter id).length = ∑ j, Bits.digit (f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases hf : f 0 <;> simp [ih, Bits.digit, Nat.add_comm]

private theorem xor_sign_digit (x y : ZMod 2) : Bits.digit ((x == 1) ^^ (y == 1)) = (x + y).val := by
  decide +revert

private theorem alignedXor_signs {m : ℕ} (x y : Fin m → ZMod 2) :
    binaryWordFieldAdd (List.ofFn (fun j => x j == 1),List.ofFn (fun j => y j == 1)) =
      List.ofFn (fun j => (x j == 1) ^^ (y j == 1)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < m := by simpa using hj
    have hx : i < (List.ofFn (fun j => x j == 1)).length := by simpa
    have hy : i < (List.ofFn (fun j => y j == 1)).length := by simpa
    have e := xorPrefix_get (List.ofFn (fun j => x j == 1)) (List.ofFn (fun j => y j == 1)) i hx
    rw [List.getElem?_eq_getElem hy, Option.getD_some] at e
    simpa only [binaryWordFieldAdd, List.getElem_ofFn] using e

theorem tapeShiftedCount_correct {m : ℕ} (x y : Fin m → ZMod 2) :
    (tapeShiftedCount (List.ofFn (fun j => x j == 1),List.ofFn (fun j => y j == 1))).length =
      shiftedCount x y := by
  unfold tapeShiftedCount countTrueTally
  rw [alignedXor_signs, List.length_map, ofFn_true_count]
  simp only [xor_sign_digit, shiftedCount]

private def tallyStrictLt (p : Tally × Tally) : Bool :=
  !(cutLists p).2.isEmpty

private theorem tallyStrictLt_easy : Easy tallyStrictLt := by
  have cut : Easy (cutLists (X := Unit)) := easy_cut Easy.identity
  have pick : Easy (fun p : Tally × Tally => Iter.pick false (p.2.map (fun _ => true), ([] : Tally))) := by
    have pack : Easy (fun p : Tally × Tally => (p.2.map (fun _ => true), ([] : Tally))) := by fun_prop
    exact pack.compose (Iter.facile false)
  have eq : (fun p => Iter.pick false ((cutLists p).2.map (fun _ => true), ([] : Tally))) = tallyStrictLt := by
    funext p
    unfold tallyStrictLt
    cases (cutLists p).2 <;> rfl
  rw [← eq]
  exact cut.compose pick

@[simp] private theorem tallyStrictLt_eq (x y : Tally) :
    tallyStrictLt (x,y) = decide (x.length < y.length) := by
  by_cases h : x.length < y.length
  · have hd : y.drop x.length ≠ [] := fun he => (Nat.not_le_of_lt h) (List.drop_eq_nil_iff.mp he)
    simp [tallyStrictLt, cutLists, h, List.isEmpty_eq_false_iff.mpr hd]
  · simp [tallyStrictLt, cutLists, h, List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

/-- Compare both sides of the doubled centered count against the window.
The input contains the unary threshold, row width and shifted count. -/
private def outsideDoubledWindow (p : (Tally × Tally) × Tally) : Bool :=
  let twoCount := p.2 ++ p.2
  tallyStrictLt (p.1.2 ++ p.1.1,twoCount) || tallyStrictLt (twoCount ++ p.1.1,p.1.2)

private theorem outsideDoubledWindow_easy : Easy outsideDoubledWindow := by
  have left : Easy (fun p : (Tally × Tally) × Tally => (p.1.2 ++ p.1.1,p.2 ++ p.2)) := by fun_prop
  have right : Easy (fun p : (Tally × Tally) × Tally => ((p.2 ++ p.2) ++ p.1.1,p.1.2)) := by fun_prop
  have any : Easy (fun p : Bool × Bool => p.1 || p.2) := Easy.finite _
  exact ((left.compose tallyStrictLt_easy).pair (right.compose tallyStrictLt_easy)).compose any

private theorem outsideDoubledWindow_eq (threshold width count : Tally) :
    outsideDoubledWindow ((threshold,width),count) =
      decide (threshold.length < (2 * (count.length : ℤ) - width.length).natAbs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [outsideDoubledWindow, tallyStrictLt_eq, List.length_append, Bool.or_eq_true,
    decide_eq_true_eq]
  omega

/-- Flag one generated shift for repair against the supplied spectral sign
word. The width comes from the sign word and the threshold is unary. -/
def walshTapeExceptional (p : Tally × (Word × Word)) : Bool :=
  outsideDoubledWindow ((p.1,ruler p.2.1),tapeShiftedCount p.2)

theorem walshTapeExceptional_poly : Poly walshTapeExceptional := by
  have header : Easy (fun p : Tally × (Word × Word) => (p.1,ruler p.2.1)) := by fun_prop
  have count : Poly (fun p : Tally × (Word × Word) => tapeShiftedCount p.2) :=
    Easy.snd.poly.compose tapeShiftedCount_poly
  exact (header.poly.pair count).compose outsideDoubledWindow_easy.poly

theorem walshTapeExceptional_correct {m : ℕ} (threshold : ℕ) (sign shift : Fin m → ZMod 2) :
    walshTapeExceptional (tally threshold,
      (List.ofFn (fun j => sign j == 1),List.ofFn (fun j => shift j == 1))) =
      decide (threshold < (2 * (shiftedCount sign shift : ℤ) - m).natAbs) := by
  rw [walshTapeExceptional, outsideDoubledWindow_eq, tapeShiftedCount_correct]
  simp [ruler_length]

def generatedWalshExceptional (i : PackedWalshShiftIndex) (sign : Word) : Bool :=
  walshTapeExceptional (tally (4 * walshWindowRadius i.1),(sign,generatedWalshShiftRow i))

/-- The packed row goes through field generation and the count comparison
on the same machine, while the current spectral sign word stays on tape. -/
theorem generatedWalshExceptional_bounded :
    ∃ C e : ℕ,
      let payload (p : PackedWalshShiftIndex × Word) := (tally (4 * walshWindowRadius p.1.1),p.2)
      let input (p : PackedWalshShiftIndex × Word) := (packedWalshShiftHeader p.1,payload p)
      let budget (p : PackedWalshShiftIndex × Word) := C * (walshQueryCount p.1.1 + size (payload p) + 1) ^ e
      BoundedTask budget budget (fun p => send (input p)) (fun p => send (generatedWalshExceptional p.1 p.2)) := by
  let payload (p : PackedWalshShiftIndex × Word) := (tally (4 * walshWindowRadius p.1.1),p.2)
  let middle (p : PackedWalshShiftIndex × Word) := (generatedWalshShiftRow p.1,payload p)
  let m (p : PackedWalshShiftIndex × Word) := walshQueryCount p.1.1 + size (payload p)
  have prep : Easy (fun p : Word × (Tally × Word) => (p.2.1,(p.2.2,p.1))) := by fun_prop
  obtain ⟨t, ht, test⟩ := prep.poly.compose walshTapeExceptional_poly
  obtain ⟨B, d, gen⟩ := generatedWalshShiftRow_queryBudget
  let charge (p : PackedWalshShiftIndex × Word) := B * (walshQueryCount p.1.1 + 1) ^ d
  have first := (gen.on (fun p : PackedWalshShiftIndex × Word => p.1)).left (fun p => send (payload p))
  have second := BoundedTask.of_time (test.on middle)
  have firstDom : Dom m charge := by
    refine ⟨d, B, fun p => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)⟩
    exact Nat.add_le_add_right (Nat.le_add_right ..) _
  have length (i : PackedWalshShiftIndex) : (generatedWalshShiftRow i).length = walshQueryCount i.1 := by
    have hg := (walshShiftModulus_spec i.1).2.2
    have hp : 0 < (walshShiftModulus i.1).natDegree := by
      rw [hg, walshShiftDegree, walshQueryCount_clog]
      omega
    have hm : walshQueryCount i.1 ≤ 2 ^ (walshShiftModulus i.1).natDegree := by
      rw [hg]
      exact Nat.le_pow_clog (by decide) _
    have hr : walshShiftCount i.1 = (2 ^ (walshShiftModulus i.1).natDegree) ^ walshShiftMoment i.1 := by
      rw [hg, walshShiftCount]
    rw [generatedWalshShiftRow_correct i hp hm hr, List.length_ofFn]
  have midDom : Dom m (fun p => size (middle p)) := by
    refine ⟨1, 2, fun p => ?_⟩
    simp only [middle, m, size_prod, size_word, length, pow_one]
    omega
  have secondDom := (ht.map middle).sub midDom
  have spaceDom : Dom m (fun p => charge p + size (payload p)) :=
    firstDom.add ((Dom.base _).mono (fun _ => Nat.le_add_left ..))
  obtain ⟨e, C, bound⟩ := (firstDom.add secondDom).add (spaceDom.add (midDom.add secondDom))
  refine ⟨C, e, ?_⟩
  have combined := first.compose second
  refine (combined.mono (fun p => ?_) (fun p => ?_)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact (Nat.le_add_right ..).trans (bound p)
  · apply (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    exact (Nat.le_add_left ..).trans (bound p)

theorem generatedWalshExceptional_correct (i : PackedWalshShiftIndex)
    (sign : Fin (walshQueryCount i.1) → ZMod 2) :
    let k := i.1
    let g := walshShiftModulus k
    let hg : g.Monic := (walshShiftModulus_spec k).1
    letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
    letI := shiftFieldFintype hg
    ∀ (hp : 0 < g.natDegree) (hm : walshQueryCount k ≤ 2 ^ g.natDegree)
      (hr : walshShiftCount k = (2 ^ g.natDegree) ^ walshShiftMoment k),
      generatedWalshExceptional i (List.ofFn (fun j => sign j == 1)) =
        decide (i.2 ∈ walshExceptionalRows k (shiftFieldProject hg ⟨0,hp⟩) (shiftFieldNodes hg hm)
          ((finCongr hr).trans (shiftFieldRowOrder hg (walshShiftMoment k))) sign) := by
  intro k g hg hp hm hr
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  let _ := shiftFieldFintype hg
  rw [generatedWalshExceptional, generatedWalshShiftRow_correct i hp hm hr, walshTapeExceptional_correct]
  simp [walshExceptionalRows] <;> rfl

end AdaptiveTape

#print axioms AdaptiveTape.tapeShiftedCount_correct
#print axioms AdaptiveTape.walshTapeExceptional_poly
#print axioms AdaptiveTape.walshTapeExceptional_correct
#print axioms AdaptiveTape.generatedWalshExceptional_bounded
#print axioms AdaptiveTape.generatedWalshExceptional_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
