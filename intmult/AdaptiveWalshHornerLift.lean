/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSignedHorner
import AdaptiveWalshSignedLiftFold

/-! Exact Horner readback for the actual solved Walsh degree grid. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

noncomputable def walshLiftDegreeWords {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) : List Grid.S :=
  List.ofFn fun i : Fin (walshRepairChecks k) =>
    let v := walshInverseSolvedDegree part second hw parent width x sign i n
    if coord then Grid.pull (Dusk.mark v).1 else Grid.pull (Dusk.mark v).2

theorem walshSignedPolynomial_ofFn {N : ℕ} (c : Fin N → Grid.S) (node : Grid.S) :
    walshSignedPolynomial (List.ofFn c) node =
      ∑ i : Fin N, (Grid.whole node : ℤ)^i.val * Grid.whole (c i) := by
  induction N with
  | zero => simp [walshSignedPolynomial]
  | succ N ih =>
      rw [List.ofFn_succ]
      simp only [walshSignedPolynomial]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero]
      rw [ih (fun i => c i.succ)]
      simp only [Fin.val_succ, pow_succ, one_mul]
      rw [Finset.mul_sum]
      apply congrArg (fun z : ℤ => Grid.whole (c 0)+z)
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem walshLiftHorner_degree_readback {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k)) :
    Grid.whole (walshSignedHorner
      (walshLiftDegreeWords part second coord hw parent width x sign n).reverse
      (false, Bits.phrase (Nat.clog 2 (walshShiftCount k)) j.val)) =
      ∑ i : Fin (walshRepairChecks k), (j.val : ℤ)^i.val *
        walshLiftSignedContent coord
          (walshInverseSolvedDegree part second hw parent width x sign i n) := by
  rw [walshSignedHorner_value, List.reverse_reverse, walshLiftDegreeWords, walshSignedPolynomial_ofFn]
  have hj : j.val < 2 ^ Nat.clog 2 (walshShiftCount k) := j.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have hn : Grid.whole (false, Bits.phrase (Nat.clog 2 (walshShiftCount k)) j.val) = (j.val : ℤ) := by
    simp [Grid.whole, Grid.tag, Bits.value_phrase hj]
  rw [hn]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℤ => (j.val : ℤ)^i.val*z)
  have hp := Grid.pullG (walshInverseSolvedDegree part second hw parent width x sign i n)
  cases coord with
  | false => exact congrArg (fun z => z.im) hp
  | true => exact congrArg (fun z => z.re) hp

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- Ascending degree words, ordinal word, and compensation word. -/
def walshScaledHorner (p : List Grid.S × (Grid.S × Grid.S)) : Grid.S :=
  hermiteSignedMul (walshSignedHorner p.1.reverse p.2.1, p.2.2)

theorem walshScaledHorner_poly : Poly walshScaledHorner := by
  have prep : Easy (fun p : List Grid.S × (Grid.S × Grid.S) => (p.1.reverse,p.2.1)) := by fun_prop
  have h := prep.poly.compose walshSignedHorner_poly
  exact (h.pair (by fun_prop : Poly (fun p : List Grid.S × (Grid.S × Grid.S) => p.2.2))).compose hermiteSignedMul_poly

theorem walshScaledHorner_bounded :
    ∃ C e : ℕ,
      let budget (p : List Grid.S × (Grid.S × Grid.S)) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshScaledHorner p)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshScaledHorner_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

theorem walshScaledHorner_readback {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k))
    (scale : Grid.S) (hs : Grid.whole scale = (2:ℤ)^(9*k)) :
    Grid.whole (walshScaledHorner
      (walshLiftDegreeWords part second coord hw parent width x sign n,
        ((false, Bits.phrase (Nat.clog 2 (walshShiftCount k)) j.val),scale))) =
    walshSpatialLiftNumerator part second coord hw parent width x sign n j := by
  unfold walshScaledHorner
  rw [hermiteSignedMul_value, walshLiftHorner_degree_readback, hs]
  unfold walshSpatialLiftNumerator
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

open OAI.Computability.IntegerMultiplication.Bits

/-- Input consists of the reached degree marks, a little-endian ordinal,
and the live unary compensation exponent. -/
def walshMarkedHorner (coord : Bool) (p : List Dusk.Pair × (Word × Tally)) : Grid.S :=
  walshScaledHorner (p.1.map (fun x => Grid.pull (if coord then x.1 else x.2)),
    ((false,p.2.1),(false,walshLiveSampleDenominator p.2.2)))

theorem walshMarkedHorner_poly (coord : Bool) : Poly (walshMarkedHorner coord) := by
  have select : Easy (fun x : Dusk.Pair => Grid.pull (if coord then x.1 else x.2)) := by
    cases coord
    · exact Easy.snd.compose Grid.facile_pull
    · exact Easy.fst.compose Grid.facile_pull
  have words : Poly (fun p : List Dusk.Pair × (Word × Tally) =>
      p.1.map (fun x => Grid.pull (if coord then x.1 else x.2))) :=
    Easy.fst.poly.compose (Poly.maps _ select.poly)
  have scale : Easy (fun p : List Dusk.Pair × (Word × Tally) =>
      ((false,p.2.1),(false,walshLiveSampleDenominator p.2.2))) := by
    have den := walshLiveSampleDenominator_easy
    fun_prop
  exact (words.pair scale.poly).compose walshScaledHorner_poly

theorem walshMarkedHorner_bounded (coord : Bool) :
    ∃ C e : ℕ,
      let budget (p : List Dusk.Pair × (Word × Tally)) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshMarkedHorner coord p)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshMarkedHorner_poly coord
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

theorem walshMarkedHorner_readback {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k)) :
    (Grid.whole (walshMarkedHorner coord
      (List.ofFn (fun i : Fin (walshRepairChecks k) => Dusk.mark
        (walshInverseSolvedDegree part second hw parent width x sign i n)),
        (Bits.phrase (Nat.clog 2 (walshShiftCount k)) j.val, tally (9*k)))) : ℚ) /
      2^(fractionBits k) = walshSpatialLiftRat part second coord hw parent width x sign n j := by
  have hs : Grid.whole (false,walshLiveSampleDenominator (tally (9*k))) = (2:ℤ)^(9*k) := by
    simp [Grid.whole, Grid.tag, walshLiveSampleDenominator_value, tally_length]
  have hm : (List.ofFn (fun i : Fin (walshRepairChecks k) => Dusk.mark
      (walshInverseSolvedDegree part second hw parent width x sign i n))).map
      (fun x => Grid.pull (if coord then x.1 else x.2)) =
        walshLiftDegreeWords part second coord hw parent width x sign n := by
    rw [List.map_ofFn]
    unfold walshLiftDegreeWords
    cases coord <;> rfl
  unfold walshMarkedHorner
  dsimp only
  rw [hm, walshScaledHorner_readback part second coord hw parent width x sign n j _ hs]
  exact walshSpatialLiftNumerator_readback part second coord hw parent width x sign n j

#print axioms walshMarkedHorner_readback
#print axioms walshMarkedHorner_bounded
#print axioms walshScaledHorner_bounded
#print axioms walshScaledHorner_readback
#print axioms walshLiftHorner_degree_readback

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
