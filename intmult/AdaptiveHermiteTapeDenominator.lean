/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeArithmetic
import AdaptiveHermiteIntegerBasis

/-! A common signed denominator per Lagrange row. The tape command consumes
one pivot word and the selected peer words, and multiplies the differences. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space

open private hermiteSignedMul_width from AdaptiveHermiteTapeArithmetic

private def hermiteNodeDifference (p : Word × Word) : Grid.S :=
  Grid.plus ((false,p.1),(true,p.2))

private theorem hermiteNodeDifference_poly : Poly hermiteNodeDifference := by
  exact (show Easy (fun p : Word × Word => ((false,p.1),(true,p.2))) by fun_prop).poly.compose
    Grid.easy_plus.poly

private theorem hermiteNodeDifference_value (a b : Word) :
    Grid.whole (hermiteNodeDifference (a,b)) = (Bits.value a : ℤ) - (Bits.value b : ℤ) := by
  rw [hermiteNodeDifference, Grid.plus_v]
  simp [Grid.whole, Grid.tag, sub_eq_add_neg]

private theorem hermiteSignedProduct_widths (xs : List Grid.S) (a : Grid.S) :
    (xs.foldl (fun x y => hermiteSignedMul (x,y)) a).2.length ≤ a.2.length + size xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, size_cons]
    have ht := ih (hermiteSignedMul (a,x))
    rw [hermiteSignedMul_width] at ht
    have hs := Grid.sign_area x
    change size x = 2 * x.2.length + 3 at hs
    omega

private theorem hermiteSignedProduct_value (xs : List Grid.S) (a : Grid.S) :
    Grid.whole (xs.foldl (fun x y => hermiteSignedMul (x,y)) a) =
      Grid.whole a * (xs.map Grid.whole).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, hermiteSignedMul_value, List.map_cons,
      List.prod_cons, mul_assoc]

private theorem hermiteSignedProduct_poly :
    Poly (fun p : List Grid.S × Grid.S => p.1.foldl (fun x y => hermiteSignedMul (x,y)) p.2) := by
  apply Poly.fold_left hermiteSignedMul_poly 2 1
  intro s xs hp
  obtain ⟨tail, htail⟩ := hp
  have hlist := size_append_right xs tail
  rw [htail] at hlist
  have ht := size_pos tail
  have hwidth := hermiteSignedProduct_widths xs s.2
  rw [Grid.sign_area, pow_one, size_prod, Grid.sign_area]
  unfold Grid.dept
  omega

def hermiteTapeDenominator (p : Word × List Word) : Grid.S :=
  (polyPush hermiteNodeDifference p).foldl (fun x y => hermiteSignedMul (x,y)) (false,[true])

theorem hermiteTapeDenominator_poly : Poly hermiteTapeDenominator :=
  ((Poly.push [] [] hermiteNodeDifference_poly).pair ((Easy.const (false,[true])).poly)).compose
    hermiteSignedProduct_poly

theorem hermiteTapeDenominator_correct {j : ℕ} (nodes : Fin j → Word) (i : Fin j) :
    let peers := (List.finRange j).filter (fun h => h != i)
    Grid.whole (hermiteTapeDenominator (nodes i, peers.map nodes)) =
      hermiteBasisDenominator (fun h => (Bits.value (nodes h) : ℤ)) i := by
  dsimp only
  let peers := (List.finRange j).filter (fun h => h != i)
  have hs : peers.toFinset = Finset.univ.erase i := by
    ext h
    simp [peers]
  have hnodup : peers.Nodup := (List.nodup_finRange j).filter _
  have hinit : Grid.whole (false,[true]) = 1 := by
    simp [Grid.whole, Grid.tag, Bits.value]
  change Grid.whole (hermiteTapeDenominator (nodes i, peers.map nodes)) = _
  rw [hermiteTapeDenominator, hermiteSignedProduct_value, hinit, one_mul,
    hermiteBasisDenominator, ← hs, List.prod_toFinset _ hnodup]
  simp only [polyPush, List.map_map, Function.comp_def, hermiteNodeDifference_value]

theorem hermiteTapeDenominator_bounded :
    ∃ C e : ℕ,
      let budget (p : Word × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (hermiteTapeDenominator p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := hermiteTapeDenominator_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

private def hermiteWeightEntry (p : Grid.S × Grid.S) : HermiteFraction :=
  ((p.1.1 ^^ p.2.1,p.2.2),p.1.2)

private theorem hermiteWeightEntry_easy : Easy hermiteWeightEntry := by
  have signs : Easy (fun p : Grid.S × Grid.S => (p.1.1,p.2.1)) := by fun_prop
  have numerator : Easy (fun p : Grid.S × Grid.S => p.2.2) := by fun_prop
  have denominator : Easy (fun p : Grid.S × Grid.S => p.1.2) := by fun_prop
  exact ((signs.compose (Easy.finite (fun p : Bool × Bool => p.1 ^^ p.2))).pair numerator).pair denominator

private theorem hermiteWeightEntry_correct (d c : Grid.S) (hd : Grid.whole d ≠ 0) :
    hermiteFractionValid (hermiteWeightEntry (d,c)) ∧
      hermiteFractionValue (hermiteWeightEntry (d,c)) = (Grid.whole c : ℚ) / (Grid.whole d : ℚ) := by
  constructor
  · change 0 < Bits.value d.2
    exact Nat.pos_of_ne_zero fun h => hd (by simp [Grid.whole, h])
  · rcases d with ⟨u,z⟩
    rcases c with ⟨v,w⟩
    cases u <;> cases v <;> simp [hermiteWeightEntry, hermiteFractionValue, Grid.whole, Grid.tag,
      div_neg, neg_div]

/-- Attach the common denominator to the signed integer coefficients of one row. -/
def hermiteTapeWeightRow (p : Grid.S × List Grid.S) : List HermiteFraction :=
  polyPush hermiteWeightEntry p

theorem hermiteTapeWeightRow_poly : Poly hermiteTapeWeightRow :=
  Poly.push (false,[]) (false,[]) hermiteWeightEntry_easy.poly

theorem hermiteTapeWeightRow_correct (d : Grid.S) (cs : List Grid.S) (hd : Grid.whole d ≠ 0) :
    (∀ q ∈ hermiteTapeWeightRow (d,cs), hermiteFractionValid q) ∧
      (hermiteTapeWeightRow (d,cs)).map hermiteFractionValue =
        cs.map (fun c => (Grid.whole c : ℚ) / (Grid.whole d : ℚ)) := by
  constructor
  · intro q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact (hermiteWeightEntry_correct d c hd).1
  · simp only [hermiteTapeWeightRow, polyPush, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro c _
    exact (hermiteWeightEntry_correct d c hd).2

#print axioms hermiteTapeWeightRow_correct
#print axioms hermiteTapeWeightRow_poly
#print axioms hermiteTapeDenominator_correct
#print axioms hermiteTapeDenominator_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
