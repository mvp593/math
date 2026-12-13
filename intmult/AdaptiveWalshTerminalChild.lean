/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshOpenPiece
import OAI.Computability.NearSquareRoot.PhysicalWalshBase

/-! The terminal child runs three packed MAC scans on four records: butterflies
on the low and high bits, then multiplication by one half. Each scan's gather
reads its operands from the current tape bank. -/
namespace AdaptiveTape.WalshTerminalChild

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

private def takeRow (j : Fin 4) (bank : List Dusk.Pair) : Dusk.Pair :=
  Iter.pick ([], []) (bank, tally j.val)

@[fun_prop] private theorem takeRow_easy (j : Fin 4) : Easy (takeRow j) := by
  unfold takeRow
  exact (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

private def packed (q : Fin 4 → HermiteFraction) (a b : Fin 4 → Fin 4)
    (bank : List Dusk.Pair) : List WalshPackedMulAddInput :=
  List.ofFn fun r => (q r, takeRow (a r) bank, takeRow (b r) bank)

private theorem packed_easy (q : Fin 4 → HermiteFraction) (a b : Fin 4 → Fin 4) :
    Easy (packed q a b) := by
  change Easy (fun bank => [(q 0, takeRow (a 0) bank, takeRow (b 0) bank),
    (q 1, takeRow (a 1) bank, takeRow (b 1) bank),
    (q 2, takeRow (a 2) bank, takeRow (b 2) bank),
    (q 3, takeRow (a 3) bank, takeRow (b 3) bank)])
  fun_prop

private abbrev gatherTime {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4)) (i : I) :=
  size (walshPieceProgBank (x i))

private theorem gather {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4))
    (q : Fin 4 → HermiteFraction) (a b : Fin 4 → Fin 4) :
    BoundedTask (gatherTime x) (fun i => gatherTime x i + gatherTime x i)
      (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (List.ofFn fun r => (q r, Dusk.mark (x i (a r)), Dusk.mark (x i (b r))))) := by
  refine (BoundedTask.of_time ((packed_easy q a b).on (fun i => walshPieceProgBank (x i)))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  unfold packed takeRow walshPieceProgBank
  simp only [Iter.entry]

private def plus : HermiteFraction := ((false, [true]), [true])
private def minus : HermiteFraction := ((true, [true]), [true])
private def minusHalf : HermiteFraction := ((true, [true]), [false, true])
private def loQ (j : Fin 4) := if j.val % 2 = 0 then plus else minus
private def loSrc (j : Fin 4) : Fin 4 := ⟨2 * (j.val / 2) + 1, by omega⟩
private def loAcc (j : Fin 4) : Fin 4 := ⟨2 * (j.val / 2), by omega⟩
private def hiQ (j : Fin 4) := if j.val < 2 then plus else minus
private def hiSrc (j : Fin 4) : Fin 4 := ⟨j.val % 2 + 2, by omega⟩
private def hiAcc (j : Fin 4) : Fin 4 := ⟨j.val % 2, by omega⟩
private def halfQ (_ : Fin 4) := minusHalf

private def step {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4))
    (q : Fin 4 → HermiteFraction) (a b : Fin 4 → Fin 4)
    (valid : ∀ j, hermiteFractionValid (q j))
    (width : ∀ j, (q j).1.2.length + (q j).2.length + 1 ≤ 4) :=
  WalshPieceProg.mac (fun _ : I => 4) (fun _ => q) (fun _ => a) (fun _ => b)
    (fun _ => valid) (fun _ => width) (gather x q a b)

private theorem loValid : ∀ j, hermiteFractionValid (loQ j) := by unfold hermiteFractionValid; decide
private theorem hiValid : ∀ j, hermiteFractionValid (hiQ j) := by unfold hermiteFractionValid; decide
private theorem halfValid : ∀ j, hermiteFractionValid (halfQ j) := by unfold hermiteFractionValid; decide

/-- The entire base program, with the final bank inferred from the same scan
instructions as the compiler. -/
def base {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4)) :=
  let p := step x loQ loSrc loAcc loValid (by decide)
  let q := step _ hiQ hiSrc hiAcc hiValid (by decide)
  let r := step _ halfQ id id halfValid (by decide)
  p.seq (q.seq r)

/-- A level-one caller making one lexical call to the terminal. -/
noncomputable def called {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4)) :=
  WalshOpenPiece.child (l := 1) (d := 0) (by decide) (.basic (base x))

theorem called_calls {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4)) :
    (called x).calls = [(1, 0)] := rfl


private theorem row (a b : Fin 4) : KernelPass.pairEntry (PhysicalWalshBase.bits a)
      (PhysicalWalshBase.bits b) = if (a.val % 2 * (b.val % 2) + a.val / 2 * (b.val / 2)) % 2 = 0
        then (1/2 : ℚ) else -1/2 := by
          fin_cases a <;> fin_cases b <;>
            norm_num [KernelPass.pairEntry, show -(1 / 2 : ℚ) = -1 / 2 by ring] <;> decide

/-- The exact operator of the three recorded stages is the normalized two-bit
Walsh matrix in the upstream physical ordering. Rounded intermediate banks
are not identified with the upstream one-round implementation. -/
theorem exact_rows {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4))
    (i : I) (v : EuclideanSpace ℂ (Fin 4)) (r : Fin 4) :
    exactInterval (fun j => walshArrayOperator (((called x).segment i).2 j)) 0 3 v r =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits r)
        (PhysicalWalshBase.bits j) : ℂ) * v j := by
  simp only [exactInterval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    walshArrayOperator_apply, called, WalshOpenPiece.segment, base, WalshPieceProg.segment,
    step, concatPlan, walshArrayMulAddPlan, WalshArrayEntry.eval]
  rw [Fin.sum_univ_four]
  simp only [row]
  fin_cases r <;>
    norm_num [walshArrayMulAddPlan, id, loQ, hiQ, halfQ, loSrc, loAcc, hiSrc, hiAcc, plus, minus, minusHalf,
      hermiteFractionValue, Grid.whole, Grid.tag, Bits.value] <;> ring


/-- The entire child is contracting, although its intermediate butterflies
need not be. -/
theorem contraction {I : Type} {k : I → ℕ} (x : WalshPieceState k (fun _ => 4)) (i : I) :
    ‖exactInterval (fun j => walshArrayOperator (((called x).segment i).2 j)) 0 ((called x).segment i).1‖ ≤ 1 := by
  change ‖exactInterval (fun j => walshArrayOperator (((called x).segment i).2 j)) 0 3‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg v)
  simp only [EuclideanSpace.norm_sq_eq, exact_rows, Fin.sum_univ_four, row]
  norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring_nf
  exact le_rfl

#print axioms contraction
#print axioms called
#print axioms called_calls
#print axioms exact_rows

end AdaptiveTape.WalshTerminalChild
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
