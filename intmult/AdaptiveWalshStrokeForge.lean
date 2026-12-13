/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeTable
import OAI.Computability.NearSquareRoot.BoundedProgramForget

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space
open private repairScannedCorrection repairScannedCorrection_poly from AdaptiveWalshTapeRepairPredictors
noncomputable section
set_option maxHeartbeats 660000

private theorem rational_poly : Poly walshRationalMulAdd := by
  refine ⟨_,?_,walshRationalMulAdd_bounded.forget⟩
  have h : Dom (@size WalshRationalMulAddInput _) (fun p => size p+1) := (Dom.base _).add (Dom.const _ 1)
  exact (Dom.const _ 1024).mul (h.mul (h.mono (by intro p; simp only [size_prod,size_word,size_bit]; omega)))

theorem tapeCoeff_poly : Poly tapeCoeff := by
  let X := Tally × Bool × HermiteFraction × Word
  have h : Easy (fun p : X => (p.1,p.2.2.1,(false,p.2.2.2),walshZeroRow)) := by fun_prop
  have z := h.poly.compose rational_poly
  exact z.pair (Poly.choose (Easy.snd.fstCompose.poly) (z.compose Grid.easy_neg.poly) z)

abbrev Targets := List (Word × HermiteFraction)
abbrev Key := Targets × Tally × Tally × Word × Tally × Tally
abbrev Column := Word × List HermiteFraction × List HermiteFraction

def sampleColumn {k : ℕ} (j : Check k) : Column :=
  (lifted j,List.ofFn (impulse j),List.ofFn fun _ : Check k => hermiteFractionZero)

def key {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (i : Check k) : Key :=
  let q := (k,List.ofFn (fun j => sign j == 1))
  (generatedWalshRepairPredictors q,(generatedWalshRepairHeader q).1.2,
    tally (walshRepairChecks k),q.2,tally (precision k),tally i.val)

def solveColumn (p : Key × Column) := repairScannedCorrection
  (p.1.1,p.1.2.1,(p.1.2.2.1,walshTapeQuerySign p.1.2.2.2.1),p.2.2)

def forge (r : Bool) (p : Key × Column) :=
  let x := solveColumn p
  let q := Iter.pick hermiteFractionZero ((if r then x.2 else x.1),p.1.2.2.2.2.2)
  tapeCoeff (p.1.2.2.2.2.1,walshCenteringBit p.1.2.2.2.1,q,p.2.1)

theorem forge_poly (r : Bool) : Poly (forge r) := by
  have s : Poly solveColumn := by
    unfold solveColumn
    apply Poly.compose _ repairScannedCorrection_poly
    have h : Poly (fun p : Key × Column => walshTapeQuerySign p.1.2.2.2.1) :=
      (show Easy (fun p : Key × Column => p.1.2.2.2.1) by fun_prop).poly.compose walshTapeQuerySign_poly
    fun_prop
  have h : Poly (fun p : Key × Column => walshCenteringBit p.1.2.2.2.1) :=
    (show Easy (fun p : Key × Column => p.1.2.2.2.1) by fun_prop).poly.compose walshCenteringBit_poly
  have pick := (Iter.facile hermiteFractionZero).poly
  have out : Poly (fun p : Key × Column => if r then (solveColumn p).2 else (solveColumn p).1) := by
    cases r
    · exact s.fstCompose
    · exact s.sndCompose
  unfold forge
  apply Poly.compose _ tapeCoeff_poly
  exact (show Easy (fun p : Key × Column => p.1.2.2.2.2.1) by fun_prop).poly.pair
    (h.pair ((((out.pair (show Easy (fun p : Key × Column => p.1.2.2.2.2.2) by fun_prop).poly).compose pick)).pair
      (show Easy (fun p : Key × Column => p.2.1) by fun_prop).poly))

theorem forge_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (r : Bool) (i j : Check k) :
    forge r (key sign i,sampleColumn j) = coeff sign r i j := by
  have h : solveColumn (key sign i,sampleColumn j) = response sign j := rfl
  simp only [forge,h]
  simp only [Iter.pick,key,sampleColumn,tally_length,List.headD_eq_head?_getD,List.head?_drop,
    coeff,weight,List.getD_eq_getElem?_getD]

theorem forge_row_poly (r : Bool) : Poly (polyPush (forge r)) := Poly.push default default (forge_poly r)

theorem forge_row {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (r : Bool) (i : Check k) :
    polyPush (forge r) (key sign i,List.ofFn (sampleColumn (k := k))) = List.ofFn (coeff sign r i) := by
  simp only [polyPush,List.map_ofFn,Function.comp_def,forge_eq]

#print axioms forge_row_poly
#print axioms forge_row
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
