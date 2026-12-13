/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowEntry
import AdaptiveNativeRowPhase
import AdaptiveNativeRowTab

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice NativeSite NativeLarge NativeFieldZmod Polynomial
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p b : ℕ} [Fact p.Prime]

def spanT (b : Tally) := addTally (addTally (b,b),tally 1)

theorem spanT_poly : Poly spanT :=
  (((by fun_prop : Poly (fun b : Tally => (b,b))).compose addTally_poly).pair
    (by fun_prop : Poly (fun _ : Tally => tally 1))).compose addTally_poly

theorem spanT_tally (b : ℕ) : spanT (tally b) = tally (2*b+1) := by
  rw [spanT,addTally_tally,addTally_tally,two_mul]

/-- The only external row is the cyclotomic divisor. All matrix coefficients
and the three ranges are generated, not inputs to the tape. -/
def tensorT (q : Tally × Tally × Row) : List (List (List Word)) :=
  let d := phaseTally (q.1,q.2.1)
  tabulate3T entryT ((spanT q.2.1,q.1,q.2.2),q.2.1,d,d)

theorem tensorT_poly : Poly tensorT := by
  have hd := (by fun_prop : Poly (fun q : Tally × Tally × Row => (q.1,q.2.1))).compose phaseTally_poly
  have hb : Poly (fun q : Tally × Tally × Row => q.2.1) := by fun_prop
  have hc := (hb.compose spanT_poly).pair (by fun_prop : Poly (fun q : Tally × Tally × Row => (q.1,q.2.2)))
  exact (hc.pair (hb.pair (hd.pair hd))).compose (tabulate3T_poly entryT_poly)

def tensor (p b : ℕ) [Fact p.Prime] (hb : 0 < b) :=
  List.ofFn (fun i : Fin b => List.ofFn (fun j : Fin (phaseRadixAt p b) =>
    List.ofFn (fun k : Fin (phaseRadixAt p b) =>
      zmodWord (phaseMatrix (p := p) (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k))))

theorem tensorT_correct (hb : 0 < b) :
    tensorT (tally p,tally b,enc (2*b+1) (cyclotomic (strippedRadix p b) (ZMod p))) =
      tensor p b hb := by
  simp only [tensorT,phaseTally_tally (Fact.out : p.Prime) hb,spanT_tally,tabulate3T_tally,tensor]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  exact entryT_correct hb i j k

#print axioms tensorT_poly
#print axioms tensorT_correct
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
