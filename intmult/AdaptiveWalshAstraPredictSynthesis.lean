/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictBank

/-! The predictor compiler uses only numeric dimensions and a permutation
of physical role numbers. It computes every other component, including
both ranks, both sides of the free incidence matrix, the ordered free
rectangle enumeration and the unrolled repeated request sequence. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier VisitSplice WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 900000

abbrev Numbers := (Tally × Charged) × (Tally × Digits.Chart) × Tally × Tally × Tally

def numbers (k : ℕ) : Numbers :=
  ((tally (walshWindowDegree k),chargedSeed k),
   (tally (labelWidth k),Digits.chart (2 * walshHalfLabels k) (walshAlphabetExponent k)),
   tally ((walshAlphabetExponent k + 1) ^ (2 * walshHalfLabels k)),
   tally (2 * walshHalfLabels k),tally (walshAlphabetExponent k + 1))

def frames (x : Numbers) := Tests.candidates (Digits.patterns x.2.2,Digits.table x.2.1)

theorem frames_poly : Poly frames :=
  (((Easy.snd.poly.compose Easy.snd.poly).compose Digits.patterns_poly).pair
    ((Easy.snd.poly.compose Easy.fst.poly).compose Digits.table_poly)).compose Tests.candidates_poly

theorem frames_eq (k : ℕ) : frames (numbers k) = (freeList k).map Tests.fixedFrame := by
  simp only [frames,numbers,labelWidth,Digits.patterns_eq,Digits.table_eq]
  exact Tests.candidates_eq _ _

def bankArg (x : Numbers × List Tally) : Setup :=
  let chart := x.1.2.1.2
  let dim := x.1.1.2.2.2
  ((dim.2,Digits.alphabet (chart.2.2,chart.2.1)),codes ((chart,dim.1),x.2))

theorem bankArg_poly : Poly bankArg := by
  have letters : Poly (fun x : Numbers × List Tally =>
      Digits.alphabet (x.1.2.1.2.2.2,x.1.2.1.2.2.1)) :=
    (show Easy (fun x : Numbers × List Tally => (x.1.2.1.2.2.2,x.1.2.1.2.2.1)) by fun_prop).poly.compose
      Digits.alphabet_poly
  have lanes : Poly (fun x : Numbers × List Tally => codes ((x.1.2.1.2,x.1.1.2.2.2.1),x.2)) :=
    (show Easy (fun x : Numbers × List Tally => ((x.1.2.1.2,x.1.1.2.2.2.1),x.2)) by fun_prop).poly.compose
      codes_poly
  exact ((show Easy (fun x : Numbers × List Tally => x.1.1.2.2.2.2) by fun_prop).poly.pair letters).pair lanes

theorem bankArg_eq {k : ℕ} (rs : List (Lane k)) : bankArg (numbers k,rs.map laneKey) = setup rs := by
  change ((tally (Geom k).D,Digits.alphabet (tally (2^walshAlphabetExponent k),tally (walshAlphabetExponent k))),
    codes (address k,rs.map laneKey)) = _
  rw [Digits.alphabet_eq,codes_eq]; rfl

def synthesize (x : Numbers × List Tally) : Seed :=
  (x.1.1.1,x.1.1.2,freeBank (bankArg x,frames x.1))

theorem synthesize_poly : Poly synthesize :=
  (Easy.fst.poly.compose (Easy.fst.poly.compose Easy.fst.poly)).pair
    ((Easy.fst.poly.compose (Easy.fst.poly.compose Easy.snd.poly)).pair
      ((bankArg_poly.pair (Easy.fst.poly.compose frames_poly)).compose freeBank_poly))

theorem synthesize_eq {k : ℕ} (rs : List (Lane k)) :
    synthesize (numbers k,rs.map laneKey) = filmSeed rs := by
  simp only [synthesize,bankArg_eq,frames_eq,freeBank_eq]; rfl

def nativeOrder (x : Numbers) := emitRoles (x.2.1.1,x.1.2.2.2.1,x.1.2.2.2.1)

theorem nativeOrder_poly : Poly nativeOrder :=
  (show Easy (fun x : Numbers => (x.2.1.1,x.1.2.2.2.1,x.1.2.2.2.1)) by fun_prop).poly.compose emitRoles_poly

theorem nativeOrder_eq (k : ℕ) : nativeOrder (numbers k) = (canonical k).map laneKey := ordinal_eq k

def compile (x : Numbers) := generate (synthesize (x,nativeOrder x))

theorem compile_poly : Poly compile :=
  ((Poly.identity.pair nativeOrder_poly).compose synthesize_poly).compose generate_poly

theorem compile_eq (k : ℕ) : compile (numbers k) = (orderedWith (canonical k)).map key := by
  rw [compile,nativeOrder_eq,synthesize_eq,generatedWith_eq]

theorem exact_order (k : ℕ) :
    generate (synthesize (numbers k,(scheduledFreeRoles k).map laneKey)) =
      (scheduledOrderedRectangleRequests k).map key := by
  rw [synthesize_eq,generatedWith_eq,orderedWith_eq]

#print axioms compile_poly
#print axioms compile_eq
#print axioms synthesize_poly
#print axioms exact_order
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
