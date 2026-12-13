/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTariff
import AdaptiveWalshTapePredictorSigns

/-! The final scale is not uniform across roles. Generate all per-shift
signed factorial words at once in physical shift-row order. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Phase
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private predictorPhaseFromSigns predictorPhaseFromSigns_poly predictorPhaseFromSigns_correct from AdaptiveWalshTapePredictorSigns
open private predictorTapeFund_value predictorTapeFund_widths predictorTapeInit from AdaptiveWalshTapePredictor
open private beta phase from AdaptiveWalshSharedPencil
open private predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private repairDegree_pos repairQuery_count repairShift_count from AdaptiveWalshTapeRepairSolve
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private packedShiftPayload from AdaptiveWalshTapeGeneratedRow
open private seedPackedShiftIndex walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private clog2_realizes from AdaptiveWalshEmittedSweep
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

theorem bank_has : Mint.width.Has taggedGeneratedShiftBank := by
  have d : Realizes Mint.width walshShiftDegree := clog2_realizes Mint.queries
  have m : Realizes Mint.width walshShiftMoment := (Realizes.fix 6).times d
  have w : Realizes Mint.width walshPackedRowWidth := d.times m
  have zero : Mint.width.Has (fun k => phrase (walshPackedRowWidth k) 0) := by
    have e (n : ℕ) : phrase n 0 = (tally n).map (fun _ => false) := by
      induction n <;> simp_all [tally,phrase,List.replicate_succ]
    simp only [e]
    exact w.ez (Easy.const false).mapping
  have header : Mint.width.Has walshRepairBankHeader :=
    ((d.pair (d.dividing (Realizes.fix 2))).pair ((Mint.queries.pair m).pair zero)).pair w
  have h : Dom id walshRepairBankScale := by
    have hq : Dom id walshQueryCount := Mint.width_dom.mono (fun k => by
      have := VisitCountBound.two_pow_succ_le_W k
      rw [pow_succ] at this
      have z : 0 < 2^walshQueryExponent k := Nat.two_pow_pos _
      unfold walshQueryCount; omega)
    exact hq.add (Mint.width_dom.mono (fun _ => Nat.le_mul_of_pos_right _ (by positivity)))
  exact header.chain (taggedGeneratedShiftBank_task.mono h)

def denominator (d : ℕ) := (walshPredictorTape (((false,[]),tally d),false)).2

theorem den_value (d : ℕ) : value (denominator d) = d.factorial :=
  (predictorTapeFund_value (false,[]) d).2.2.1

theorem den_len (d : ℕ) : (denominator d).length ≤ d+1+3*(d+1)*d := by
  exact (predictorTapeFund_widths (predictorTapeInit (false,[])) (d+1) d (by omega)
    (by simp [predictorTapeInit]) (by simp [predictorTapeInit]) (by simp [predictorTapeInit])
    (by simp [predictorTapeInit]) (by simp [predictorTapeInit]) (by omega)).2.2.1

theorem den_has : Mint.width.Has (fun k => denominator (walshWindowDegree k)) := by
  have e : Easy (fun a : Tally => (((false,[]),a),false) : Tally → WalshPredictorTapeInput) := by fun_prop
  exact ((Mint.degree.ez e).thenDo walshPredictorTape_poly).ez Easy.snd

def encode (p : (Grid.S × Word) × Word × Word) : HermiteFraction :=
  ((predictorPhaseFromSigns (p.1.1,p.2.2),[true]),p.1.2)

theorem encode_poly : Poly encode :=
  (((show Easy (fun p : (Grid.S × Word) × Word × Word => (p.1.1,p.2.2)) by fun_prop).poly.compose
    predictorPhaseFromSigns_poly).pair (Easy.const [true]).poly).pair (Easy.fst.compose Easy.snd).poly

def factor {k : ℕ} (b : Fin (walshShiftCount k)) :=
  encode ((Horner.start k,denominator (walshWindowDegree k)),walshPackedRowTag k b,generatedWalshShiftRow ⟨k,b⟩)

theorem row_eq {k : ℕ} (b : Fin (walshShiftCount k)) :
    generatedWalshShiftRow ⟨k,b⟩ = List.ofFn (fun j => beta k b j == 1) :=
  generatedWalshShiftRow_correct (⟨k,b⟩ : PackedWalshShiftIndex) (repairDegree_pos k)
    (repairQuery_count k) (repairShift_count k)

theorem sign_eq {k : ℕ} (b : Fin (walshShiftCount k)) : (factor b).1.1 = (phase k b == 1) := by
  simp only [factor,encode,row_eq,predictorPhaseFromSigns_correct,Horner.start_eq,phase]

theorem exact_factor {k : ℕ} (b : Fin (walshShiftCount k)) :
    hermiteFractionValid (factor b) ∧ hermiteFractionValue (factor b) = predictorScale k b := by
  have s (u : ZMod 2) : Grid.tag (u == 1) = (-1:ℤ)^u.val := by decide +revert
  have one : value (factor b).1.2 = 1 := rfl
  have den : value (factor b).2 = (walshWindowDegree k).factorial := den_value _
  simp [hermiteFractionValid,hermiteFractionValue,Grid.whole,sign_eq,s,one,den,predictorScale,Nat.factorial_pos]

theorem rounded {k w : ℕ} (b : Fin (walshShiftCount k)) (x : Dusk.Grain w) :
    walshGrainMulAdd (factor b) x 0 = walshGrainMulAdd (exactFraction (predictorScale k b)) x 0 :=
  Mac.substitute (exact_factor b).1 (exact_factor b).2 x 0

theorem cost {k : ℕ} (b : Fin (walshShiftCount k)) :
    Horner.cost (factor b) ≤ 10000 * walshShiftCount k := by
  change 1 + (denominator (walshWindowDegree k)).length + 1 ≤ _
  have h := Horner.bits_le k
  unfold Horner.bits Radix.width at h
  have g := den_len (walshWindowDegree k)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h g
  omega

def table (k : ℕ) := (List.finRange (walshShiftCount k)).map (factor (k := k))

theorem table_has : Mint.width.Has table := by
  have h := (((Horner.start_has.pair den_has).pair bank_has).thenDo (Poly.push default default encode_poly))
  simp only [taggedGeneratedShiftBank,polyPush,List.map_map] at h
  exact h

theorem table_bounded : ∃ d C : ℕ, let t (k : ℕ) := C * (k+1)^d
    BoundedTask t t (fun k => send (tally k)) (fun k => send (table k)) := Mint.bounded_of_has table_has

#print axioms rounded
#print axioms cost
#print axioms table_bounded
end
end AdaptiveTape.SharedExecution.AstraPredict.Phase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
