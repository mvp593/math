/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictDestinations
import AdaptiveWalshAstraPredictLookup
import AdaptiveWalshLiveVisitPrepare

/-! Ordered, charged endpoint address vector directly from packet and
width; there is no endpoint or iteration-order input. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Gather
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Digits Lookup
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

def candidate (x : Packet × Label) :=
  walshRuntimeEndpointMatch (x.1.1.2.1, ((x.1.1.1,x.1.2.1 ++ x.1.2.2), x.2.flatten))

theorem candidate_poly : Poly candidate :=
  (show Easy (fun x : Packet × Label =>
    (x.1.1.2.1, ((x.1.1.1,x.1.2.1 ++ x.1.2.2), x.2.flatten))) by fun_prop).poly.compose
    walshRuntimeEndpointMatch_poly

variable {k : ℕ}

theorem candidate_eq (r : ChargedRow k) (v : WalshFilmLabel k) :
    candidate (packet r,encode v) = true ↔ v ∈ chargedEndpoint r := by
  have h := walshPackedEndpointMatch_correct (walshChargedWireEncode r) v
  rw [walshChargedWireDecode_encode,walshChargedEndpointTest_correct] at h
  exact h

def key (v : WalshFilmLabel k) := tally (label k v).val

def listing (x : Tally × Chart) := polyPush (fun z : Chart × Tally => (decode z,z.2)) (x.2,Iter.lineup x.1)

theorem listing_poly : Poly listing :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push default [] (decode_poly.pair Easy.snd.poly))

def inventory (k : ℕ) := (labels k).map (fun v => (encode v,key v))

theorem listing_eq (k : ℕ) : listing (numbers k).2.1 = inventory k := by
  simp only [listing,numbers,VisitSplice.labelWidth,polyPush,Iter.lined,List.map_ofFn,inventory,labels,
    ← List.ofFn_eq_map,Function.comp_def,key,Equiv.apply_symm_apply]
  apply congrArg List.ofFn
  funext i
  refine Prod.ext ?_ rfl
  have h := decode_eq ((label k).symm i)
  change decode (chart (2 * walshHalfLabels k) (walshAlphabetExponent k),
    tally (label k ((label k).symm i)).val) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem inventory_has : Mint.width.Has inventory := by
  have h := (Mint.numbers_has.ez (Easy.snd.compose Easy.fst)).thenDo listing_poly
  simp only [listing_eq] at h
  exact h

def retain (x : Packet × RowCode) := bif candidate (x.1,x.2.1) then [x.2.2] else []

theorem retain_poly : Poly retain :=
  Poly.choose ((Easy.fst.poly.pair (Easy.snd.poly.compose Easy.fst.poly)).compose candidate_poly)
    (by fun_prop) (Easy.const []).poly

def scan (x : Packet × List RowCode) := (polyPush retain x).flatten

theorem scan_poly : Poly scan := (Poly.push default ([],[]) retain_poly).compose Easy.flatten.poly

theorem scan_eq (r : ChargedRow k) :
    scan (packet r,inventory k) = (destinations r).map key := by
  unfold inventory destinations
  generalize labels k = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have e := Bool.eq_iff_iff.mpr (show candidate (packet r,encode v) = true ↔
        decide (v ∈ chargedEndpoint r) = true by rw [decide_eq_true_eq]; exact candidate_eq r v)
    simp only [scan,polyPush,List.map_cons,List.flatten_cons] at ih ⊢
    rw [ih,retain]
    simp only [e,List.filter_cons]
    cases decide (v ∈ chargedEndpoint r) <;> simp

#print axioms candidate_eq
#print axioms inventory_has
#print axioms scan_poly
#print axioms scan_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Gather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
