/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictSynthesis
import AdaptiveWalshVisitRoleInput
import AdaptiveWalshVisitCountBound
import AdaptiveWalshLiveVisitPrepare
import AdaptiveWalshGeneratedCharged

/-! Generate all predictor rulers at scale k, including the *actual number* of charged
rectangles from the width alone. The charged header producer enumerates
supports and admissible assignments; duplicate charged common blocks are
not compressed in the output ledger. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Mint
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip Staff Carry
open WalshGeneratedPhysical VisitSplice VisitCountBound
open private walshDescriptorScale_dom from AdaptiveWalshLiveVisitPrepare
open private clog2_realizes sqrt_realizes from AdaptiveWalshEmittedSweep
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 1200000

theorem k_dom : Dom id (id : ℕ → ℕ) := Dom.base _

theorem width_dom : Dom id W := walshBatchWidth_dom_id

def width : Regime ℕ where
  scale := id
  header k := send (tally k)
  gauge := by
    apply (((Dom.const _ 2).mul k_dom).add (Dom.const _ 1)).mono
    intro k
    change size (tally k) ≤ _
    simp [size_tally]

theorem params : width.Has walshWireParamsAt :=
  walshWireParamsSetup_task.mono (width_dom.add k_dom)

theorem descriptor : width.Has (fun k => walshChargedHeaderProducer (walshChargedHeaderAt k)) := by
  obtain ⟨C,d,h⟩ := walshChargedHeaderProducer_polyScale
  have b : Task.BT walshDescriptorScale send (send ∘ walshChargedHeaderProducer) :=
    ⟨_,⟨d,C,fun _ => le_rfl⟩,h.forget⟩
  have hdr : width.Has walshChargedHeaderAt := params.ez Easy.fst
  exact hdr.chain ((b.map walshChargedHeaderAt).mono (walshDescriptorScale_dom.sub (width_dom.add k_dom)))

theorem chargedCount : Realizes width chargedRectCount := by
  have h := descriptor.ez (Easy.ruler Easy.identity)
  have e : (fun k => ruler (walshChargedHeaderProducer (walshChargedHeaderAt k))) =
      fun k => tally (chargedRectCount k) := by
    funext k
    rw [← recover_tally (ruler _),ruler_length]
    congr 1
    unfold walshChargedHeaderAt
    rw [show (tally (2 * walshHalfLabels k),tally (walshAlphabetExponent k),tally (walshHalfLabels k)) =
        walshGeneratedChargedHeader (2 * walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k) from rfl,
      walshChargedHeaderProducer_packets, List.length_map,walshChargedWireRows,List.length_map]
    rfl
  simp only [id_eq] at h
  rw [e] at h
  exact h

theorem queries : Realizes width walshQueryCount := by
  have hk : Realizes width id := Regime.self
  have e : Realizes width walshQueryExponent := by
    have small := ((Realizes.fix 2).times (clog2_realizes (clog2_realizes
      ((Realizes.fix 2).plus hk)))).dividing (Realizes.fix 5)
    exact ((Figure.natural 2).repeated small).pay (width_dom.mono queryExponent_le_W)
  have h : Realizes width (fun k => 2 ^ walshQueryExponent k) :=
    ((Figure.natural 2).repeated e).pay (width_dom.mono (fun k =>
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans (two_pow_succ_le_W k)))
  exact (Realizes.fix 1).plus h

theorem shifts : Realizes width walshShiftCount := by
  obtain ⟨d,C,r⟩ := roleInput_tally_bounded
  have b : Task.BT id (fun k => send (tally k)) (fun k => send (roleInput k)) :=
    ⟨_,⟨d,C,fun _ => le_rfl⟩,r.forget⟩
  have h : width.Has roleInput := b.mono k_dom
  exact h.ez (Easy.snd.compose Easy.fst)

theorem degree : Realizes width walshWindowDegree := by
  have hm : Realizes width walshShiftMoment := (Realizes.fix 6).times (clog2_realizes queries)
  exact (Realizes.fix 4).times ((sqrt_realizes (queries.times hm)).plus (Realizes.fix 1))

theorem labelLength : Realizes width (fun k => 2 * walshHalfLabels k) :=
  params.ez (Easy.fst.compose Easy.fst)

theorem alphabet : Realizes width walshAlphabetExponent :=
  params.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))

theorem letters : Realizes width (fun k => 2 ^ walshAlphabetExponent k) :=
  ((Figure.natural 2).repeated alphabet).pay (width_dom.mono two_pow_alphabet_le_W)

theorem labels : Realizes width labelWidth :=
  ((Figure.of_spoken letters).repeated labelLength).pay (width_dom.mono walshLabelCount_le_batch)

theorem cuts : Realizes width (fun k => (walshAlphabetExponent k + 1) ^ (2 * walshHalfLabels k)) :=
  ((Figure.of_spoken (alphabet.plus (Realizes.fix 1))).repeated labelLength).pay
    (width_dom.mono (fun k => by rw [Nat.add_comm]; exact freeDegree_le_W k))

theorem dimension : Realizes width (fun k => (Geom k).D) :=
  (Realizes.fix 1).plus (labelLength.times letters)

theorem charged : width.Has chargedSeed :=
  chargedCount.pair (queries.pair (shifts.pair dimension))

theorem arity : Realizes width A := by
  rw [show A = walshArity from funext A_eq_walshArity]
  exact (Realizes.fix 2).times (queries.plus (labelLength.times letters))

theorem batch : Realizes width W := shifts.times labels


theorem bounded_of_has {I : Type} {ρ : Regime I} {Y : Type} [Codec Y] {f : I → Y} (h : ρ.Has f) :
    ∃ d C : ℕ, let t i := C * (ρ.scale i + 1)^d
    BoundedTask t t ρ.header (fun i => send (f i)) := by
  obtain ⟨_,ht,r⟩ := h
  obtain ⟨d,C,b⟩ := ρ.gauge.add ht
  exact ⟨d,C,(BoundedTask.of_time r).mono (fun i => (Nat.le_add_left ..).trans (b i)) b⟩



theorem numbers_has : width.Has numbers :=
  (degree.pair charged).pair ((labels.pair (labelLength.pair (alphabet.pair letters))).pair
    (cuts.pair (labelLength.pair (alphabet.plus (Realizes.fix 1)))))

theorem canonicalLedger : ∃ d C : ℕ,
    let t (k : ℕ) := C * (k + 1)^d
    BoundedTask t t (fun k => send (tally k))
      (fun k => send ((orderedWith (canonical k)).map key)) := by
  have h := numbers_has.thenDo compile_poly
  simp only [compile_eq] at h
  exact bounded_of_has h

theorem legacyLedger : ∃ d C : ℕ,
    let t (k : ℕ) := C * (size (tally k,(scheduledFreeRoles k).map laneKey) + 1)^d
    BoundedTask t t (fun k => send (tally k,(scheduledFreeRoles k).map laneKey))
      (fun k => send ((scheduledOrderedRectangleRequests k).map key)) := by
  let packet k := (tally k,(scheduledFreeRoles k).map laneKey)
  let r : Regime ℕ := ⟨fun k => size (packet k),fun k => send (packet k),Dom.base _⟩
  have byWidth : Dom r.scale id := by
    apply (Dom.base r.scale).mono
    intro k
    change k ≤ size (packet k)
    simp only [packet,size_prod,size_tally,tally_length]; omega
  have a : r.Has packet := Regime.self
  have b : r.Has numbers := (a.ez Easy.fst).chain (Task.BT.mono numbers_has byWidth)
  have h := ((b.pair (a.ez Easy.snd)).thenDo synthesize_poly).thenDo generate_poly
  simp only [packet,exact_order] at h
  exact bounded_of_has h

#print axioms numbers_has
#print axioms arity
#print axioms batch
#print axioms canonicalLedger
#print axioms legacyLedger
end
end AdaptiveTape.SharedExecution.AstraPredict.Mint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
