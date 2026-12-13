/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SpectralSlot

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def SpectralRepairInput := {p : CompactBlockDimensions × List Grid.S × List (Bool × Grid.S) //
  0 < p.1.width ∧ 0 < p.1.suffix ∧ p.2.1.length = p.2.2.length ∧
  (∃ w, (∀ x ∈ p.2.1, x.2.length = w) ∧ ∀ x ∈ p.2.2, x.2.2.length = w) ∧
  p.2.1.length = 2 ^ p.1.pre * 2 ^ (p.1.count * p.1.width) *
    2 ^ p.1.gap * 2 ^ (p.1.count * p.1.width) * p.1.suffix}

/-- Merge aligned correction words before generating and executing the inverse
spectral layouts. No inverse descriptors are supplied by the caller. -/
theorem generatedSpectrumRepair_bounded :
    let I := SpectralRepairInput
    let dim (p : I) := ((tally p.val.1.count, tally p.val.1.width),
      (tally p.val.1.pre, tally p.val.1.gap, tally p.val.1.suffix))
    let bank (p : I) := assembleSpectrumRepair p.val.2
    let compact (p : I) := compactSlotBlockSchedule p.val.1.pre p.val.1.width
      p.val.1.gap p.val.1.suffix p.val.1.count
    let forward (p : I) := slotBlockSchedule p.val.1.pre p.val.1.width
      p.val.1.gap p.val.1.suffix p.val.1.count
    let expanded (p : I) := (compact p).map expandCompactSlotRouteHeader
    let order (p : I) := size (forward p, bank p)
    let genBudget (p : I) := size (dim p) + compactBlockCapacity p.val.1 + 1
    let genTime (p : I) := genBudget p * (p.val.1.count + 1) +
      size (compact p) + size (expanded p) +
      ∑ j ∈ Finset.range (compact p).length,
        (((compact p)[j]?.map compactSlotRouteCost).getD 0)
    let genSpace (p : I) := max (genBudget p)
      (size (compact p) + size (expanded p) + ((compact p).map compactSlotRouteCost).sum)
    let volume (p : I) := signedSpectrumScheduleVolume (forward p).reverse (bank p)
    let stageTime (p : I) := ((volume p + 1) * p.val.1.width + 1) *
      (forward p).reverse.length + size (forward p).reverse
    let stageSpace (p : I) := volume p + size (forward p).reverse
    let reframe (p : I) := size (bank p, dim p)
    BoundedTask (fun p : I => size p.val.2 + reframe p + (genTime p + order p + stageTime p))
      (fun p => max (max (size p.val.2 + size (dim p)) (reframe p + reframe p))
        (max (max (genSpace p + size (bank p)) (order p + order p)) (stageSpace p)))
      (fun p => send (p.val.2, dim p))
      (fun p => send (runStages (signedSpectrumStage true) (forward p).reverse (bank p))) := by
  intro I dim bank compact forward expanded order genBudget genTime genSpace volume stageTime stageSpace reframe
  let merge := assembleSpectrumRepair_bounded.on (fun p : I => ⟨p.val.2, p.property.2.2.1⟩)
  have first : BoundedTask (fun p : I => size p.val.2)
      (fun p => size p.val.2 + size (dim p))
      (fun p => send (p.val.2, dim p)) (fun p => send (bank p, dim p)) := by
    refine (boundedTask_left merge (fun p : I => send (dim p))).conform
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro p; simp [merge, send_prod]
    · intro p; simp [merge, bank, send_prod]
  have swap : BoundedTask (fun p : I => reframe p) (fun p => reframe p + reframe p)
      (fun p => send (bank p, dim p)) (fun p => send (dim p, bank p)) :=
    BoundedTask.of_time ((Easy.snd.pair Easy.fst).on (fun p : I => (bank p, dim p)))
  let embed (p : I) : {q : CompactBlockDimensions × List Grid.S //
      0 < q.1.width ∧ 0 < q.1.suffix ∧
      (∃ w, ∀ x ∈ q.2, x.2.length = w) ∧ q.2.length =
        2 ^ q.1.pre * 2 ^ (q.1.count * q.1.width) * 2 ^ q.1.gap *
          2 ^ (q.1.count * q.1.width) * q.1.suffix} := by
    refine ⟨(p.val.1, bank p), ?_⟩
    obtain ⟨hw, hs, align, ⟨w, base, patch⟩, shape⟩ := p.property
    obtain ⟨len, uniform⟩ := assembleSpectrumRepair_shape _ _ w align base patch
    exact ⟨hw, hs, ⟨w + 1, uniform⟩, len.trans shape⟩
  refine (first.compose swap).compose
    (((generatedSlotBlockSpectrum_bounded true).on embed).conform ?_ ?_ ?_ ?_)
  all_goals intro p; simp only [if_pos rfl] <;> rfl

#print axioms generatedSpectrumRepair_bounded

/-- Correctness of the generated repair schedule, conditional on the predictor
and masked patch banks. Layout validity and spectator relations follow from shape. -/
theorem generatedSpectrumRepair_decode {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (p : SpectralRepairInput) (xs : List Grid.S) (den repairedDen : K)
    (len : p.val.2.1.length = xs.length)
    (prediction correction : ℕ → K) (bad : ℕ → Prop) [DecidablePred bad] :
    let d := p.val.1
    let ds := slotBlockSchedule d.pre d.width d.gap d.suffix d.count
    let swaps := ds.reverse.map (fun z => directSlotRoute z xs.length)
    let spectrum := decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den
    (∀ i, ¬bad i → prediction i = swapSignProduct swaps i) →
    (∀ i, bad i → correction i = (swapSignProduct swaps i - prediction i) * spectrum i) →
    (∀ i, decodeSignedSpectrum p.val.2.1 repairedDen i = prediction i * spectrum i) →
    (∀ i, (p.val.2.2[i]?.map
      (fun q => bif q.1 then (Grid.whole q.2 : K) / repairedDen else 0)).getD 0 =
        if bad i then correction i else 0) →
    decodeSignedSpectrum
      (runStages (signedSpectrumStage true) ds.reverse (assembleSpectrumRepair p.val.2))
      (2 ^ d.count * repairedDen) = applySwapList swaps (decodeSignedSpectrum xs den) := by
  intro d ds swaps spectrum good fixes predicted masked
  obtain ⟨hw, hs, align, _, bankShape⟩ := p.property
  have shape : xs.length = 2 ^ d.pre * 2 ^ (d.count * d.width) * 2 ^ d.gap *
      2 ^ (d.count * d.width) * d.suffix := len.symm.trans bankShape
  have valid : ∀ z ∈ ds, directSlotStageValid z xs := fun z hz =>
    (slotBlockSchedule_valid xs d.pre d.width d.gap d.suffix d.count hw hs shape z hz).1
  have spectators : swaps.Pairwise (fun first later => SwapSpectator later first) :=
    slotBlockSchedule_spectators xs.length d.pre d.width d.gap d.suffix d.count hw hs shape
  simpa only [ds, slotBlockSchedule_length] using
    assembleSpectrumRepair_then_inverse two ds xs p.val.2.1 p.val.2.2 den repairedDen
      len align valid prediction correction bad spectators good fixes predicted masked

#print axioms generatedSpectrumRepair_decode

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
