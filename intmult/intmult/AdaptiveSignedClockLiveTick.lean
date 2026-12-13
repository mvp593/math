/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockLiveWeights

namespace AdaptiveTape.PackedSignedClock.Stream
set_option backward.isDefEq.respectTransparency false

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

abbrev LiveWire := List RawHeader × Slabs Signed

def generatedWire (p : LiveWire) : Wire := (p.1.map generate, p.2)
def liveTick (p : LiveWire) := tick (generatedWire p)
def genVolume (p : LiveWire) := size p.1 + size (p.1.map generate)
def genWork (p : LiveWire) := ∑ j ∈ Finset.range p.1.length, (p.1[j]?.map genTime).getD 0
def genScratch (p : LiveWire) := (p.1.map genPeak).foldr max 0

theorem genScratch_bound (p : LiveWire) (r : RawHeader) (hr : r ∈ p.1) : genPeak r ≤ genScratch p := by
  obtain ⟨rs, xs⟩ := p
  induction rs with
  | nil => simp at hr
  | cons a l ih =>
    change genPeak r ≤ max (genPeak a) (genScratch (l, xs))
    rcases List.mem_cons.mp hr with h | h
    · rw [h]; exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem generateWire_bounded : BoundedTask (fun p => genVolume p + genWork p)
    (fun p => genVolume p + genScratch p + size p.2) send (fun p => send (generatedWire p)) := by
  let select (p : (i : LiveWire) × Fin i.1.length) : RawHeader := p.1.1[p.2.val]
  have gen := boundedRowMapEncoded (fun p : LiveWire => p.1) id generate genTime genPeak genScratch
    (generate_bounded.on select) genScratch_bound
  exact (gen.left (fun p => send p.2)).conform
    (fun p => by simp [genVolume, genWork]) (fun p => by simp [genVolume]; rfl)
    (fun p => by simp) (fun _ => rfl)

abbrev LiveAligned := {p : LiveWire // ∃ a : Aligned, a.val = generatedWire p}

def liveTime (p : LiveWire) := genVolume p + genWork p + (9 * volume (generatedWire p) + work (generatedWire p))
def livePeak (p : LiveWire) := max (genVolume p + genScratch p + size p.2)
  (12 * volume (generatedWire p) + peak (generatedWire p))

/-- The slabs remain parked during coefficient generation. The output of
that pass is the input of the existing packed routing and arithmetic tick. -/
theorem liveTick_bounded : BoundedTask (fun p : LiveAligned => liveTime p.val) (fun p => livePeak p.val)
    (fun p => send p.val) (fun p => send (liveTick p.val)) := by
  classical
  let aligned (p : LiveAligned) : Aligned := p.property.choose
  have same (p : LiveAligned) : (aligned p).val = generatedWire p.val := p.property.choose_spec
  have g := generateWire_bounded.on (fun p : LiveAligned => p.val)
  have t := (tick_volume_bounded.on aligned).conform
    (fun p => by rw [same]) (fun p => by rw [same])
    (fun p => by rw [same]) (fun p => by rw [same])
  exact g.compose t

variable (g : Geometry) [NeZero g.side]

def rawClockWire (input : Bank g Signed) (controls : Coord g → RawHeader) : LiveWire :=
  (List.ofFn (fun k => controls (decode g k)), serialize g (fun x => input.read g (x.addr g)))

theorem generated_rawClockWire (input : Bank g Signed) (controls : Coord g → RawHeader) :
    generatedWire (rawClockWire g input controls) = wire g input (generate ∘ controls) := by
  simp only [generatedWire, rawClockWire, wire, List.map_ofFn, Function.comp_def]

def liveClockWire (input : Bank g Signed) (controls : Coord g → RawHeader) : LiveAligned :=
  ⟨rawClockWire g input controls, ⟨clockWire g input (generate ∘ controls),
    (generated_rawClockWire g input controls).symm⟩⟩

def control (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed) (x : Coord g) : RawHeader :=
  (width, coeffWidth, List.replicate x.i.val (), a, L (x.i - 1), c, V (x.j - 1), q)

/-- Only the magnitudes need fit. After a tick the source magnitudes occupy
all width bits (including high zeros), so the stronger sum-of-lengths guard
used by the one-shot ABI cannot be an invariant for repeated ticks. -/
def MagnitudesFit (p : SignedMagnitudeUpdateInput) : Prop :=
  value p.2.2.1.2 + value p.1 * value p.2.2.2.2 < 2 ^ p.2.1.length

private theorem update_magnitude_value (p : SignedMagnitudeUpdateInput) (h : MagnitudesFit p) :
    signedMagnitudeValue (update p).2 = signedMagnitudeValue p.2.2.1 +
      (if p.2.2.2.1 then -((value p.1 * value p.2.2.2.2 : ℕ) : ℤ)
        else (value p.1 * value p.2.2.2.2 : ℕ) : ℤ) := by
  let args : LongShortInput := (p.2.1, p.1, p.2.2.2.2)
  have hm : value (longShortWordMul args) = value p.1 * value p.2.2.2.2 :=
    (longShortWordMul_low args).2.trans (Nat.mod_eq_of_lt ((Nat.le_add_left ..).trans_lt h))
  have fit : value p.2.2.1.2 + value (longShortWordMul args) < 2 ^ p.2.1.length := hm ▸ h
  have all := signedMagnitudeMerge_value_of_bounds p.2.1 p.2.2.1 (p.2.2.2.1, longShortWordMul args)
    ((Nat.le_add_right ..).trans_lt fit) ((Nat.le_add_left ..).trans_lt fit) fit
  simp only [signedMagnitudeValue, hm] at all ⊢
  exact all

open private signed_product from AdaptiveSignedClockStreamTick

theorem compute_magnitude_value (p : Cell) (h₁ : MagnitudesFit (firstArgs p)) (h₂ : MagnitudesFit (secondArgs p)) :
    signedMagnitudeValue (compute p) =
      signedMagnitudeValue p.1.2.1 * signedMagnitudeValue p.2.1 +
      signedMagnitudeValue p.1.2.2 * signedMagnitudeValue p.2.2 := by
  have h := update_magnitude_value (firstArgs p) h₁
  simp only [firstArgs] at h
  rw [signed_product p.1.2.1 p.2.1] at h
  unfold compute
  rw [update_magnitude_value _ h₂]
  simp only [secondArgs]
  rw [signed_product p.1.2.2 p.2.2]
  have h' : signedMagnitudeValue (update (firstArgs p)).2 = _ := h
  rw [h']
  simp [signedMagnitudeValue, value]

/-- Local exact readback of the live command; header weights are not hypotheses. -/
theorem liveTick_read (input : Bank g Signed) (width coeffWidth : Tally) (a c q : Signed)
    (L V : ZMod g.side → Signed) (x : Coord g)
    (gen : GenFits (control g width coeffWidth a c q L V x))
    (fit₁ : MagnitudesFit (firstArgs (atCell g input (generate ∘ control g width coeffWidth a c q L V) x)))
    (fit₂ : MagnitudesFit (secondArgs (atCell g input (generate ∘ control g width coeffWidth a c q L V) x))) :
    let out := liveTick (rawClockWire g input (control g width coeffWidth a c q L V))
    ∃ h : (x.addr g).val < out.length,
      signedMagnitudeValue (out[(x.addr g).val]'h) =
        (PackedSignedClock.tick g (signedMagnitudeValue q) (signedMagnitudeValue a) (signedMagnitudeValue c)
          (fun i => signedMagnitudeValue (L i) • LinearMap.id)
          (fun j => signedMagnitudeValue (V j) • LinearMap.id)
          (emit g (fun k => signedMagnitudeValue (input.read g k)))).read g (x.addr g) := by
  have hv := generate_value _ gen
  simp only [control, leftArgs, rightArgs, List.length_replicate] at hv
  unfold liveTick
  rw [generated_rawClockWire]
  have len : (tick (wire g input (generate ∘ control g width coeffWidth a c q L V))).length = g.cells := by
    simp [tick, cells_wire]
  refine ⟨len.symm ▸ (x.addr g).isLt, ?_⟩
  simp only [tick, List.getElem_map, cells_wire, List.getElem_ofFn]
  change signedMagnitudeValue (compute (atCell g input (generate ∘ control g width coeffWidth a c q L V) (decode g (x.addr g)))) = _
  rw [decode_addr]
  rw [compute_magnitude_value _ fit₁ fit₂, PackedSignedClock.tick_read]
  simp only [atCell, Function.comp_apply, control, hv.1, hv.2, signedClockTick_apply,
    LinearMap.smul_apply, LinearMap.id_apply, rows, read_emit, smul_eq_mul]
  ring

#print axioms genScratch_bound
#print axioms generateWire_bounded
#print axioms liveTick_bounded
#print axioms generated_rawClockWire
#print axioms compute_magnitude_value
#print axioms liveTick_read

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
