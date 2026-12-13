/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockCompactControls

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

def compactFinal (p : CompactCycleInput) := cycleState (compactCycleObject p) p.1.val.side

def compactReadback (p : CompactCycleInput) := (compactFinal p).2.flatten.flatten.flatten

/-- Strip the now-unused raw controls, and flatten the final slabs in packed
address order. Their traversal is a separate, explicitly charged pass. -/
theorem compactCycle_readback_bounded : ∃ t s : CompactControls → ℕ,
    BoundedTask (fun p => t (compactCycleControls p) + size (compactBoundary p) +
      cycleWork (compactCycleObject p) + size (compactFinal p))
      (fun p => max (s (compactCycleControls p) + size (compactCycleTape p).2)
        (max (2 * size (compactBoundary p))
          (max (cycleRoom (compactCycleObject p)) (2 * size (compactFinal p)))))
      (fun p => send (compactCycleTape p)) (fun p => send (compactReadback p)) := by
  obtain ⟨t, s, run⟩ := compactCycle_bounded
  have flatten : Easy (fun p : LiveWire => p.2.flatten.flatten.flatten) :=
    Easy.snd.compose (Easy.flatten.compose (Easy.flatten.compose Easy.flatten))
  refine ⟨t, s, ?_⟩
  exact (run.compose ((BoundedTask.of_time flatten).on compactFinal)).conform
    (fun _ => rfl) (fun p => by simp only [two_mul, max_assoc]; rfl) (fun _ => rfl) (fun _ => rfl)

variable (g : Geometry) [NeZero g.side]

theorem flatBank_read (input : Bank g Signed) (x : Coord g) :
    let flat := (serialize g (fun y => input.read g (y.addr g))).flatten.flatten.flatten
    ∃ h : (x.addr g).val < flat.length, flat[(x.addr g).val]'h = input.read g (x.addr g) := by
  simp only [flat_serialize, addr_decode]
  refine ⟨by simp, ?_⟩
  rw [List.getElem_ofFn]

/-- The output *tape records* satisfy the full-cycle two-term identity in
any coefficient ring meeting the root and characteristic hypotheses. -/
theorem compactReadback_full_cycle {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.side) [ExpChar (Module.End R (ClockRows g.side R)) p]
    (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed)
    (initial : Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (control g width coeffWidth a c q L V x))
    (fit : ∀ n < g.side, StepFits g (control g width coeffWidth a c q L V)
      (liveCycle g (control g width coeffWidth a c q L V) initial n))
    (x : Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.side → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.side → Module.End R R := fun j => val (V j) • LinearMap.id
    let out := compactReadback ⟨⟨g, NeZero.ne g.side⟩, width, coeffWidth, a, c, q, L, V, initial⟩
    ∃ h : (x.addr g).val < out.length,
      val (out[(x.addr g).val]'h) =
        val a ^ g.side • cyclicProduct l g.side x.i (val (initial.read g (x.addr g))) +
        val c ^ g.side • cyclicProduct v g.side x.j (val (initial.read g (x.addr g))) := by
  have ⟨bound, read⟩ := flatBank_read g
    (liveCycle g (control g width coeffWidth a c q L V) initial g.side) x
  refine ⟨bound, ?_⟩
  exact (congrArg (fun s => (signedMagnitudeValue s : R)) read).trans
    (liveCycle_full_read g e hp cycle width coeffWidth a c q L V initial root primitive gen fit x)

#print axioms compactCycle_readback_bounded
#print axioms flatBank_read
#print axioms compactReadback_full_cycle

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
