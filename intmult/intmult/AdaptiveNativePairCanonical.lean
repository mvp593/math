/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativePairLoopABI
import AdaptiveNativeTileInject

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Native pair loop: canonical residues for decoding back to bits

A word list is *canonical* modulo `m` when every word occurring in it has
value `< m`.  The useful modulus here is `value p` for the state's prime
word `p`: word values below the modulus are exactly the canonical
representatives that make low-bit decoding from a residue legitimate
(see `AdaptiveNativeTileInject`).

`liveFieldStream (p, a, dst, src, [])` prints `liveFieldCombine` at every
zipped ordinal, and every coordinate of a combine is a `% value p`
computation, so **every output word of a nil-rectangle stream is
canonical modulo `value p`** whenever `0 < value p` — no hypothesis on
`a`, `dst`, or `src` is needed.  Hence one `step` of the pair loop
(whose modulus word is the state's first word, preserved verbatim)
produces a canonical destination bank, and thus so does any
`runStages` run started from a canonical bank; in particular a run of
`≥ 1` stages is canonical unconditionally.  The zeroed initializer
`zeros src` is canonical for every positive modulus, since all its
words have value `0`.
-/

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeTileClear
open AdaptiveTape.NativeDigitTile AdaptiveTape.NativeTileBroadcast

noncomputable section

/-- Canonicality modulo `m`: every word of the bank has value `< m`. -/
def CanonicalWords (m : ℕ) (dst : List (List Word)) : Prop :=
  ∀ w ∈ dst.flatten, value w < m

/-! ## §1. Stream output is canonical (nil rectangle) -/

theorem value_mem_liveFieldCombine_lt {p a : Word} (hp : 0 < value p)
    (acc src rect : List Word) {w : Word}
    (hw : w ∈ liveFieldCombine (p, a, acc, src, rect)) : value w < value p := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
  have hlt := AdaptiveTape.NativeTileInject.value_liveFieldCombine_lt hp acc src rect i hi
  rwa [hget] at hlt

/-- **Every output word of `liveFieldStream (p, a, dst, src, [])` has
value `< value p`** (positive modulus), for arbitrary `a`, `dst`, `src`.
This is `value_liveFieldCombine_lt` lifted along the stream's `map`. -/
theorem canonical_liveFieldStream {p a : Word} (hp : 0 < value p)
    (dst src : List (List Word)) :
    CanonicalWords (value p) (liveFieldStream (p, a, dst, src, [])) := by
  intro w hw
  rw [List.mem_flatten] at hw
  obtain ⟨r, hr, hw⟩ := hw
  rw [liveFieldStream] at hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
  exact value_mem_liveFieldCombine_lt hp t.1.1 t.1.2 t.2 hw

/-! ## §2. Lift to `step` and `runStages` -/

/-- One pair-loop step produces a canonical destination bank modulo the
state's prime word, for arbitrary factor and tile bank. -/
theorem canonical_step {f : Factor} {x : State} (hp : 0 < value x.1.1) :
    CanonicalWords (value x.1.1) (step (f, x)).2 :=
  canonical_liveFieldStream hp x.2
    (x.1.2.map (fun t => tile (f.2, t))).flatten.flatten

/-- `step` leaves the prime word and tile bank untouched. -/
theorem canonical_step_fst (f : Factor) (x : State) : (step (f, x)).1 = x.1 := rfl

/-- Hence the modulus word is invariant along a whole stage run. -/
theorem runStages_fst (fs : List Factor) (x : State) :
    (runStages (fun f x => step (f, x)) fs x).1 = x.1 := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    show (runStages (fun f x => step (f, x)) fs (step (f, x))).1 = x.1
    rw [ih]; rfl

/-- **Stage runs preserve canonicality:** from a canonical initial bank,
every `runStages step` output bank is canonical modulo the (invariant)
state prime word, for arbitrary factor lists. -/
theorem canonical_runStages (fs : List Factor) {x : State}
    (hp : 0 < value x.1.1) (hx : CanonicalWords (value x.1.1) x.2) :
    CanonicalWords (value x.1.1) (runStages (fun f x => step (f, x)) fs x).2 := by
  induction fs generalizing x with
  | nil => exact hx
  | cons f fs ih =>
    show CanonicalWords (value x.1.1)
      (runStages (fun f x => step (f, x)) fs (step (f, x))).2
    have hp' : 0 < value (step (f, x)).1.1 := hp
    have hx' : CanonicalWords (value (step (f, x)).1.1) (step (f, x)).2 :=
      canonical_step hp
    exact ih hp' hx'

/-- Corollaries: a run of at least one stage is canonical even from an
arbitrary initial bank (the first step already canonicalizes). -/
theorem canonical_runStages_cons (f : Factor) (fs : List Factor) {x : State}
    (hp : 0 < value x.1.1) :
    CanonicalWords (value x.1.1)
      (runStages (fun f x => step (f, x)) (f :: fs) x).2 := by
  show CanonicalWords (value x.1.1)
    (runStages (fun f x => step (f, x)) fs (step (f, x))).2
  have hp' : 0 < value (step (f, x)).1.1 := hp
  exact canonical_runStages fs hp' (canonical_step hp)

/-! ## §3. The zeros initializer is canonical -/

/-- `zeros src` is canonical modulo every positive modulus: all of its
words have value `0`. -/
theorem canonical_zeros {p : Word} (hp : 0 < value p) (src : List (List Word)) :
    CanonicalWords (value p) (zeros src) := by
  intro w hw
  rw [zeros_word_value_of_mem hw]
  exact hp

/-- The zeros-initialized state `((p, tiles), zeros src)` starts canonical. -/
theorem canonical_zerosState {p : Word} (hp : 0 < value p)
    (tiles : List Tile) (src : List (List Word)) :
    CanonicalWords (value p) (((p, tiles), zeros src) : State).2 :=
  canonical_zeros hp src

#print axioms canonical_liveFieldStream
#print axioms canonical_step
#print axioms canonical_runStages
#print axioms canonical_runStages_cons
#print axioms canonical_zeros
#print axioms canonical_zerosState

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
