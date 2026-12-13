/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRibbon

/-! General sequencing and pairing of `Ribbon` stages at one budget `E`.

`join` merges two consecutive layers at the exact intermediate value:
the stage witness is `FrameStage.seq`, so the ordered callback trace is
the concatenation `t₁ i ++ t₂ i` (chapter 04, §1: composition concatenates
callback lists).  `joinPair` runs two independent layers on the two
components of a pair, in left-then-right order, again with the exact
concatenated trace.  All index types, value types, budgets and traces
are universally quantified variables; nothing is specialised. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeJoin
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeAstraChart InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 500000
variable {I U V W U' V' : Type} [Codec U] [Codec V] [Codec W] [Codec U'] [Codec V']
  {E : I → ℕ} {x : I → U} {y : I → V} {z : I → W} {x' : I → U'} {y' : I → V'}
  {t₁ t₂ : I → List Packet}

/-- Sequence two same-budget ribbons on the exact intermediate value `y`:
input `x`, output `z`, trace `t₁ i ++ t₂ i` in that order. -/
theorem join (h₁ : Ribbon E x y t₁) (h₂ : Ribbon E y z t₂) :
    Ribbon E x z (fun i => t₁ i ++ t₂ i) := by
  obtain ⟨s, hs, hp⟩ := h₁.term
  obtain ⟨r, hr, hq⟩ := h₂.term
  refine ⟨h₁.start, h₂.finish, s.seq r, ?_, paid_seq hp hq⟩
  intro i
  show s.calls i ++ r.calls i = t₁ i ++ t₂ i
  rw [hs i, hr i]

/-- Run two independent same-budget ribbons on the components of a pair:
`(x i, x' i)` becomes `(y i, y' i)`, executing the left ribbon first and
then the right one, so the trace is `t₁ i ++ t₂ i`.  The right component
is parked untouched while the left runs (`Ribbon.keep`), then swapped to
the left, run, and swapped back; swaps are call-free `Pass` steps, so
they add nothing to the trace. -/
theorem joinPair (h₁ : Ribbon E x y t₁) (h₂ : Ribbon E x' y' t₂) :
    Ribbon E (fun i => (x i, x' i)) (fun i => (y i, y' i)) (fun i => t₁ i ++ t₂ i) := by
  -- Left ribbon on the pair, right component parked: `(x,x') ↦ (y,x')`.
  have a := h₁.keep h₂.start
  -- Swap components (call-free): `(y,x') ↦ (x',y)`.
  have a' := (a.post (@Prod.swap V U') Easy.exchange).out_eq (w := fun i => (x' i, y i)) (fun _ => rfl)
  -- Right ribbon on the pair, left component parked: `(x',y) ↦ (y',y)`.
  have b := h₂.keep h₁.finish
  -- Sequence left then right, then swap back: `(y',y) ↦ (y,y')`.
  exact ((join a' b).post (@Prod.swap V' V) Easy.exchange).out_eq
    (w := fun i => (y i, y' i)) (fun _ => rfl)

#print axioms join
#print axioms joinPair
end
end AdaptiveTape.NativeSite.AstraMint.StrokeJoin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
