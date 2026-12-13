/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShapeRead

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code
noncomputable section
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 512

abbrev Sign := Tally × Tally × Tally × Tally × Tally
abbrev Scalar := Tally × Tally × (Tally × Tally) × Tally × Tally × Tally
abbrev Dispatch := (Sign ⊕ Scalar) ⊕ (Scalar ⊕ Scalar)
abbrev Tall := Tally × Tally × Tally × Tally × Tally
abbrev Context := Tally × Tally × Tally
abbrev DecodeInput := Context × Tall

def tall (x : Values) : Tall := (x.1,x.2.1,tally x.2.2.1,tally x.2.2.2.1,tally x.2.2.2.2)

def sign (x : DecodeInput) : Sign := (x.1.1,x.1.2.1,x.2.2.2.1,x.1.2.2,x.2.2.2.2.1)

def scalar (x : DecodeInput) : Scalar :=
  (x.1.1,x.1.2.1,(x.2.2.2.2.2,x.2.2.1),x.2.2.2.1,x.1.2.2,x.2.2.2.2.1)

def matchesTag (j : ℕ) (x : DecodeInput) := decide (x.2.1.length = j)

def decode (x : DecodeInput) : Dispatch :=
  bif matchesTag 0 x then .inl (.inl (sign x)) else
  bif matchesTag 1 x then .inl (.inr (scalar x)) else
  bif matchesTag 2 x then .inr (.inl (scalar x)) else .inr (.inr (scalar x))

private theorem byTag (j : ℕ) {f g : DecodeInput → Dispatch} (hf : Easy f) (hg : Easy g) :
    Easy (fun x => bif matchesTag j x then f x else g x) := by
  have h : Easy (fun x : DecodeInput => (x.2.1,tally j)) := by fun_prop
  have t : Easy (matchesTag j) := by
    unfold matchesTag
    simpa using h.compose Iter.linked
  exact (t.pair Easy.identity).compose (Easy.ifst hg hf)

/-- The final dispatch takes linear, not polynomial, time in the expanded tallies. -/
theorem decode_easy : Easy decode := by
  have hs : Easy sign := by unfold sign; fun_prop
  have hc : Easy scalar := by unfold scalar; fun_prop
  exact byTag 0 ((hs.compose Easy.leftSum).compose Easy.leftSum)
    (byTag 1 ((hc.compose Easy.rightSum).compose Easy.leftSum)
      (byTag 2 ((hc.compose Easy.leftSum).compose Easy.rightSum)
        ((hc.compose Easy.rightSum).compose Easy.rightSum)))

#print axioms decode_easy
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
