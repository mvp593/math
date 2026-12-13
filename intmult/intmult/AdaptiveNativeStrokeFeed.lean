/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGrid
import AdaptiveNativeStrokeDivide
import AdaptiveNativeStrokeDose
import AdaptiveNativeStrokeCap
import AdaptiveNativeAstraTriPerm

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFeed
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open AstraTri
noncomputable section
set_option maxHeartbeats 700000
variable {A I X : Type} [Codec A] [Codec X]

def skip (d : Dose A) := StrokeDose.stride d.source d.axis d.f d.G
def copies (d : Dose A) := d.before / (2^d.f * skip d)

private theorem split (d : Dose A) (hg : 0 < d.G) :
    0 < copies d ∧ 0 < skip d ∧ copies d * 2^d.f * skip d = d.before := by
  obtain ⟨q,hq,hs,he⟩ := StrokeDivide.dose_exists_eq d hg
  change 0 < skip d at hs
  change q * 2^d.f * skip d = d.before at he
  have h : copies d = q := by
    unfold copies
    rw [← he, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos (by positivity) hs)]
  rw [h]; exact ⟨hq,hs,he⟩

private theorem table (d : Dose A) : offsets d.controls =
    List.ofFn (fun u : Fin d.before => tally ((d.coeff.val * ((u.val / skip d) % 2^d.f)) % 2^d.f)) := by
  unfold offsets
  apply congrArg List.ofFn
  funext u
  rw [StrokeDose.controls_eq, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod]
  rfl

variable (d : I → Dose A) {x : I → X}

/-- No table or shifted bank is supplied. All live records are moved by the
actual feed permutation from the flat bank and scalar dimensions. -/
theorem run (hm : ∀ i, 2 ≤ (d i).m) (hg : ∀ i, 0 < (d i).G)
    (a : Fast (Dose.R ∘ d) (Dose.N ∘ d) x (fun i => tally (copies (d i))))
    (b : Fast (Dose.R ∘ d) (Dose.N ∘ d) x (fun i => tally (skip (d i))))
    (key : Fast (Dose.R ∘ d) (Dose.N ∘ d) x (fun i => (tally (2^(d i).f), tally (d i).coeff.val)))
    (data : Fast (Dose.R ∘ d) (Dose.N ∘ d) x (fun i =>
      bare (d i).before (2^(d i).f) (d i).afterCount (d i).x)) :
    Fast (Dose.R ∘ d) (Dose.N ∘ d) x (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  -- Only use the geometric inequalities, not the auxiliary logarithm bound.
  -- The slot width can be arbitrarily larger than the encoded word size.
  let wide (i : I) : Dose A := { d i with
    R := max (d i).R (d i).f
    size_le := fun j => ((d i).size_le j).trans (le_max_left _ _) }
  obtain ⟨cap,_,_,_,four,_⟩ := AstraMintStrokeCap.stroke_cap_cost wide hm hg (fun _ => le_max_right _ _)
  have small : Cost (Dose.R ∘ d) (Dose.N ∘ d) (fun i => (2 ^ (d i).f)^4) :=
    (Cost.vol _ _).mono four
  have h := StrokeGrid.grid (fun i => (split (d i) (hg i)).1)
    (fun i => (split (d i) (hg i)).2.1) (fun i => show 0 < 2^(d i).f by positivity)
    (fun i => (d i).coeff.val_lt) (fun i => (split (d i) (hg i)).2.2) cap small a b key
  exact (data.pair (h.eq (fun i => (table (d i)).symm))).thenDo (Dose.whole.on d)

#print axioms run
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
