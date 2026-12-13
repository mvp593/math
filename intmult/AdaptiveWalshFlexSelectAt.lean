/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIncidence
import AdaptiveWalshFlexEntries

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Digits Tests
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
variable {X : Type} {P : X → Parent} {r : Regime X} {f : (i : X) → Rect (P i).k}

theorem label_at (b : Environment r P) (v : (i : X) → WalshFilmLabel (P i).k)
    (key : r.Has (fun i => Gather.key (v i))) : r.Has (fun i => encode (v i)) := by
  have text : r.Has (fun i => chart (2*walshHalfLabels (P i).k) (walshAlphabetExponent (P i).k)) :=
    (b.atWidth Mint.labelLength).pair ((b.atWidth Mint.alphabet).pair (b.atWidth Mint.letters))
  simp_rw [← decode_eq]
  exact (text.pair key).thenDo decode_poly

theorem select_at (b : Environment r P) (frame : r.Has (fun i => fixedFrame (f i)))
    (v : (i : X) → WalshFilmLabel (P i).k) (key : r.Has (fun i => Gather.key (v i))) (s : Bool) :
    r.Has (fun i => decide (if s then v i ∈ bitSources (f i).val else v i ∈ bitTargets (f i).val)) := by
  have eq i := Bool.eq_iff_iff.mpr (show accepts s (fixedFrame (f i),encode (v i)) = true ↔
      decide (if s then v i ∈ bitSources (f i).val else v i ∈ bitTargets (f i).val) = true by
    rw [decide_eq_true_eq]; exact accepts_fixed (f i) (v i) s)
  simp_rw [← eq]
  exact (frame.pair (label_at b v key)).thenDo (accepts_poly s)

#print axioms select_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
