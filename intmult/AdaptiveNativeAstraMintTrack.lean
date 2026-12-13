/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeOpenFold
import AdaptiveNativeMatrixMint

/-! Compile a numbered fold into an actual OpenFold chain. The generated
public ticket list is independent of all accumulator values. -/
namespace AdaptiveTape.NativeSite.AstraMint.Track
open NativeAstraChart.OpenFold
set_option maxHeartbeats 600000
variable {X I S Y : Type} {n : ℕ}

def trace (tag : S → Fin n → I) (f : S → ℕ → S) : S → List (Fin n) → List I
  | _,[] => []
  | z,q::l => tag z q :: trace tag f (f z q.val) l

def line (tag : S → Fin n → I) (f : S → ℕ → S) (z : S) := trace tag f z (List.finRange n)

variable (tag : S → Fin n → I) (f : S → ℕ → S) (z : S)

theorem valid (store : S → Y) {x y : I → Y}
    (hin : ∀ z i, x (tag z i) = store z) (hout : ∀ z i, y (tag z i) = store (f z i.val)) :
    Chain x y (store z) (line tag f z) (store ((List.range n).foldl f z)) := by
  rw [← NativePairLoop.finRange_map_val]
  unfold line
  generalize List.finRange n = l
  induction l generalizing z with
  | nil => exact .nil _
  | cons i l ih =>
    rw [trace,List.map_cons,List.foldl_cons,← hin z i]
    refine .cons (tag z i) ?_
    rw [hout]; exact ih _

theorem tickets (ticket : I → X) (t : Fin n → X) (h : ∀ z i, ticket (tag z i) = t i) :
    (line tag f z).map ticket = List.ofFn t := by
  rw [List.ofFn_eq_map]; unfold line
  generalize List.finRange n = l
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => rw [trace,List.map_cons,List.map_cons,h,ih]

theorem from_line {a : I} (h : a ∈ line tag f z) : ∃ z i, a = tag z i := by
  unfold line at h
  generalize List.finRange n = l at h
  induction l generalizing z with
  | nil => simp [trace] at h
  | cons i l ih =>
    rw [trace,List.mem_cons] at h
    exact h.elim (fun e => ⟨z,i,e⟩) (fun g => ih _ g)

theorem length : (line tag f z).length = n := by
  have h := congrArg List.length (tickets tag f z (fun _ => ()) (fun _ => ()) (fun _ _ => rfl))
  simpa only [List.length_map,List.length_ofFn] using h

#print axioms valid
#print axioms tickets
#print axioms from_line
end AdaptiveTape.NativeSite.AstraMint.Track
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
