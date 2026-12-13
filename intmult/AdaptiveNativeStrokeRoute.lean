/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRun
import AdaptiveNativeStrokeStream

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {X : Type} [Codec X]
  (tag : ∀ i, Atom H i → X) {e : ℕ}

private theorem flattenPaid (i : WidePacket cutoff) {D : Type} (l : List D)
    (a : D → List (EntryRow H i)) :
    l.flatMap (fun j => paidCalls i (singles H i (a j))) =
      paidCalls i (singles H i (l.flatMap a)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    simp only [paidCalls,singles,List.flatMap_append]

/-- All destinations of one route are processed in the very order used by
`replay`. Its input contains the selected source rows, never the replies. -/
theorem routeTimeline (h : Prepares H tag e) {I : Type} (w : I → WidePacket cutoff)
    {D : I → Type} (l : ∀ j, List (D j)) (x : ∀ j, D j → Cell H (w j))
    (op : ∀ j, D j → Instr H (w j)) {C d K b : ℕ}
    (hn : ∀ j a, (explicit H (w j) (op j a)).length ≤ C * (W parameter (w j)+1)^d)
    (hl : ∀ j, (l j).length ≤ K * (W parameter (w j)+1)^b) :
    Ribbon (fun j => budget parameter (b+(d+e)) (w j))
      (fun j => (l j).map (fun a => ((explicit H (w j) (op j a)).map (tag (w j)),(x j a).code)))
      (fun j => (l j).map (fun a => (walk H (w j) (x j a) (explicit H (w j) (op j a))).code))
      (fun j => paidCalls (w j) (singles H (w j)
        ((l j).flatMap (fun a => entries H (w j) (x j a) (explicit H (w j) (op j a)))))) := by
  let jobs := fun j => (l j).map (fun a => (⟨j,a⟩ : Sigma D))
  have r := runTimeline H tag e h (fun u : Sigma D => w u.1) (fun u => x u.1 u.2)
    (fun u => explicit H (w u.1) (op u.1 u.2)) (C := C) (d := d) (fun u => hn u.1 u.2)
  have len : NativeAstraChart.Fits (fun j => budget parameter (b+(d+e)) (w j))
      (fun j => (jobs j).length * (budget parameter (d+e) (w j)+1)) := by
    apply loopPrice w (C := K) (d+e)
    intro j; simpa only [jobs,List.length_map] using hl j
  have run := r.stream (D := fun j => budget parameter (d+e) (w j)) jobs (by
    intro j u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact le_rfl) len
  simp only [jobs,List.map_map,List.flatMap_map,Function.comp_def] at run
  simp_rw [← flattenPaid]
  exact run

#print axioms routeTimeline
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
