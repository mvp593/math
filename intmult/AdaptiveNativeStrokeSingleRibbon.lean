/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePaid
import AdaptiveNativeAstraGatesEntries

/-! `ReadyMint.paidOne` generalized from `Layer` to a bare `Ribbon`, at an
arbitrary varying index type `I` with `a : I → Index H`, where the live row
at each prefix `k` and its letter may differ from those at any other prefix
with the same stroke.  The job at `k` is built directly from `(x k, w k)`,
so the source is the actual address of that entry and the output is the
actual next row's code.  Exactly the singleton's plates calls lie between. -/
namespace AdaptiveTape.NativeSite.AstraMint.SingleRibbon

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group
open NativeSite.AstraMint AstraPivot.Physical

noncomputable section

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (e : ℕ)

/-- Reindexing a `Ribbon` along any map of index types, composing every
cost and call function with the map.  This introduces no paid stroke. -/
theorem Ribbon.comp {I J X Y : Type} [Codec X] [Codec Y]
    {E : I → ℕ} {E' : J → ℕ} {x : I → X} {y : I → Y} {t : I → List Packet}
    {a : J → I} (h : Ribbon E x y t) (hE : ∀ j, E' j = E (a j)) :
    Ribbon E' (fun j => x (a j)) (fun j => y (a j)) (fun j => t (a j)) := by
  obtain ⟨⟨Ks, hs⟩, ⟨Kf, hf⟩, s, ht, ⟨Kc, hc⟩⟩ := h
  let s' : FrameStage J (fun j => send (x (a j))) (fun j => send (y (a j))) := {
    cmd := s.cmd
    calls := fun j => s.calls (a j)
    work := fun j => s.work (a j)
    cells := fun j => s.cells (a j)
    stack := fun j => s.stack (a j)
    run := fun j parent env time data depth ih deck base room =>
      s.run (a j) parent env time data depth ih deck base room }
  refine ⟨⟨Ks, fun j => by rw [hE j]; exact hs (a j)⟩,
    ⟨Kf, fun j => by rw [hE j]; exact hf (a j)⟩, s', fun j => ht (a j),
    ⟨Kc, fun j => by rw [hE j]; exact hc (a j)⟩⟩

/-- The one chronological job at prefix `k`: row `x k`, one move from
`w k`.  Its validity is exactly the singleton entry's validity. -/
def singleJob {I : Type} (a : I → ReadyMint.Index H)
    (x : (k : I) → Slice.Cell H (a k).i)
    (w : (k : I) → Letter H (a k).i) (k : I) :
    Walk.Job (H.clock.radices.job (a k).i) :=
  ⟨x k, [Wing.move (reserve_eq H (a k).i) (w k)], by
    have hv := (Slice.entry H (a k).i (x k) (w k)).valid
    unfold Slice.entry at hv
    simpa using hv⟩

/-- Singleton `Visits` over the arbitrary index type `I`: one job at every
prefix, with the row and letter actually reached there. -/
def singleVisits {I : Type} (a : I → ReadyMint.Index H)
    (x : (k : I) → Slice.Cell H (a k).i)
    (w : (k : I) → Letter H (a k).i) :
    Walk.Visits H.clock.radices (fun k => (a k).i) where
  rows k := [singleJob H a x w k]
  bound k := by
    have hp := Slab.positive H.clock.radices (a k).i
    simp; omega

private theorem singleRaw {I : Type} (a : I → ReadyMint.Index H)
    (x : (k : I) → Slice.Cell H (a k).i)
    (w : (k : I) → Letter H (a k).i) (k : I) :
    (singleVisits H a x w).raw k =
      [Program.addresses (a k).i (Slice.entry H (a k).i (x k) (w k))] := by
  simp only [Walk.Visits.raw, Walk.Visits.input, singleVisits, singleJob,
    Walk.emit, Walk.bare, Walk.tick, Program.addresses, Slice.entry]
  rfl

private theorem singleOut {I : Type} (a : I → ReadyMint.Index H)
    (x : (k : I) → Slice.Cell H (a k).i)
    (w : (k : I) → Letter H (a k).i) (k : I) :
    ((singleVisits H a x w).output k).flatten =
      (Slice.next H (a k).i (x k) (w k)).code := by
  simp only [Walk.Visits.output, singleVisits, singleJob, Walk.run, Slice.next,
    Walk.answer, Walk.perform, List.map_singleton, List.flatten_singleton,
    List.foldl_cons, List.foldl_nil]

/-- One paid stroke as a bare `Ribbon` (not a `Layer`), over an arbitrary
index type `I` with `a : I → Index H`.  At each `k` the source is the actual
address of the singleton entry from `(x k, w k)` and the output is
`(next H (a k).i (x k) (w k)).code`, the chronological row reached by that
very entry.  The trace is the singleton's plates call list. -/
theorem paidRibbon {I : Type} (a : I → ReadyMint.Index H)
    (x : (k : I) → Slice.Cell H (a k).i)
    (w : (k : I) → Letter H (a k).i) :
    Ribbon (fun k => ReadyMint.budget parameter e (a k).i)
      (fun k => ((ReadyMint.score H).context (a k).i,
        [Program.addresses (a k).i (Slice.entry H (a k).i (x k) (w k))]))
      (fun k => (Slice.next H (a k).i (x k) (w k)).code)
      (fun k => (singleVisits H a x w).calls k) := by
  have h := (singleVisits H a x w).ribbon e
  have hsrc : (fun k : I => (H.clock.radices.context (a k).i,
        (singleVisits H a x w).raw k)) =
      (fun k => ((ReadyMint.score H).context (a k).i,
        [Program.addresses (a k).i (Slice.entry H (a k).i (x k) (w k))])) := by
    funext k
    rw [singleRaw H a x w k]
    rfl
  rw [hsrc] at h
  exact (h.post List.flatten Easy.flatten).out_eq (fun k => singleOut H a x w k)

#print axioms Ribbon.comp
#print axioms paidRibbon

end
end AdaptiveTape.NativeSite.AstraMint.SingleRibbon
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
