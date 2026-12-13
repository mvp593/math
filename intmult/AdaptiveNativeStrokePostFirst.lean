/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFeedRequest
import AdaptiveNativeStrokePostLeft

namespace AdaptiveTape.NativeSite.AstraMint.StrokePostFirst
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
open AdaptiveTape.NativeSite.AstraTri
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512

/- Chords 03 §4-5 and 04 §1: a plain left-post (`.post j (scalarFirst a c)`)
atom is executed as the `.inr j` stroke-feed injection.  Undo is proved
generically FIRST, before any specialized use: for every `p k f m`, axis
`a`, pair index `j` and coefficient `c`,
`(gatePostLeft j a c).undo = gatePostLeft j a (-c)`.

Shortcut (no new sigma, no `bankRun`): instantiate the existing
`StrokeFeed.feedRequest` at source `.inr j`.  By
`gatePostLeft_step_inject` at `-c` together with the generic undo, the
two gates have *pointwise equal* `undo.step` functions (not equal gate
constructors: `.post (scalarFirst ..)` versus `.feedPair ..`).  Both are
call-free, so `Slice.advance` reduces to `Slice.free`, whose row
`x.x ∘ Slice.pull t` depends on `t` only through `t.undo.step`; hence the
two advanced cells are equal as functions through `Slice.pull`/`Row.x`.
All parameters `H i x j ax c` vary; nothing is hardcoded. -/

/-- Generic undo of the left scalar post gate, proved before any use:
negating the coefficient inverts `(gatePostLeft j a c)`. -/
theorem gatePostLeft_undo {p k f m : ℕ} (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) :
    (StrokePostLeft.gatePostLeft j a c).undo
      = StrokePostLeft.gatePostLeft j a (-c) := by
  show AstraPivot.Gate.post j (-(StrokePostLeft.scalarFirst a c))
      = AstraPivot.Gate.post j (StrokePostLeft.scalarFirst a (-c))
  congr 1
  apply AddMonoidHom.ext
  intro z
  simp only [StrokePostLeft.scalarFirst_apply, AddMonoidHom.neg_apply]
  rw [show (-c) * z.1 = -(c * z.1) by rw [neg_mul], neg_smul]

/-- Pointwise equality (not constructor equality) of the undo steps of
the left post gate and the `.inr j` injection, via the generic undo at
`c` and `gatePostLeft_step_inject` at `-c`. -/
theorem undo_step_eq {p k f m : ℕ} (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) (z : AstraPivot.Addr p k (2 ^ f) m) :
    (StrokePostLeft.gatePostLeft j a c).undo.step z
      = (inject (.inr j) a c).undo.step z := by
  rw [gatePostLeft_undo]
  exact StrokePostLeft.gatePostLeft_step_inject j a (-c) z

/-- The advanced cells for the left post gate and for the `.inr j`
injection coincide: both calls are `[]`, so both advances are `free`,
and `Slice.pull` sees only the pointwise-equal undo step. -/
theorem advance_gatePostLeft_eq_inject {cutoff parameter : ℕ}
    (H : Ready cutoff parameter) (i : WidePacket cutoff) (x : Cell H i)
    (j : Fin (m (Jb H i)))
    (a : AstraPivot.Axis (Mod (parameter := parameter) i) (k parameter i))
    (c : ZMod (2 ^ f (Jb H i))) :
    advance H i x (StrokePostLeft.gatePostLeft j a c)
      = advance H i x (inject (.inr j) a c) := by
  have hg : (StrokePostLeft.gatePostLeft j a c).calls = [] := rfl
  have hi : (inject (.inr j) a c).calls = [] := rfl
  have h1 : advance H i x (StrokePostLeft.gatePostLeft j a c)
      = free H i (StrokePostLeft.gatePostLeft j a c) x := by rw [advance, hg]
  have h2 : advance H i x (inject (.inr j) a c)
      = free H i (inject (.inr j) a c) x := by rw [advance, hi]
  rw [h1, h2]
  unfold free
  congr 1
  funext z
  simp only [Function.comp_apply, pull]
  rw [undo_step_eq j a c ((index H i).symm z).2.2.2]

/-- Generic `Pass` request for the post-first left dose: `StrokeFeed.
feedRequest` at source `.inr j`, rewritten by the pointwise undo-step
equality above.  The index, Ready clock `H`, packet `w`, cell `x`, pair
index `src`, axis `ax` and coefficient `c` all vary. -/
theorem postFirstRequest :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j))
      (src : ∀ j, Fin (m (Jb H (w j))))
      (ax : ∀ j, AstraPivot.Axis (Mod (parameter := parameter) (w j)) (k parameter (w j)))
      (c : ∀ j, ZMod (2 ^ f (Jb H (w j)))),
      NativeAstraChart.Pass (fun j => budget parameter d (w j))
        (fun j => StrokeFeed.Injection.input
          ⟨cutoff, parameter, ⟨H⟩, w j, x j, .inr (src j), ax j, c j⟩)
        (fun j => (advance H (w j) (x j)
          (StrokePostLeft.gatePostLeft (src j) (ax j) (c j))).code) := by
  obtain ⟨d, hd⟩ := StrokeFeed.feedRequest
  refine ⟨d, ?_⟩
  intro cutoff parameter H J w x src ax c
  have hpass := hd H w x (fun j => .inr (src j)) ax c
  exact hpass.eq (fun j => congrArg Row.code
    (advance_gatePostLeft_eq_inject H (w j) (x j) (src j) (ax j) (c j)).symm)

#print axioms gatePostLeft_undo
#print axioms undo_step_eq
#print axioms advance_gatePostLeft_eq_inject
#print axioms postFirstRequest
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostFirst
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
