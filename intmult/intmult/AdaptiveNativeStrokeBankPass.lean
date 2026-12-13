/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankKeys
import AdaptiveNativeStrokeMintBank

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group.Slice StrokeMinor.Control ReadyMint StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 512

private theorem paidExpansion {X Y : Type} [Codec X] [Codec Y]
    {x : BankJob → X} {y : BankJob → Y}
    {g : Tally × Tally × Core → X} (hg : Poly g)
    (eq : ∀ u : BankJob, g (planHeader (fullJob u.H u.i)) = x u)
    (run : Fast R V (fun u => ((u.ctx,u.regs),x u)) y) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
      NativeAstraChart.Pass (budget t e) h.clock.radices.context (fun i => y ⟨c,t,⟨h⟩,i⟩) := by
  obtain ⟨a,ha⟩ := mintBank hg
  obtain ⟨b,hb⟩ := workingRequest run
  refine ⟨a+b,?_⟩
  filter_upwards [ha] with t ht
  filter_upwards [ht] with c hc
  intro h
  let w : WidePacket c → BankJob := fun i => ⟨c,t,⟨h⟩,i⟩
  have out := hb h id w (fun _ => le_rfl) (fun _ => le_rfl)
  have pre : NativeAstraChart.Pass (budget t a) h.clock.radices.context
      (fun i => (((w i).ctx,(w i).regs),x (w i))) :=
    (hc h).eq (fun i => congrArg (Prod.mk ((w i).ctx,(w i).regs)) (eq (w i)))
  exact (NativeAstraChart.Pass.promote (w := id) pre (Nat.le_add_right a b)).trans
    (NativeAstraChart.Pass.promote (w := id) out (Nat.le_add_left b a))

/-- Produce all actual issue lists in the precise input format of rankDrive. -/
theorem bankPass {D : BankJob → Type} (l : ∀ u, List (D u))
    (rank : ∀ u, D u → Tally) (move : ∀ u, D u → u.op)
    (len : Dom R (fun u => (l u).length))
    (tags : Fits (fun z : Sigma D => z.1.R) (fun z => z.1.V) (fun z => rank z.1 z.2))
    {g : Tally × Tally × Core → List (Tally × List (List (Tally × Tally) × List StrokeMinor.Shape.Header))}
    (hg : Poly g) (eq : ∀ u : BankJob, g (planHeader (fullJob u.H u.i)) =
      (l u).map fun d => (rank u d,(u.script (move u d)).map u.controlOf)) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
      NativeAstraChart.Pass (budget t e) h.clock.radices.context (fun i =>
        let u : BankJob := ⟨c,t,⟨h⟩,i⟩
        (l u).map fun d => (rank u d,(u.script (move u d)).map (NativeAstraChart.Slab.Wing.Group.Slice.issue u.H (key u.H) u.i))) := by
  exact paidExpansion hg eq (bankKeys (D := D) id l rank move len tags)

#print axioms bankPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
