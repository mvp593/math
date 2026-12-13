/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeOpenFold
import AdaptiveNativeAstraChartDispatch

/-! Open commands with exact ordered recursive traces. The tariff covers
local time, peak storage and frame depth; child costs remain untouched. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeAstraChart InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 500000
variable {I J X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
  {E F : I → ℕ} {x : I → X} {y : I → Y} {z : I → Z} {t : I → List Packet}


structure Ribbon (E : I → ℕ) (x : I → X) (y : I → Y) (t : I → List Packet) : Prop where
  start : NativeAstraChart.Fits E (fun i => size (x i))
  finish : NativeAstraChart.Fits E (fun i => size (y i))
  term : ∃ s : FrameStage I (fun i => send (x i)) (fun i => send (y i)),
    (∀ i, s.calls i = t i) ∧ NativeAstraChart.Fits E s.localCost

namespace Ribbon

theorem closed (h : Pass E x y) : Ribbon E x y (fun _ => []) :=
  ⟨h.counts.1,h.counts.2,FrameStage.ofBoundedTask h,fun _ => rfl,paid_stage h⟩

theorem reprice (h : Ribbon E x y t) (e : NativeAstraChart.Fits F E) : Ribbon F x y t := by
  obtain ⟨s,ht,hp⟩ := h.term
  have aux {a : I → ℕ} (b : NativeAstraChart.Fits E a) : NativeAstraChart.Fits F a := by
    obtain ⟨K,k⟩ := b; exact (e.succ.scale K).mono k
  exact ⟨aux h.start,aux h.finish,s,ht,aux hp⟩

theorem move (h : Ribbon E x y t) (l : Pass E y z) : Ribbon E x z t := by
  obtain ⟨s,ht,hp⟩ := h.term
  refine ⟨h.start,l.counts.2,s.seq (FrameStage.ofBoundedTask l),?_,paid_seq hp (paid_stage l)⟩
  intro i; exact (List.append_nil (s.calls i)).trans (ht i)

theorem load (h : Ribbon E y z t) (l : Pass E x y) : Ribbon E x z t := by
  obtain ⟨s,ht,hp⟩ := h.term
  exact ⟨l.counts.1,h.finish,(FrameStage.ofBoundedTask l).seq s,ht,paid_seq (paid_stage l) hp⟩

theorem post (h : Ribbon E x y t) (f : Y → Z) (hf : Easy f) : Ribbon E x (fun i => f (y i)) t :=
  h.move (Pass.easy h.finish f hf)

theorem pre (h : Ribbon E y z t) (f : X → Y) (hf : Easy f) (hx : NativeAstraChart.Fits E (fun i => size (x i)))
    (he : ∀ i, f (x i) = y i) : Ribbon E x z t := h.load ((Pass.easy hx f hf).eq he)

theorem out_eq (h : Ribbon E x y t) {w : I → Y} (he : ∀ i, y i = w i) : Ribbon E x w t := funext he ▸ h

theorem keep (h : Ribbon E x y t) (hz : NativeAstraChart.Fits E (fun i => size (z i))) :
    Ribbon E (fun i => (x i,z i)) (fun i => (y i,z i)) t := by
  obtain ⟨s,ht,hp⟩ := h.term
  refine ⟨((h.start.add hz).succ).mono (fun i => (size_prod _).le),
    ((h.finish.add hz).succ).mono (fun i => (size_prod _).le),s.onLeft (fun i => send (z i)),ht,?_⟩
  exact ((((hp.add hz).add h.start).add h.finish).add (NativeAstraChart.Fits.const _ 100)).mono
    (s.onLeft_localCost (fun i => send (z i)))

#print axioms move
#print axioms keep
end Ribbon
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
