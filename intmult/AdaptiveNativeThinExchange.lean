/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinPayload
import AdaptiveNativeAstraChartDispatch

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
section
variable {I X Y : Type} [Codec X] [Codec Y] {R N : I → ℕ}
  {x : I → X} {y : I → Y} {a b c : I → Tree}

private theorem convert {t E : I → ℕ} (h : NativeAstraChart.Fits E t) (k : Cost R N E) :
    Cost R N t := by
  obtain ⟨C,hC⟩ := h
  exact ((k.add (Cost.const _ _ 1)).times C).mono hC

private theorem closed (h : Fast R N x y) :
    ∃ r : FrameStage I (fun i => send (x i)) (fun i => send (y i)),
      (∀ i, r.calls i = []) ∧ Cost R N r.localCost := by
  obtain ⟨d,t⟩ := h
  exact ⟨FrameStage.ofBoundedTask t,fun _ => rfl,
    convert (NativeAstraChart.paid_stage t) (Cost.clock R N d)⟩

private theorem seq {r : FrameStage I a b} {s : FrameStage I b c}
    (h : Cost R N r.localCost) (k : Cost R N s.localCost) : Cost R N (r.seq s).localCost :=
  ((h.add k).add (Cost.const _ _ 2)).mono (FrameStage.seq_localCost _ _)

private theorem openSheet {u : I → NativeAstraChart.Sheet}
    (h : Fast R N x (fun i => (u i).raw)) (hp : Cost R N (fun i => (u i).packetCost)) :
    ∃ r : FrameStage I (fun i => send (x i)) (fun i => send (u i).result),
      (∀ i, r.calls i = [(u i).child]) ∧ Cost R N r.localCost := by
  obtain ⟨d,t⟩ := h
  let E i := bill R N d i + (u i).packetCost
  have ht : NativeAstraChart.Pass E x (fun i => (u i).raw) :=
    t.mono (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _)
  have hc : NativeAstraChart.Fits E (fun i => (u i).packetCost) :=
    (NativeAstraChart.Fits.budget E).mono (fun _ => Nat.le_add_left _ _)
  obtain ⟨r,trace,cost⟩ := NativeAstraChart.Sheet.dispatch (v := u) ht hc
  exact ⟨r,trace,convert cost ((Cost.clock _ _ _).add hp)⟩

/-- Park the original state once across the exchange. The postpass receives
both the actual child reply and the original state, never a supplied pair. -/
theorem exchange {u : I → NativeAstraChart.Sheet}
    (front : Fast R N x (fun i => (u i).raw))
    (back : Fast R N (fun i => ((u i).result,x i)) y)
    (hp : Cost R N (fun i => (u i).packetCost)) :
    ∃ r : FrameStage I (fun i => send (x i)) (fun i => send (y i)),
      (∀ i, r.calls i = [(u i).child]) ∧ Cost R N r.localCost := by
  obtain ⟨r,tr,hr⟩ := closed (Fast.easy front.start (Easy.identity.pair Easy.identity))
  obtain ⟨s,ts,hs⟩ := openSheet (u := u) front hp
  obtain ⟨t,tt,ht⟩ := closed back
  let a := s.onLeft (fun i => send (x i))
  have hin : Cost R N (fun i => size (x i)) := front.start
  have hout : Cost R N (fun i => size (u i).result) := Fits.easy back.start Easy.fst
  have ha : Cost R N a.localCost :=
    ((((hs.add hin).add hin).add hout).add (Cost.const _ _ 100)).mono (s.onLeft_localCost _)
  refine ⟨(r.seq a).seq t,fun i => ?_,seq (seq hr ha) ht⟩
  change (r.calls i ++ s.calls i) ++ t.calls i = _
  rw [tr,ts,tt,List.nil_append,List.append_nil]

end

namespace Event
variable {dir : Bool}

/-- Only local preprocessing and postprocessing remain around the real child. -/
theorem script (front : Fast R N (input (b := dir)) (fun e => e.sheet.raw))
    (back : Fast R N (fun e : Event dir => (e.sheet.result,e.input)) output)
    (hp : Cost R N (fun e : Event dir => e.sheet.packetCost)) : Nonempty (Script dir) := by
  obtain ⟨s,trace,cost⟩ := exchange (u := sheet) front back hp
  refine ⟨⟨s,?_,?_,?_⟩⟩
  · intro e q hq; rw [trace,List.mem_singleton] at hq; subst q; exact e.short
  · obtain ⟨K,hK,h⟩ := charge dir
    refine ⟨K,hK,fun e => ?_⟩
    rw [trace,List.map_singleton,List.sum_singleton]; exact h e
  · have hin : Cost R N (fun e : Event dir => size e.edge.ticket + size e.edge.input) := by
      apply Cost.mono front.start
      intro e; rw [input,size_prod]; exact Nat.le_succ _
    exact (((((hin.add cost).add (Cost.const _ _ 1)).times 100).add (Cost.const _ _ 10)).add back.finish)

#print axioms script
end Event
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
