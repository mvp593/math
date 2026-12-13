/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePhysical
import AdaptiveWalshAstraAgendaSupply
import AdaptiveWalshAstraAgendaSelect

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open DigitPacking Filter PhysicalWalsh.GatherProgram
open FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Matrix
open SynchronizedLayers.ScheduleProgram FixedLayerTickets
open AstraPredict
noncomputable section
set_option maxHeartbeats 1400000

/-- The agenda supplies the same rounded rows accepted by the recursive
command. The program, wiring and reachability predicate are all shared. -/
structure Routes where
  ok : Node → Prop
  wires : (i : Route.Active ok) → AstraWeighted.Wiring (Route.parent i)
  good : ∀ i : Route.Active ok, Route.Good (Route.parent i) i.val.k
  op : Cmd
  L : ℕ
  ordinary : ∀ i, AstraPredict.Routes.Valid ((wires i).circuit i.val.x) i.val.x op L
  output : ∀ i, ((wires i).circuit i.val.x).answer i.val.x = i.val.y
  children : ∀ i, ∀ n ∈ AstraPredict.Routes.physical ((wires i).circuit i.val.x) i.val.x, ok n
  point : AstraWeighted.Wiring.PointWork Route.parent wires (fun i => i.val.x)
  bottom : Terminal 0 ok
  supply : AstraWeighted.Script.Available ok

private theorem restrict_step {ok : Node → Prop} {cmd : Cmd} {K : ℕ}
    (h : Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd) (k₀ : ℕ) :
    Node.Step (fun n => ok n ∧ k₀ ≤ n.k) (Node.fundedM K) (Node.fundedD K) cmd := by
  intro n hn hl
  obtain ⟨qs,work,order,valid,run⟩ := h n hn.1 hl
  refine ⟨qs,work,order,?_,run⟩
  intro j hj
  obtain ⟨v,_,e⟩ := Parent.Ordered.child order hj
  have eq : j.node.k = n.k := (congrArg Site.k e).symm
  exact ⟨valid j hj,eq.symm ▸ hn.2⟩

open AstraWeighted.Script in
theorem Routes.rows (r : Routes) {padFrom : ℕ}
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) :
    ∃ K, ∀ k₀, ∃ ok cmd, Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd ∧ Terminal k₀ ok ∧
      ∀ᶠ extra : ℕ in atTop, ∀ w : ℕ,
      widthGuard 2 (CoprimeBox.eventually_valid.choose + extra) ≤ w →
      ∀ (v : Directory w) (dir : Bool)
        (pos : Fin (directedPlan (dir,tally (addressBits w))).length)
        (x : FixedCandidate.Array w), working v x →
        ∃ d, RowSpec ok k₀ (addressBits w) (walshBits v dir pos.val pos.isLt) x d := by
  have mid := AstraWeighted.Wiring.strokeMiddle Route.parent r.wires (fun i => i.val.x) r.point
  obtain ⟨N,K,cmd,step⟩ := AstraPredict.Routes.strokePhysical r.ok r.op r.L
    (fun i => (r.wires i).circuit i.val.x) r.good r.ordinary r.output r.children mid
  refine ⟨K,fun k₀ => ⟨_,cmd,restrict_step step k₀,?_,(r.supply.rows pad (max N k₀)).mono ?_⟩⟩
  · intro n hn hz
    exact ⟨hn.2,(r.bottom n hn.1.1 hz).2⟩
  · intro extra row w hw v dir pos x hx
    obtain ⟨d,hin,hj,herr⟩ := row w hw v dir pos x hx
    refine ⟨d,hin,?_,herr⟩
    intro j
    obtain ⟨hk,hσ,hnode⟩ := hj j
    obtain ⟨hN,hk₀⟩ := max_le_iff.mp hk
    exact ⟨hk₀,hσ,⟨hnode,hN⟩,hk₀⟩

#print axioms Routes.rows
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
