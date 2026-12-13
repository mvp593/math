/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPath

/-! A list of distinct dynamic walks, not one global walk on all labels.
The two open binders are independent: map over rows, fold over slots. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeStrideGather InterchangeFrameExec Layout
noncomputable section
set_option maxHeartbeats 800000
variable {cutoff parameter : ℕ} {j : StrideStage cutoff parameter}

structure Job (j : StrideStage cutoff parameter) where
  row : Row j
  plan : List (Move j)
  small : plan.length ≤ a j

abbrev wire := List Tick × TapeBuffer
abbrev compile (h : slack j) (d : Job j) := make h d.row d.plan
abbrev emit (d : Job j) : wire := (d.plan.map tick,d.row.code)
abbrev run (h : slack j) (d : Job j) := (answer h d.row d.plan).code
abbrev demands (h : slack j) (d : Job j) := asks h d.row d.plan
abbrev pathMap := Stream.mapStage (x := payload) (y := fun q => q.finish)
  (openCmd (cutoff := cutoff) (parameter := parameter))

def stage (h : slack j) : FrameStage (List (Job j)) (fun l => send (l.map emit))
    (fun l => send (l.map (run h))) :=
  let s := pathMap (cutoff := cutoff) (parameter := parameter)
  let r : FrameStage (List (Job j))
      (fun l => send ((l.map (compile h)).map payload))
      (fun l => send ((l.map (compile h)).map OpenFold.Path.finish)) := {
    cmd := s.cmd
    calls l := s.calls (l.map (compile h))
    work l := s.work (l.map (compile h))
    cells l := s.cells (l.map (compile h))
    stack l := s.stack (l.map (compile h))
    run l := s.run (l.map (compile h)) }
  let h₁ : ∀ l : List (Job j), send (l.map emit) = send ((l.map (compile h)).map payload) := by
    intro l; rw [List.map_map]; exact congrArg send (List.map_congr_left (fun d _ => (input h d.row d.plan).symm))
  let h₂ : ∀ l : List (Job j), send ((l.map (compile h)).map OpenFold.Path.finish) = send (l.map (run h)) :=
    fun l => by rw [List.map_map]; rfl
  (r.castInput h₁).castOutput h₂

theorem actual (h : slack j) (l : List (Job j)) :
    (stage h).calls l = Batch.calls h (l.flatMap (demands h)) := by
  change (l.map (compile h)).flatMap openCmd.calls = _
  unfold Batch.calls
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    exact congrArg (· ++ _) (trace h b.row b.plan)

theorem number (h : slack j) (l : List (Job j)) : (l.flatMap (demands h)).length ≤ l.length * a j := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add ((len h b.row b.plan).le.trans b.small) ih

abbrev price (q : Path cutoff parameter) := Stream.bill (x := payload) (y := OpenFold.Path.finish) openCmd q

theorem one_cost : ∃ K : ℕ, ∀ (j : StrideStage cutoff parameter) (h : slack j) (d : Job j),
    price (compile h d) ≤ K*((a j+1)*rate j) := by
  obtain ⟨C,hC⟩ := budget (cutoff := cutoff) (parameter := parameter)
  refine ⟨100*(54*C),fun j h d => ?_⟩
  let q := compile h d
  let b := OpenFold.budget (ticket := order) (x := x) (y := y) Batch.one q.schedule q.finish
  have hi : size (q.schedule.map order) + size q.start ≤ b :=
    OpenFold.size_bound (ticket := order) Batch.one q.valid
  have hb : 10 + size q.finish ≤ b := Nat.le_add_right _ _
  have hc : openCmd.localCost q = 50*b := OpenFold.cost Batch.one q
  have he : b ≤ C*((a j+1)*rate j) := (hC j h d.row d.plan).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ d.small)))
  change 100*(size (q.schedule.map order,q.start) + size q.finish + openCmd.localCost q + 1) ≤ _
  rw [size_prod,hc,Nat.mul_assoc,Nat.mul_assoc 54]; dsimp only; omega

theorem price_all : ∃ K : ℕ, ∀ (j : StrideStage cutoff parameter) (h : slack j) (l : List (Job j)),
    (stage h).localCost l + size (l.map emit) + size (l.map (run h)) ≤
      K*(l.length*((a j+1)*rate j)+1) := by
  obtain ⟨C,hC⟩ := one_cost (cutoff := cutoff) (parameter := parameter)
  refine ⟨2*C+21,fun j h l => ?_⟩
  let s := l.map (compile h)
  have hin : l.map emit = s.map payload := by
    unfold s; rw [List.map_map]; exact List.map_congr_left (fun d _ => (input h d.row d.plan).symm)
  have hout : l.map (run h) = s.map OpenFold.Path.finish := by unfold s; rw [List.map_map]; rfl
  have hc : (stage h).localCost l = 11+(s.map price).sum := Stream.cost openCmd s
  have hb : size (s.map payload) + size (s.map OpenFold.Path.finish) ≤ 10+(s.map price).sum :=
    Stream.budget_bound openCmd s
  have hv : (s.map price).sum ≤ C*(l.length*((a j+1)*rate j)) := by
    unfold s; clear hin hout hc hb s
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.add_comm (C*_)]
      exact Nat.add_le_add (hC j h d) ih
  rw [hin,hout,hc,Nat.mul_add (2*C+21),Nat.mul_one,Nat.add_mul,Nat.mul_assoc 2]; omega

#print axioms stage
#print axioms actual
#print axioms number
#print axioms price_all
end
end AdaptiveTape.NativeAstraChart.Slab.Walk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
