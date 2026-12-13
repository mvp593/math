/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartLeafRun
import AdaptiveNativeAstraChartMap

/-! Batch any number of real, independently selected label-row callbacks.
This is the actual ordered `FrameStage`, not a list of charge estimates. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeStrideGather InterchangeFrameExec Layout
noncomputable section
set_option maxHeartbeats 680000
variable {cutoff parameter : ℕ} {j : StrideStage cutoff parameter}

structure Demand (j : StrideStage cutoff parameter) where
  l : Loc j
  r : Loc j
  x : Fin (cells j * (src j).w) → Word
  bound : ∀ k, (x k).length ≤ wordCap (m j)

namespace Demand
variable (h : slack j) (a : Demand j)

def leaf : Leaf cutoff parameter := ⟨j,h,a.l,a.r,a.x,a.bound⟩

def child := (a.leaf h).sheet.child

def action : Equiv.Perm (Fin (cells j * (src j).w)) := extendPerm (panel h a.l a.r).perm (src j).w

def result := serialize (a.x ∘ a.action h)

abbrev Request := (Tally × Tally) × TapeBuffer

def request : Request := ((tally a.l.val,tally a.r.val),serialize a.x)

def issue (z : Compact × Request) : Leaf.Wire := ((z.1,z.2.1),z.2.2)

theorem issue_easy : Easy issue := by unfold issue; fun_prop

theorem issue_eq : issue (compact j,a.request) = (a.leaf h).wire := rfl

theorem contract : (a.child h).n * m j ≤ (src j).n := width_drop _

theorem smaller : 0 < (a.child h).n ∧ (a.child h).n < (src j).n := ⟨width_pos _,width_lt _⟩

theorem request_le : size a.request ≤ size (a.leaf h).wire := by
  change size (tally a.l.val,tally a.r.val) + size (serialize a.x) + 1 ≤
    size (compact j) + size (tally a.l.val,tally a.r.val) + 1 + size (serialize a.x) + 1
  omega

theorem result_le : size (a.result h) ≤ 16 * rate j := by
  let v : Leaf cutoff parameter := ⟨j,h,a.l,a.r,a.x ∘ a.action h,fun _ => a.bound _⟩
  exact v.buffer
end Demand

namespace Batch

abbrev one : FrameStage (Leaf cutoff parameter) (fun v => send v.wire) (fun v => send v.sheet.result) :=
  Leaf.run.choose

def wire (h : slack j) (l : List (Demand j)) : List Leaf.Wire :=
  l.map (fun a => (a.leaf h).wire)

def responses (h : slack j) (l : List (Demand j)) : List TapeBuffer :=
  l.map (Demand.result h)

def calls (h : slack j) (l : List (Demand j)) : List Packet :=
  l.map (Demand.child h)

def execute (h : slack j) : FrameStage (List (Demand j)) (fun l => send (wire h l))
    (fun l => send (responses h l)) :=
  let s := Stream.mapStage (one (cutoff := cutoff) (parameter := parameter))
  let r : FrameStage (List (Demand j))
      (fun l => send ((l.map (Demand.leaf h)).map Leaf.wire))
      (fun l => send ((l.map (Demand.leaf h)).map (fun v => v.sheet.result))) := {
    cmd := s.cmd
    calls l := s.calls (l.map (Demand.leaf h))
    work l := s.work (l.map (Demand.leaf h))
    cells l := s.cells (l.map (Demand.leaf h))
    stack l := s.stack (l.map (Demand.leaf h))
    run l := s.run (l.map (Demand.leaf h)) }
  let h₁ : ∀ l : List (Demand j), send (wire h l) = send ((l.map (Demand.leaf h)).map Leaf.wire) :=
    fun l => by rw [List.map_map]; rfl
  let h₂ : ∀ l : List (Demand j), send ((l.map (Demand.leaf h)).map (fun v => v.sheet.result)) = send (responses h l) :=
    fun l => by rw [List.map_map]; rfl
  (r.castInput h₁).castOutput h₂

theorem trace (h : slack j) (l : List (Demand j)) : (execute h).calls l = calls h l := by
  change (l.map (Demand.leaf h)).flatMap one.calls = _
  have ho (v : Leaf cutoff parameter) : one.calls v = [v.sheet.child] := Leaf.run.choose_spec.1 v
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.flatMap_cons,ho,ih]; rfl

theorem raw_cost : ∃ K : ℕ, ∀ (j : StrideStage cutoff parameter) (h : slack j) (a : Demand j),
    Stream.bill one (a.leaf h) ≤ K * rate j := by
  obtain ⟨C,hC⟩ := (Leaf.run (cutoff := cutoff) (parameter := parameter)).choose_spec.2
  obtain ⟨B,hB⟩ := Leaf.wire_paid (cutoff := cutoff) (parameter := parameter)
  refine ⟨100*(B*2+16+C*2+1),fun j h a => ?_⟩
  have h₁ : size (a.leaf h).wire ≤ B*(rate j+1) := hB _
  have h₂ : one.localCost (a.leaf h) ≤ C*(rate j+1) := hC _
  have h₃ := a.result_le h
  have hp : rate j + 1 ≤ 2*rate j := by have := (one_le j).trans (paid _); omega
  have h₄ := h₁.trans (Nat.mul_le_mul_left _ hp); have h₅ := h₂.trans (Nat.mul_le_mul_left _ hp)
  change 100*(size (a.leaf h).wire + size (a.result h) + one.localCost (a.leaf h) + 1) ≤ _
  rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc B,Nat.mul_assoc C]
  apply Nat.mul_le_mul_left; omega

theorem priced : ∃ K : ℕ, ∀ (j : StrideStage cutoff parameter) (h : slack j) (l : List (Demand j)),
    (execute h).localCost l + size (wire h l) + size (responses h l) +
      size (l.map Demand.request) ≤ K * (l.length * rate j + 1) := by
  obtain ⟨C,hC⟩ := raw_cost (cutoff := cutoff) (parameter := parameter)
  refine ⟨C*4+30,fun j h l => ?_⟩
  have he : (execute h).localCost l = 11 + ((l.map (Demand.leaf h)).map (Stream.bill one)).sum :=
    Stream.cost one (l.map (Demand.leaf h))
  rw [he]; clear he
  induction l with
  | nil => simp [wire,responses]
  | cons a l ih =>
    have ha := a.request_le h
    have hb := hC j h a
    have hc : size (a.leaf h).wire + size (a.result h) + 1 ≤ Stream.bill one (a.leaf h) := by
      change _ ≤ 100*(size (a.leaf h).wire + size (a.result h) + one.localCost (a.leaf h) + 1)
      omega
    change 11 + _ + size ((a.leaf h).wire :: wire h l) + size (a.result h :: responses h l) + _ ≤ _
    rw [List.map_cons,List.map_cons,List.sum_cons,size_cons,size_cons,List.map_cons,size_cons,
      List.length_cons,Nat.succ_mul l.length,show l.length * rate j + rate j + 1 = l.length * rate j + 1 + rate j by omega,
      Nat.mul_add (C*4+30) (l.length * rate j + 1),Nat.add_mul (C*4) 30 (rate j),Nat.mul_comm C 4,Nat.mul_assoc 4 C (rate j)]
    rw [Nat.mul_comm C 4] at ih
    omega

#print axioms trace
#print axioms priced
end Batch
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
