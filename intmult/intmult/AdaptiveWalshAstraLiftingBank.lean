/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingFull
import ChartBatch
import OAI.Computability.NearSquareRoot.PrecisionCartesian

/-! All physical columns. Broadcast the two rulers just once, then use
the bounded map with the private site ticket reused between columns. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 550000

namespace Site
abbrev Packet := (Tally × Tally) × List Dusk.Pair
def packet (s : Site) : Packet := ((tally (bits s.k),tally s.k),s.marks)

theorem packet_size (s : Site) : size s.packet ≤ 404*s.ticket := by
  have h := s.input_size
  simp only [input,base,packet,size_prod] at h ⊢; omega

theorem all_size (s : Site) : size s.allResults ≤ 400*s.ticket := by
  have h := s.result_bound (List.finRange _) (by simp)
  rwa [allResults,List.ofFn_eq_map]

theorem packet_task : BoundedTask budget ticket (fun s => send s.packet) (fun s => send s.allResults) := by
  have prep : Easy (fun p : Packet => (p.1.1,p.1.2,p.2)) := by fun_prop
  have run := (BoundedTask.of_time (prep.on packet)).compose full
  refine run.bound 500 1000 ?_ ?_ <;> intro s
  all_goals
    have h : s.ticket ≤ s.budget := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := s.packet_size
    have e : (send s.packet).count = size s.packet := rfl
    omega
end Site

structure Rack where
  k : ℕ
  narrow : walshShiftCount k ≤ k
  m : ℕ
  f : Fin m → Fin (walshRepairChecks k) → Record k

namespace Rack
variable (r : Rack)

def site (i : Fin r.m) : Site := ⟨r.k,r.narrow,r.f i⟩
def rows := List.ofFn r.site
def rate := (walshShiftCount r.k+1)*(r.k+1)
def peak := (r.m+1)*r.rate
def time := (walshShiftCount r.k+1)*r.peak
def request := r.rows.map Site.packet
def output := r.rows.map Site.allResults

theorem uniform (s : Site) (h : s ∈ r.rows) : s.ticket = r.rate ∧ s.budget = (walshShiftCount r.k+1)*r.rate := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact ⟨rfl,rfl⟩

theorem count : r.rows.length = r.m := List.length_ofFn

theorem bounds : 0 < r.rate ∧ r.rate ≤ r.peak ∧ r.peak ≤ r.time :=
  ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

theorem mass {X : Type} [Codec X] (g : Site → X) (h : ∀ s, size (g s) ≤ 404*s.ticket) :
    size (r.rows.map g) ≤ 405*r.peak := by
  have u (l : List Site) (hl : ∀ s ∈ l, s ∈ r.rows) :
      size (l.map g) ≤ 405*(l.length*r.rate)+1 := by
    induction l with
    | nil => simp [size_nil]
    | cons s l ih =>
      have e := h s
      rw [(r.uniform s (hl s List.mem_cons_self)).1] at e
      have z := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      have := r.bounds.1
      rw [List.map_cons,size_cons,List.length_cons,Nat.succ_mul l.length,Nat.mul_add]; omega
  have t := u r.rows (fun _ h => h)
  rw [count] at t
  have := r.bounds.1
  rw [peak,Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega

theorem total : (∑ j ∈ Finset.range r.rows.length, (r.rows[j]?.map Site.budget).getD 0) ≤ r.time := by
  have h := Finset.sum_le_sum (s := Finset.range r.rows.length)
    (f := fun j => (r.rows[j]?.map Site.budget).getD 0)
    (g := fun _ => (walshShiftCount r.k+1)*r.rate) (by
      intro i hi
      have x := Finset.mem_range.mp hi
      rw [getElem?_pos r.rows i x]; exact (r.uniform _ (List.getElem_mem x)).2.le)
  apply h.trans
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,count,Nat.mul_left_comm,time,peak]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem scan : BoundedTask time peak (fun r => send r.request) (fun r => send r.output) := by
  have run := boundedRowMapEncoded rows Site.packet Site.allResults Site.budget Site.ticket rate
    (Site.packet_task.on (fun p : (r : Rack) × Fin r.rows.length => p.1.rows[p.2.val]))
    (fun r s h => (r.uniform s h).1.le)
  refine run.bound 820 820 ?_ ?_
  all_goals
    intro r
    obtain ⟨_,a,b⟩ := r.bounds
    have x := r.mass Site.packet Site.packet_size
    have y := r.mass Site.allResults (fun s => (s.all_size).trans (Nat.mul_le_mul_right _ (by decide)))
    have t := r.total
    omega

#print axioms scan
#print axioms total
end Rack
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
