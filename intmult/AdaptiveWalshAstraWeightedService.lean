/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedColumn
import AdaptiveWalshRepairHeaderSetup

/-! Service one pair of columns with its own spectral sign. Generate all
solve counters and the Hermite repair header from unary k and that sign;
report the actual polynomial charge rather than replacing k with W. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open VisitSplice
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
noncomputable section
set_option maxHeartbeats 1250000

abbrev Request := (ℕ × Word) × WalshMomentSlice × WalshMomentSlice
abbrev Packet := (Tally × Word) × WalshMomentSlice × WalshMomentSlice
abbrev Reply := List HermiteFraction × List HermiteFraction

def packet (r : Request) : Packet := ((tally r.1.1,r.1.2),r.2)
def call (r : Request) : (ℕ × Word) × WalshLocalCheckInput :=
  (r.1,walshCheckCounters r.1.1,r.2)
def answer (part : Bool) (r : Request) : Reply := walshLocalCheckSolve part (call r)

def header (r : Request) := (generatedWalshRepairHeader r.1,tally (walshRepairChecks r.1.1))
def payload (r : Request) := (generatedWalshRepairHeader r.1,(call r).2)

structure Price where
  a : ℕ
  d : ℕ
  b : ℕ
  e : ℕ
  c : ℕ
  f : ℕ

def pay (z : Price) (r : Request) :=
  z.a * (walshWireScale r.1.1+1)^z.d + z.b * (walshWireScale r.1.1+1)^z.e +
  z.c * (walshRepairRowsScale r.1 + size (call r).2 + 1)^z.f +
  size (packet r) + size (header r) + size (payload r) + 1

theorem service (part : Bool) : ∃ z : Price, BoundedTask (pay z) (pay z)
    (fun r => send (packet r)) (fun r => send (answer part r)) := by
  obtain ⟨a,d,setup⟩ := generatedWalshRepairHeader_setup
  obtain ⟨t,⟨e,b,hb⟩,counters⟩ := walshCheckCounters_task
  obtain ⟨c,f,solve⟩ := walshLocalCheckSolve_bounded part
  refine ⟨⟨a,d,b,e,c,f⟩,?_⟩
  have dup : Easy (fun p : Packet => (p.1,p.1.1,p.2)) := by fun_prop
  have drop : Easy (fun p : (PackedRepairHeader × Tally) × Tally × WalshMomentSlice × WalshMomentSlice =>
      (p.1.1,p.2)) := by fun_prop
  let rest (r : Request) := (tally r.1.1,r.2)
  let mid (r : Request) := (header r,rest r)
  have h₁ := (BoundedTask.of_time dup).on packet
  have h₂ := (setup.on fun r : Request => r.1).left (fun r => send (rest r))
  have h₃ := (BoundedTask.of_time drop).on mid
  have h₄ := (((BoundedTask.of_time counters).on fun r : Request => r.1.1).left
      (fun r => send r.2)).right (fun r => send (generatedWalshRepairHeader r.1))
  have run := (((h₁.compose h₂).compose h₃).compose h₄).compose (solve.on call)
  refine run.bound 8 8 ?_ ?_
  all_goals
    intro r
    have h := hb r.1.1
    have h₅ : size (rest r) = size (tally r.1.1) + size r.2 + 1 := size_prod _
    have h₆ : size (packet r) = size (tally r.1.1) + size r.1.2 + 1 + size r.2 + 1 := by
      simp only [packet,size_prod]
    have h₇ : size (mid r) = size (header r) + size (rest r) + 1 := size_prod _
    have h₈ : size (header r) = size (generatedWalshRepairHeader r.1) +
        size (tally (walshRepairChecks r.1.1)) + 1 := size_prod _
  · change size (packet r) + (a*(walshWireScale r.1.1+1)^d+size r.1.2) + size (mid r) +
      (size (generatedWalshRepairHeader r.1)+t r.1.1) +
      c*(walshRepairRowsScale r.1 + size (call r).2 + 1)^f + 1 ≤ _
    simp only [pay]; omega
  · change max (max (max (max (size (packet r)+size (packet r))
      (a*(walshWireScale r.1.1+1)^d+size r.1.2+size (rest r))) (size (mid r)+size (mid r)))
      (size (tally r.1.1)+t r.1.1+size r.2+size (generatedWalshRepairHeader r.1)))
      (size (payload r)+c*(walshRepairRowsScale r.1 + size (call r).2 + 1)^f) + 1 ≤ _
    simp only [pay]; omega

/-- One call at a time, so only the largest call's private arena is live. -/
def peakPay (z : Price) (rs : List Request) := (rs.map (pay z)).foldr max 0

theorem pay_le_peak (z : Price) (rs : List Request) (r : Request) (h : r ∈ rs) :
    pay z r ≤ peakPay z rs := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem stream (part : Bool) : ∃ z : Price,
    let io (rs : List Request) := size (rs.map packet)+size (rs.map (answer part))
    BoundedTask (fun rs => io rs + rs.length*peakPay z rs)
      (fun rs => io rs + peakPay z rs)
      (fun rs => send (rs.map packet)) (fun rs => send (rs.map (answer part))) := by
  obtain ⟨z,run⟩ := service part
  refine ⟨z,?_⟩
  intro io
  have task := boundedRowMapEncoded (id : List Request → List Request) packet (answer part)
    (pay z) (pay z) (peakPay z)
    (run.on (fun q : (rs : List Request) × Fin rs.length => q.1[q.2.val])) (pay_le_peak z)
  refine task.mono ?_ (fun _ => le_rfl)
  intro rs
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j ∈ Finset.range rs.length, peakPay z rs := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < rs.length := Finset.mem_range.mp hj
      simp only [id,List.getElem?_eq_getElem hj',Option.map_some,Option.getD_some]
      exact pay_le_peak z rs _ (List.getElem_mem hj')
    _ = _ := by simp

#print axioms service
#print axioms stream
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
