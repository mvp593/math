/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPacketAdapter
import ChartBatch

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

def walshCheckStreamInput (p : WalshCheckSolveInput) :=
  (generatedWalshRepairHeader (walshCheckKey p), (p.2.1,p.2.2))

def walshCheckStreamScale (p : WalshCheckSolveInput) :=
  walshRepairRowsScale (walshCheckKey p) + size (p.2.1,p.2.2) + size (walshCheckStreamInput p)

/-- One command solves each prepared local entry once and emits both lists.
The encoded input stream contains the local ABI, not copies of source packets. -/
theorem walshCheckSolveStream_bounded (part : Bool) :
    ∃ C e : ℕ,
      let I := { p : List WalshCheckSolveInput × ℕ // ∀ r ∈ p.1, walshCheckStreamScale r ≤ p.2 }
      let input (p : I) := p.val.1.map walshCheckStreamInput
      let output (p : I) := p.val.1.map (walshCheckSolve part)
      let b (p : I) := (C+1)*(p.val.2+1)^(e+1)
      BoundedTask (fun p => size (input p) + size (output p) + p.val.1.length*b p)
        (fun p => size (input p) + size (output p) + b p)
        (fun p => send (input p)) (fun p => send (output p)) := by
  obtain ⟨C,e,call⟩ := walshCheckSolve_bounded part
  refine ⟨C,e,?_⟩
  let I := { p : List WalshCheckSolveInput × ℕ // ∀ r ∈ p.1, walshCheckStreamScale r ≤ p.2 }
  let rows (p : I) := p.val.1
  let t (r : WalshCheckSolveInput) := C*(walshRepairRowsScale (walshCheckKey r)+size (r.2.1,r.2.2)+1)^e
  let s (r : WalshCheckSolveInput) := size (walshCheckStreamInput r) + t r
  let b (p : I) := (C+1)*(p.val.2+1)^(e+1)
  have fit (p : I) (r : WalshCheckSolveInput) (hr : r ∈ rows p) : s r ≤ b p := by
    have h := p.property r hr
    unfold walshCheckStreamScale at h
    have h1 : walshRepairRowsScale (walshCheckKey r)+size (r.2.1,r.2.2)+1 ≤ p.val.2+1 := by omega
    have h2 : (p.val.2+1)^e ≤ (p.val.2+1)^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : p.val.2+1 ≤ (p.val.2+1)^(e+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p.val.2+1) (show 1 ≤ e+1 by omega)
    unfold s t b
    rw [Nat.add_mul,one_mul]
    have h4 := Nat.mul_le_mul_left C ((Nat.pow_le_pow_left h1 e).trans h2)
    omega
  have run := boundedRowMapEncoded rows walshCheckStreamInput (walshCheckSolve part) t s b
    (call.on (fun p : (i : I) × Fin (rows i).length => (rows p.1)[p.2.val])) fit
  refine run.mono ?_ (fun _ => le_rfl)
  intro p
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j ∈ Finset.range (rows p).length, b p := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [List.getElem?_eq_getElem hj']
      exact (Nat.le_add_left ..).trans (fit p _ (List.getElem_mem hj'))
    _ = _ := by simp [rows,b]

#print axioms walshCheckSolveStream_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
