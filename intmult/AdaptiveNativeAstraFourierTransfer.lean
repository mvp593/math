/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTurn
import AdaptiveNativeAstraFourierMatrix

/-! The bidirectional `BoundedTask` that presents an encoded check sheet
in check-major flat order on a single panel, and undoes that transpose.
No header is replicated by assumption. The two unary rulers are sufficient. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
noncomputable section
set_option maxHeartbeats 1000000

structure Transfer where
  cutoff : ℕ
  parameter : ℕ
  j : StrideStage cutoff parameter
  hm : 2 ≤ m j
  hJ : J j = rows (m j) * capacity (m j)
  k : Fin (m j)
  a : (batch j hm).Sheet
  ha : (batch j hm).Rectangular a
  enc : E × E → Word
  w : ℕ
  hw : FitsWord j hm a enc w

namespace Transfer
open NativeSite.AstraMint
variable (t : Transfer)

abbrev B := batch t.j t.hm
abbrev short := t.B.thin
abbrev long := Space t.j t.hm
abbrev panelJob := job t.j t.hm t.hJ t.k t.a t.ha t.enc t.w t.hw

def data (b : Bool) := bif b then crossed t.j t.hm t.k t.a else t.a

def localTape (b : Bool) := localRecords t.j t.hm (t.data b) t.enc

def field (b : Bool) := matrix t.j t.hm (pack t.j t.hm (t.data b)) t.enc

theorem shape (b : Bool) : t.B.Rectangular (t.data b) := by
  cases b
  · exact t.ha
  · exact fun r d => t.ha r (t.B.swaps.Q t.k d)

theorem bounded (b : Bool) : FitsWord t.j t.hm (t.data b) t.enc t.w := by
  cases b
  · exact t.hw
  · exact fun r d => t.hw r (t.B.swaps.Q t.k d)

theorem field_bound (b : Bool) (i : Fin t.short) (u : Fin t.long) :
    Code.size (t.field b i u) ≤ blockSize 1 (2*t.w+1) := by
  have h := words_bound t.j t.hm (t.data b) (t.shape b) t.enc t.w (t.bounded b) (flat t.j t.hm (i,u))
  simp only [words,Function.comp_apply,relabel,Equiv.trans_apply,Equiv.symm_apply_apply] at h
  simp only [field,matrix,size_cons,size_nil,size_word,blockSize]
  omega

theorem long_pos : 0 < t.long := Nat.mul_pos (Nat.mul_pos t.B.pre (capacity_pos _)) t.B.post

theorem short_pos : 0 < t.short := Batch.physical_thin_pos t.j t.hm

variable {I : Type} (v : I → Transfer)

theorem to_chart (hw : Dom (fun i => (v i).short) (fun i => (v i).w)) :
    Fast (fun i => (v i).short) (fun i => (v i).long * (v i).short)
      (fun i => (tally (v i).short,(v i).localTape false))
      (fun i => (v i).panelJob.sheet.raw.2.2.2.2) := by
  let f := fun i => (v i).field false
  have h := (Turn.encoded (R := fun i => (v i).short) (P := fun i => (v i).long) f
    (fun i => (v i).short_pos) (fun i => (v i).long_pos) hw (fun i => (v i).field_bound false)).1
  have e : Narrow.outer f = (fun i => (v i).localTape false) :=
    funext (fun i => matrix_input _ _ _ ((v i).shape false) _)
  rw [e] at h
  exact h.eq (fun i => matrix_tape (v i).j (v i).hm (pack _ _ (v i).a) (v i).enc)

theorem from_chart (hw : Dom (fun i => (v i).short) (fun i => (v i).w)) :
    Fast (fun i => (v i).short) (fun i => (v i).long * (v i).short)
      (fun i => ((tally (v i).short,tally (v i).long),(v i).panelJob.sheet.result))
      (fun i => (v i).localTape true) := by
  let f := fun i => (v i).field true
  have h := (Turn.encoded (R := fun i => (v i).short) (P := fun i => (v i).long) f
    (fun i => (v i).short_pos) (fun i => (v i).long_pos) hw (fun i => (v i).field_bound true)).2
  have e (i : I) : (Narrow.inner f i).flatten = (v i).panelJob.sheet.result := by
    let q := v i
    refine Eq.trans (matrix_tape q.j q.hm (pack q.j q.hm (q.data true)) q.enc) ?_
    rw [panelJob,job_output,exchange_eq]
    rfl
  simp only [e] at h
  exact h.eq (fun i => matrix_input _ _ _ ((v i).shape true) _)

#print axioms to_chart
#print axioms from_chart
end Transfer
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
