/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveRun
import OAI.Computability.NearSquareRoot.BoundedProduct

/-! # Uniform native repair with the shift table generated, not supplied

A `Request` stores only the two tallies m,p, one length-m spectral sign
word and the two singleton-record banks. `Request.task` includes generation
of the binary field, shift bank, odd extension, check weights, exceptional
positions, predictor, both solves, both weighted lifts and projection.
Its time and space are polynomial in R, uniformly over all eligible data.
This is the per-frequency arithmetic task, not a spectral routing claim. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLabelWire.Repair.Data NativeGood NativeLiveFrame.Radices
set_option maxHeartbeats 1700000

/-- `m ≤ R` for the shift bank. -/
theorem arity_rows {m : ℕ} (hm : 2 ≤ m) : m ≤ rows m := by
  have hl : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  exact (Nat.le_pow_clog (by decide : 1 < 2) m).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))

theorem table_size (q : Query) : size (table q.val) ≤ 4 * (rows q.val + 1)^2 := by
  have hm := arity_rows q.property
  have ht := table_eq q
  dsimp only at ht
  rw [ht]
  refine (size_list_le _ (2*q.val+1) ?_).trans ?_
  · intro i hi; rw [List.getElem_ofFn,size_word,List.length_ofFn]
  · rw [List.length_ofFn,← pow_mul]
    change rows q.val * (2*q.val+1+1)+1 ≤ _
    nlinarith

/-- Prefix a polynomial row task by `NativeGood.table_task`. -/
theorem withTable {I A B : Type} [Codec A] [Codec B] (q : I → Query) (x : I → A)
    {f : List Word × A → B} (hf : Poly f)
    (hx : Dom (fun i => rows (q i).val) (fun i => size (x i))) :
    ∃ C e : ℕ,
      let cost (i : I) := C * (rows (q i).val + 1)^e
      BoundedTask cost cost (fun i => send (tally (q i).val,x i))
        (fun i => send (f (table (q i).val,x i))) := by
  let R i := rows (q i).val
  let z i := (table (q i).val,x i)
  obtain ⟨C,e,ht⟩ := table_task
  have left := (ht.on q).left (fun i => send (x i))
  have h₁ : Dom R (fun i => C * (R i + 1)^e) := ⟨e,C,fun _ => le_rfl⟩
  have htable : Dom R (fun i => size (table (q i).val)) := ⟨2,4,fun i => table_size (q i)⟩
  have hz : Dom R (fun i => size (z i)) := by
    simpa only [z,size_prod] using (htable.add hx).add (Dom.const R 1)
  obtain ⟨t,h₂,task⟩ := hf.on (q := z) hz
  obtain ⟨k,L,hL⟩ := ((h₁.add hx).add hz).add h₂
  refine ⟨L,k,?_⟩
  have both := left.compose (BoundedTask.of_time task)
  refine both.mono ?_ ?_
  · intro i; exact le_trans (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _)
      (hL i)
  · intro i
    change max (C*(R i+1)^e + size (x i)) (size (z i)+t i) ≤ _
    exact le_trans (by omega : _ ≤ C*(R i+1)^e + size (x i) + size (z i) + t i) (hL i)

noncomputable section

/-- One spectral address, with arbitrary PX, X. The typed data determine a
physical input containing no metadata, solves or shift words. -/
structure Request where
  m : ℕ
  hm : 2 ≤ m
  p : ℕ
  prime : p.Prime
  odd : 2 < p
  small : p ≤ m+2
  σ : Fin m → ZMod 2
  px : Fin (rows m) → ZMod p
  x : Fin (rows m) → ZMod p

namespace Request
variable (a : Request)

instance : Fact a.p.Prime := ⟨a.prime⟩

def ζ : IsPrimitiveRoot (-1 : Extension a.p a.m) 2 := IsPrimitiveRoot.neg_one a.p a.odd.ne'

def query : Query := ⟨a.m,a.hm⟩
def data : Checks := (residueBuffer a.px,residueBuffer a.x)
def payload := (tally a.p,signs a.σ,a.data)
def wire := (tally a.m,a.payload)
def result := spectral (table a.m,a.payload)

theorem bank_size (x : Fin (rows a.m) → ZMod a.p) :
    size (residueBuffer x) ≤ rows a.m * (2*a.p+4+1)+1 := by
  have h := size_list_le (residueBuffer x) (2*a.p+4) (by
    intro i hi
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show (residueBuffer x)[i] ∈
      List.ofFn (fun i => [Carry.born (x i).val]) from List.getElem_mem hi)
    rw [← hj,size_cons,size_nil,size_word]
    have := Carry.birthLen (x j).val; have := ZMod.val_lt (x j); omega)
  rwa [residueBuffer_length] at h

theorem payload_size : size a.payload ≤ 40*(rows a.m + 1)^2 := by
  have h := arity_rows a.hm
  have hp := a.small
  have hb := a.bank_size a.px
  have hc := a.bank_size a.x
  simp only [payload,data,size_prod,size_tally,tally_length,size_word,signs,List.length_ofFn]
  nlinarith [Nat.mul_le_mul_left (rows a.m) (hp.trans (Nat.add_le_add_right h 2))]

theorem task : ∃ C e : ℕ,
    let cost (a : Request) := C * (rows a.m + 1)^e
    BoundedTask cost cost (fun a => send a.wire) (fun a => send a.result) :=
  withTable query payload spectral_poly ⟨2,40,payload_size⟩

def inputX := algebraMap (ZMod a.p) (Extension a.p a.m) ∘ a.x
def inputPX := algebraMap (ZMod a.p) (Extension a.p a.m) ∘ a.px

def view (u : Setup a.p a.m) := u.slice a.hm a.ζ a.σ a.inputX

/-- Required only for spectral correctness, never for execution. -/
def Intertwined (u : Setup a.p a.m) : Prop := a.inputPX = (a.view u).pred * a.inputX

theorem result_eq (u : Setup a.p a.m) (ha : a.Intertwined u) :
    a.result = (residueBuffer (u.P.coord ∘ (a.view u).z),residueBuffer (u.P.coord ∘ (a.view u).fz)) := by
  apply u.spectral_correct a.hm a.ζ a.σ a.inputX a.data
  rw [pairVec,data,u.P.read_residues,u.P.read_residues]
  exact Prod.ext ha rfl

theorem projected (u : Setup a.p a.m) (ha : a.Intertwined u) :
    pairVec u.P.d u.P.α (rows a.m) a.result =
      (u.P.π ∘ (a.view u).z,u.P.π ∘ (a.view u).fz) := by
  rw [a.result_eq u ha,pairVec,u.P.read_residues,u.P.read_residues]; rfl
end Request
end

#print axioms withTable
#print axioms Request.task
#print axioms Request.result_eq
#print axioms Request.projected
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
