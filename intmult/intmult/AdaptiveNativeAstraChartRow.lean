/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartSigned
import AdaptiveNativeAstraChartBridge
import AdaptiveNativeAstraChartIssue

/-! Strictly one label, variable singleton words bounded by the prime
mint width. Every field operation is the existing paired scalar scan, and
the recursive permutation is the actual chart of the occupied physical row. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeTileInject NativeStrideGather NativeFieldZmod Layout
noncomputable section
set_option maxHeartbeats 680000
variable {cutoff parameter : ℕ}

abbrev Col (j : StrideStage cutoff parameter) := Fin (cells j * (src j).w)

structure Modulus (j : StrideStage cutoff parameter) where
  p : Word
  pos : 0 < value p
  width : p.length ≤ mintWidth (m j)

structure Row (j : StrideStage cutoff parameter) where
  x : Col j → Word
  width : ∀ i, (x i).length ≤ mintWidth (m j)

namespace Row
variable {j : StrideStage cutoff parameter}
variable (u v : Row j) (P : Modulus j) (h : slack j) (k : Fin (m j))

abbrev code := serialize u.x

def atF (p : ℕ) (i : Col j) : ZMod p := wordValZ p (u.x i)

theorem code_read (p : ℕ) (i : Col j) : Sweep.read p u.code i.val = u.atF p i :=
  Sweep.read_word _ _ _

theorem widen (i : Col j) : (u.x i).length ≤ wordCap (m j) := (u.width _).trans (wordCap_lo _)

def demand (l r : Loc j) : Demand j := ⟨l,r,u.x,u.widen⟩

def permute (l r : Loc j) : Row j := ⟨u.x ∘ act h l r,fun _ => u.width _⟩

def q := u.permute h (main j k) (main j k)

theorem read_q (p : ℕ) (i : Col j) :
    (u.q h k).atF p i = u.atF p (act h (main j k) (main j k) i) := rfl

theorem size_le (h : slack j) : size u.code ≤ 16*rate j := by
  let z : Leaf cutoff parameter := ⟨j,h,main j ⟨0,m_pos j⟩,main j ⟨0,m_pos j⟩,u.x,u.widen⟩
  exact z.buffer

def zeros : Row j := ⟨fun _ => [],fun _ => Nat.zero_le _⟩

def nulls (b : TapeBuffer) : TapeBuffer := b.map (fun _ => [[]])

theorem nulls_easy : Easy nulls := (Easy.const _).mapping

theorem nulls_eq : nulls u.code = (zeros (j := j)).code := by
  simp only [nulls,code,serialize,List.map_ofFn,Function.comp_def]; rfl

theorem zero_read (p : ℕ) (i : Col j) : zeros.atF p i = 0 := by
  change ((0:ℕ):ZMod p) = 0; exact Nat.cast_zero

def accumulator (minus : Bool) := if minus then zeros else u

def source (minus : Bool) := if minus then u else v

def rectangle (minus : Bool) := if minus then v else zeros

def op (minus : Bool) : Sweep where
  n := cells j * (src j).w
  m := m j
  p := P.p
  a := [true]
  acc := (u.accumulator minus).x
  col := (u.source v minus).x
  rect := (v.rectangle minus).x
  hp := P.width
  pos := P.pos
  ha := Nat.succ_pos _
  hacc := (u.accumulator minus).width
  hcol := (u.source v minus).width
  hrect := (v.rectangle minus).width

def combine (minus : Bool) : Row j :=
  ⟨fun i => ((u.op v P minus).reusable i).choose,fun i => ((u.op v P minus).reusable i).choose_spec.2⟩

private theorem entry {n : ℕ} (x : Fin n → Word) (i : Fin n) (h : i.val < (serialize x).length) :
    (serialize x)[i.val] = [x i] := by simp [serialize]

theorem combine_code (minus : Bool) : (u.combine v P minus).code = (u.op v P minus).out := by
  let s := u.op v P minus
  have hl : (u.combine v P minus).code.length = s.out.length := (Sweep.len _).trans s.length.symm
  apply List.ext_getElem hl
  intro i hi hi'
  let z : Fin s.n := ⟨i,hi'.trans_eq s.length⟩
  have he := (s.reusable z).choose_spec.1
  change s.out[i]? = some [(u.combine v P minus).x z] at he
  rw [List.getElem?_eq_getElem hi'] at he
  exact (entry (u.combine v P minus).x z hi).trans (Option.some.inj he).symm

theorem combine_value (minus : Bool) (i : Col j) :
    (u.combine v P minus).atF (value P.p) i =
      if minus then u.atF (value P.p) i - v.atF (value P.p) i
      else u.atF (value P.p) i + v.atF (value P.p) i := by
  rw [← code_read,combine_code]
  have he := (u.op v P minus).result i
  change Sweep.read (value P.p) (u.op v P minus).out i.val = (u.accumulator minus).atF (value P.p) i + wordValZ (value P.p) [true] *
    (u.source v minus).atF (value P.p) i - (v.rectangle minus).atF (value P.p) i at he
  have hone : wordValZ (value P.p) [true] = 1 := by change ((1:ℕ) : ZMod (value P.p)) = 1; simp
  rw [he,hone,one_mul]
  cases minus <;> simp [source,accumulator,rectangle,zero_read]

theorem cost (minus : Bool) (h : slack j) : (u.op v P minus).E ≤ 3*rate j := by
  have hc := cells_le h
  have he : cells j * (src j).w ≤ 2 * total j := by
    exact (Nat.mul_le_mul hc (Nat.le_succ (src j).w)).trans (Nat.mul_assoc _ _ _).le
  have hh : cells j * (src j).w + 1 ≤ 3 * total j := by have := one_le j; omega
  exact (Nat.mul_le_mul_right (m j+2) hh).trans (Nat.mul_assoc _ _ _).le

#print axioms read_q
#print axioms combine_code
#print axioms combine_value
#print axioms cost
end Row
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
