/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotMac

/-! # One uniform rank-row interpreter

A query is a forest of coefficient/source/negative-column packets and a
single seed bank.  The proof-only fold index is not a tape counter; at
every ordinal the accumulator is the exact sum of the consumed columns.
Time is linear both in the number of packets and the common bank length. -/
namespace AdaptiveTape.AstraPivot.Rows
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot.Space
noncomputable section
set_option maxHeartbeats 1200000

structure Row where
  p : ℕ
  prime : p.Prime
  n : ℕ
  r : ℕ
  a : Fin r → ZMod p
  src : Fin r → Data p n
  neg : Fin r → Data p n
  seed : Data p n

namespace Row
instance (j : Row) : Fact j.p.Prime := ⟨j.prime⟩
variable (j : Row)

def col (i : ℕ) := if h : i < j.r then j.a ⟨i,h⟩ else 0
def pos (i : ℕ) := if h : i < j.r then j.src ⟨i,h⟩ else 0
def correction (i : ℕ) := if h : i < j.r then j.neg ⟨i,h⟩ else 0

def accum (l : List ℕ) : Data j.p j.n :=
  j.seed + (l.map fun i => j.col i • j.pos i - j.correction i).sum

def pass (l : List ℕ) (i : ℕ) : Pass :=
  ⟨j.p,j.prime,j.n,j.col i,j.accum l,j.pos i,j.correction i⟩

def result := j.seed + ∑ i, (j.a i • j.src i - j.neg i)

def next (_ : Row) (l : List ℕ) (i : ℕ) := l ++ [i]

def piece (i : ℕ) := (j.pass [] i).front

def packets := (List.range j.r).map j.piece

def wire := (j.packets,encode j.seed)

def unitCost (d : ℕ) := (j.n+1)*(1+width j.p+2)^d

def meter (d : ℕ) := (j.r+1)*j.unitCost d

theorem step (l : List ℕ) (i : ℕ) :
    (j.pass l i).output = encode (j.accum (j.next l i)) := by
  change encode (j.accum l + j.col i • j.pos i - j.correction i) = _
  congr 1; simp only [next,accum,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]; abel

theorem fold_any (l u : List ℕ) : l.foldl j.next u = u ++ l := by
  induction l generalizing u with
  | nil => simp
  | cons i t ih => rw [List.foldl_cons,ih]; simp [next]

theorem accum_all : j.accum (List.range j.r) = j.result := by
  unfold accum result
  have h : List.range j.r = List.ofFn (fun i : Fin j.r => i.val) := by
    apply List.ext_getElem <;> simp
  rw [h,List.map_ofFn,List.sum_ofFn]
  simp [col,pos,correction]

theorem step_task : ∃ d : ℕ, 2 ≤ d ∧
    Task (fun i : {s : ℕ × List ℕ × Row // True} => i.val.2.2.unitCost d)
      (fun i => Tree.fork (send (i.val.2.2.piece i.val.1)) (send (encode (i.val.2.2.accum i.val.2.1))))
      (fun i => send (encode (i.val.2.2.accum (i.val.2.2.next i.val.2.1 i.val.1)))) := by
  obtain ⟨d,hd,h⟩ := Pass.task
  refine ⟨d,hd,?_⟩
  exact (h.on (fun i : {s : ℕ × List ℕ × Row // True} => i.val.2.2.pass i.val.2.1 i.val.1)).conform
    (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (i.val.2.2.step i.val.2.1 i.val.1))

theorem sum_task : ∃ d : ℕ, 2 ≤ d ∧
    Task (fun j : Row => j.r*j.unitCost d + size j.packets)
      (fun j => send j.wire) (fun j => send (encode j.result)) := by
  obtain ⟨d,hd,t⟩ := step_task
  let P (j : Row) (i : ℕ) := send (j.piece i)
  let U (j : Row) (l : List ℕ) := send (encode (j.accum l))
  have h := Task.foldLeft P U next (fun j _ => j.unitCost d) (D := fun _ _ => True) t
  refine ⟨d,hd,(h.on (fun j : Row => ⟨(List.range j.r,[],j),fun _ _ => trivial⟩)).conform
    (fun j => ?_) (fun j => ?_) (fun j => ?_)⟩
  · have hh : Task.forest (P j) (List.range j.r) = send j.packets := by
      rw [packets,← Task.forest_send,Task.forest_map]
    rw [hh,NativeFieldRowRate.costSum_const_local,List.length_range,Nat.mul_comm]; rfl
  · have hh : Task.forest (P j) (List.range j.r) = send j.packets := by
      rw [packets,← Task.forest_send,Task.forest_map]
    simp only [hh,wire,U,accum,List.map_nil,List.sum_nil,add_zero,send_prod]
  · simp only [U,fold_any,List.nil_append,accum_all]
end Row
end
#print axioms Row.step_task
#print axioms Row.sum_task
end AdaptiveTape.AstraPivot.Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
