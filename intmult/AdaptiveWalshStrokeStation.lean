/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePush
import AdaptiveWalshStrokeStub

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
open private zipFair_ofFn from AdaptiveWalshBlockReplaySolve
open private marked_size from AdaptiveWalshMomentFold
noncomputable section
set_option maxHeartbeats 580000

structure Station where
  p : Parent
  u : p.Bank
  v : p.Bank
  a : Place p
  width : p.s.w = componentBits p.k
  thin : precision p.k ≤ p.k
  clean : ∀ j : Check p.k, liftFactor j = 2 ^ walshScaledScale p.k j.val

namespace Station
abbrev Shared := Tally × Tally × WalshMomentSlice × WalshMomentSlice
abbrev Work := Ticket.Slice × Shared
abbrev k (s : Station) := s.p.k
abbrev stub (s : Station) : Stub := ⟨s.k,nodeSigns s.p s.a,s.clean⟩
def shared (s : Station) : Shared :=
  (tally (componentBits s.k),tally (9*s.k),column s.u s.a,column s.v s.a)
def output (r : Bool) (s : Station) := column (inverseInput s.p (results s.u s.v) r) s.a
def items (r : Bool) (s : Station) := Stub.slices r s.stub

def build (q : Work) : Channel.Job := (q.2.1,q.2.2.1,q.1.1,
  zipFair default default (q.1.2,zipFair default default q.2.2.2))
def compute (q : Work) := Channel.answer (build q)

theorem build_easy : Easy build := by
  have zip := (show Easy (fun q : Work => q.2.2.2) by fun_prop).compose (easy_zip default default)
  have all := ((show Easy (fun q : Work => q.1.2) by fun_prop).pair zip).compose (easy_zip default default)
  exact Easy.snd.fstCompose.pair (Easy.snd.sndCompose.fstCompose.pair (Easy.fst.fstCompose.pair all))

theorem build_eq (r : Bool) (s : Station) (i : Check s.k) :
    build (Ticket.slice r (s.stub.ticket i),s.shared) =
      job s.u s.v s.a (table (nodeSigns s.p s.a)) r i := by
  simp only [build,Ticket.slice,Stub.ticket,stub,shared,column,zipFair_ofFn]; rfl

theorem compute_eq (r : Bool) (s : Station) : Push.output (items r) shared compute s = output r s := by
  simp only [Push.output,items,Stub.slices,List.map_ofFn,Function.comp_def,compute,output,column]
  apply congrArg List.ofFn
  funext i
  rw [build_eq r s i]
  exact job_correct s.u s.v s.a (table (nodeSigns s.p s.a)) r i s.width

theorem column_size (s : Station) (x : s.p.Bank) :
    size (column x s.a) = walshRepairChecks s.k * (384*s.k+24)+1 :=
  marked_size ⟨fun j => x (checkSlot s.a j),rfl⟩

theorem storage (s : Station) (r : Bool) :
    s.k + size s.shared + size (output r s) + 2 ≤ jobSpace s.k := by
  have h : size s.shared = size (tally (componentBits s.k)) + size (tally (9*s.k)) +
      size (column s.u s.a) + size (column s.v s.a) + 3 := by simp only [shared,size_prod]; ring
  rw [h,output,column_size,column_size,column_size,size_tally,size_tally,tally_length,tally_length]
  unfold componentBits jobSpace; nlinarith

theorem headroom (k : ℕ) : jobSpace k ≤ jobTime k (precision k) :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < precision k + 2)).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem meter (r : Bool) (s : Station) (d : Ticket.Slice) (hd : d ∈ items r s) :
    Channel.Short (build (d,s.shared)) (precision s.k) ∧
    size (build (d,s.shared)) ≤ jobSpace s.k ∧ Channel.price (build (d,s.shared)) (precision s.k) ≤ jobTime s.k (precision s.k) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  rw [build_eq r s i]
  have h : precision s.k ≤ s.k+1 := s.thin.trans (Nat.le_succ _)
  exact ⟨job_short ..,Nat.le_of_succ_le (job_size _ _ _ _ _ _ h),job_price _ _ _ _ _ _ h⟩

#print axioms compute_eq
#print axioms meter
end Station
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
