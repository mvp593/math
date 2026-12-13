/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRibbon

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space KernelScaleSpectator
open WalshGeneratedPhysical VisitSplice AstraWeighted Expand
noncomputable section
set_option maxHeartbeats 500000
variable {I : Type} {x y z : I → Tree} {V : I → ℕ}

/-- When two linear scans are chained, the first scan already accounts for
all storage occupied by the second scan's input. -/
theorem cascade (f : BoundedTask V V x y) (g : Task V y z) : BoundedTask V V x z := by
  obtain ⟨C,h⟩ := f.endpointSize
  apply f.pipe
  apply (BoundedTask.of_time g).bound 1 (C+2)
  · intro i; omega
  · intro i; have := (max_le_iff.mp (h i)).2; rw [Nat.add_mul]; omega

def packets (P : Parent) (s : Chart P.k) := List.ofFn fun j => (rulers P,signRow P s j)

private def pairRows (v : (Tally × List Rulers) × List Word) :=
  (v.1.1,zipFair (([],[]) : Rulers) ([] : Word) (v.1.2,v.2))

private theorem pairRows_easy : Easy pairRows :=
  (Easy.fst.compose Easy.fst).pair (((Easy.fst.compose Easy.snd).pair Easy.snd).compose (easy_zip _ _))

private theorem pairRows_eq (P : Parent) (s : Chart P.k) :
    pairRows (ribbon P,bitRows P s) = (tally (blocks P),packets P s) := by
  refine Prod.ext rfl ?_
  change zipFair ([],[]) [] (List.replicate (labelWidth P.k) (rulers P),List.ofFn (signRow P s)) = packets P s
  simpa only [packets,List.ofFn_eq_map,List.map_const',List.length_finRange] using
    fair (fun _ => rulers P) (signRow P s) (List.finRange (labelWidth P.k)) ([],[]) []

variable (P : I → Parent) (s : (i : I) → Chart (P i).k)

theorem spreadTask : Task (fun i => (P i).volume) (fun i => send (packets (P i) (s i)))
    (fun i => send (List.ofFn (spread (P i) (s i)))) := by
  let n i := labelWidth (P i).k
  let J := (i : I) × Fin (n i)
  have step := expandPositive (fun j : J => walshShiftCount (P j.1).k) (fun j => (P j.1).s.suff)
    (fun j => signRow (P j.1) (s j.1) j.2) (fun _ => (volume_dims _).2.2.1) (fun _ => Parent.s _ |>.suff_pos)
  let t i := 3*breadth (P i)
  have run := batchRows (n:=n) (t:=t) (fun i j => (rulers (P i),signRow (P i) (s i) j))
    (fun i => spread (P i) (s i)) (step.mono (fun j => row_size _ _ _))
  apply run.bound 16
  intro i
  have sz := PhysicalWalshBank.size_rows_le (fun j => (rulers (P i),signRow (P i) (s i) j))
    (11*breadth (P i)) (packet_size _ _)
  have b := (volume_dims (P i)).2.2.2.1.trans (volume_dims (P i)).2.2.2.2.2
  have c := Nat.le_mul_of_pos_right (labelWidth (P i).k) (breadth_pos (P i))
  unfold n t
  rw [Nat.mul_succ,Nat.mul_left_comm (labelWidth _) 11] at sz
  rw [Nat.mul_left_comm (labelWidth _) 3]; omega

theorem unroll (head : BoundedTask (fun i => (P i).volume) (fun i => (P i).volume) x
    (fun i => send (ribbon (P i))))
    (bits : BoundedTask (fun i => (P i).volume) (fun i => (P i).volume) x
      (fun i => send (bitRows (P i) (s i)))) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume) x
      (fun i => send (mask (P i) (s i))) := by
  let V i := (P i).volume
  have inp : BoundedTask V V x (fun i => send (ribbon (P i),bitRows (P i) (s i))) :=
    head.fan bits (fun _ => le_rfl)
  have z := inp.postEasy pairRows_easy (fun _ => le_rfl)
  simp only [pairRows_eq] at z
  have step := (spreadTask P s).right (fun i => send (tally (blocks (P i))))
  have a : BoundedTask V V x (fun i => send (tally (blocks (P i)),List.ofFn (spread (P i) (s i)))) := by
    apply cascade z
    apply step.bound 4
    intro i
    have b := (volume_dims (P i)).2.2.2.2.1.trans (volume_dims (P i)).2.2.2.2.2
    change size (tally (blocks (P i))) + (P i).volume + 1 ≤ 4*((P i).volume+1)
    rw [size_tally,tally_length]; omega
  have flat := a.postEasy (Easy.fst.pair (Easy.snd.compose Easy.flatten)) (fun _ => le_rfl)
  let row i := (List.ofFn (spread (P i) (s i))).flatten
  have copy := Code.generate.on (fun i => (tally (blocks (P i)),row i))
  simp only [tally_length] at copy
  have m : BoundedTask V V x (fun i => send (List.replicate (blocks (P i)) (row i))) := by
    apply cascade flat
    apply copy.bound 6
    intro i
    have h : blocks (P i)*size (row i) ≤ 3*V i := flat_size _ _
    have := Nat.le_mul_of_pos_left (size (row i)) (volume_dims (P i)).1
    rw [Nat.succ_mul]; omega
  simp only [mask_eq]
  exact m.postEasy Easy.flatten (fun _ => le_rfl)

#print axioms unroll
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
