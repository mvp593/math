/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintList
import OAI.Computability.NearSquareRoot.BoundedProgram

namespace AdaptiveTape.NativeSite.AstraMint.Narrow
open OAI.Computability.IntegerMultiplication Code Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000

variable {I X : Type} [Codec X]

private theorem pay (d : ℕ) (l : Tally) :
    Task.foldCost (fun x _ => d + (send x).count) l = (d+2)*l.length+1 := by
  induction l with
  | nil => simp [Task.foldCost]
  | cons x l ih => rw [Task.foldCost,ih,List.length_cons,Nat.mul_succ]; change d + 1 + 1 + _ = _; omega

/-- Repeat a linear pass on the (possibly enormous) live bank. It is
crucial that the bank does not enter a polynomial-cost setup. -/
theorem repeatPass {n V : I → ℕ} (w : I → ℕ → X) {f : X → X} (hf : Easy f)
    (hle : ∀ i j, j ≤ n i → size (w i j) ≤ V i)
    (next : ∀ i j, j < n i → f (w i j) = w i (j+1)) :
    BoundedTask (fun i => (n i+1)*(V i+1)) (fun i => (n i+1)*(V i+1))
      (fun i => send (tally (n i),w i 0)) (fun i => send (w i (n i))) := by
  let D (l : Tally) (i : I) := l.length ≤ n i
  let wr (l : Tally) (i : I) := send (w i (n i-l.length))
  let A := {z : Unit × Tally × I // D (z.1 :: z.2.1) z.2.2}
  let arg (k : A) := (k.val.1,w k.val.2.2 (n k.val.2.2-(k.val.2.1.length+1)))
  have one := (Easy.snd (X := Unit)).compose hf
  have H := Task.sweep (p := fun _ : I => (send : Unit → Tree)) (w := wr)
    (a := fun _ _ i => V i + 2) (D := D)
    (fun _ _ _ h => Nat.le_trans (Nat.le_succ _) h)
    (((one.on arg).mono (b' := fun k => V k.val.2.2 + 2) (by
      intro k; have := hle k.val.2.2 _ (Nat.sub_le _ (k.val.2.1.length+1))
      simp only [arg,size_prod]; change 1 + _ + 1 ≤ _; omega)).conform
      (fun _ => rfl) (fun _ => rfl) (fun k => by
        have h : k.val.2.1.length + 1 ≤ n k.val.2.2 := k.property
        simp only [arg,wr,next _ _ (by omega : n k.val.2.2-(k.val.2.1.length+1) < n k.val.2.2)]
        congr 2; omega))
  have time : Task (fun i => (V i+4)*n i+1) (fun i => send (tally (n i),w i 0))
      (fun i => send (w i (n i))) := by
    refine (H.on (fun i => ⟨(tally (n i),i),(tally_length _).le⟩)).conform ?_ ?_ ?_
    · intro i; simp only [pay,tally_length]
    · intro i; simp only [send_prod,Task.forest_send,wr,tally_length,Nat.sub_self]
    · intro i; rfl
  refine (BoundedTask.of_time time).bound 5 8 ?_ ?_
  · intro i; nlinarith
  · intro i; change size (tally (n i),w i 0) + _ + 1 ≤ _
    simp only [size_prod,size_tally,tally_length]; nlinarith [hle i 0 (Nat.zero_le _)]

#print axioms repeatPass
end AdaptiveTape.NativeSite.AstraMint.Narrow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
