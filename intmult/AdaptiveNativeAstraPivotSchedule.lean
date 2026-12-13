/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotEmit

/-! Interpret the literal stage on emitted gates. `schedule` traverses
instructions and registers in order, even when many copies of the same
chart occur. Its length counts actual individual full-slot swaps. -/
namespace AdaptiveTape.AstraPivot.Pin
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute StageScript Compiles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p k m : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ) {E A B : Type}

abbrev Fiber (p k f m : ℕ) := Addr p k (2^f) m

def exec (hp : 2 < p) (f : ℕ) : {A B : Type} → Program (Op p k m) E A B →
    (A → Fiber p k f m → E) → B → Fiber p k f m → E
  | _, _, @Program.table _ _ _ _ _ _ op, v, b, x => op (fun a => v a x) b
  | _, _, @Program.route _ _ _ _ _ _ src move, v, b, x =>
      v (src b) (Gate.run (Gate.back (emit hp f (move b))) x)
  | _, _, .seq before after, v, b, x => exec hp f after (exec hp f before v) b x

theorem run_undo (u : Op p k m) (x : Fiber p k f m) :
    Gate.run (Gate.back (emit hp f u)) x = (route hp k m f u).symm x := by
  obtain ⟨x,rfl⟩ := (route hp k m f u).surjective x
  rw [Equiv.symm_apply_apply,← act hp f u,Gate.run_back]

theorem exec_eq (s : Program (Op p k m) E A B) : exec hp f s = eval (route hp k m f) s := by
  induction s with
  | table => rfl
  | route src move => funext v b x; rw [exec,eval,run_undo]
  | seq s t ih ik => funext v b x; rw [exec,ih,ik,eval]

def schedule (hp : 2 < p) (f : ℕ) : {A B : Type} → Program (Op p k m) E A B → List (Slot p k m)
  | _, _, @Program.table _ _ _ _ _ _ _ => []
  | _, _, @Program.route _ _ _ _ _ fb _ move => (@Finset.univ _ fb).toList.flatMap
      (fun b => Gate.trace (emit hp f (move b)))
  | _, _, .seq before after => schedule hp f before ++ schedule hp f after

theorem schedule_eq (s : Program (Op p k m) E A B) :
    (schedule hp f s).length = cost (charge hp f) s := by
  induction s with
  | table => rfl
  | route src move =>
    rw [schedule,cost_route,List.length_flatMap,Finset.sum_map_toList]; rfl
  | seq s t ih ik => rw [schedule,cost_seq,List.length_append,ih,ik]

theorem schedule_le (s : Program (Op p k m) E A B) :
    (schedule hp f s).length ≤ cap p k * cost quote s := by
  rw [schedule_eq]
  induction s with
  | table => simp
  | route src move =>
    rw [cost_route,cost_route,Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => charge_le _ _ _
  | seq s t ih ik => rw [cost_seq,cost_seq,mul_add]; exact Nat.add_le_add ih ik
end
#print axioms exec_eq
#print axioms schedule_eq
#print axioms schedule_le
end AdaptiveTape.AstraPivot.Pin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
