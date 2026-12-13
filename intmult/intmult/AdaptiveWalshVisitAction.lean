/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCost

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion
noncomputable section

/-- The semantic child response. A child can use private scratch space, so
its action on records need not itself be an in-place array plan. Neither
constructor supplies the machine with advice: the visit still requires a
recursive execution on the extracted row with exactly this output. -/
inductive ChildAction (k n : ℕ) where
  | segment (t : WalshTrajectorySegment n)
  | bank (f : (Fin n → Record k) → Fin n → Record k)

namespace ChildAction
variable {k n m : ℕ}

def run (a : ChildAction k n) (x : Fin n → Record k) := match a with
  | .segment t => walshArrayRecords t.2 x t.1
  | .bank f => f x

open scoped Classical in
def lift (a : ChildAction k n) (e : Fin n ↪ Fin m) (x : Fin m → Record k) := match a with
  | .segment t => walshArrayRecords (walshLanePlan e t.2) x t.1
  | .bank f => fun j => if h : ∃ i, e i = j then f (x ∘ e) h.choose else x j

theorem lanes (a : ChildAction k n) (e : Fin n ↪ Fin m) (x : Fin m → Record k) :
    a.lift e x ∘ e = a.run (x ∘ e) ∧ ∀ j, (¬ ∃ i, e i = j) → a.lift e x j = x j := by
  cases a with
  | segment t => exact laneRecords_reproved e t.2 t.1 x
  | bank f =>
    constructor
    · funext i
      have h : ∃ j, e j = e i := ⟨i,rfl⟩
      simp only [Function.comp_apply,lift,run,dif_pos h,e.injective h.choose_spec]
    · intro j hj; simp only [lift,dif_neg hj]

end ChildAction

namespace Site

theorem install_action {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → Record (q i).k)
    (a : (i : I) → ChildAction (q i).k (q i).N) :
    let V i := (q i).payload
    let arg i := ((q i).saved (Dusk.mark ∘ x i),
      List.ofFn (Dusk.mark ∘ (a i).run (x i ∘ (q i).emb)))
    BoundedTask V V (fun i => send (arg i))
      (fun i => send (List.ofFn (Dusk.mark ∘ (a i).lift (q i).emb (x i)))) := by
  intro V arg
  let y i := (a i).lift (q i).emb (x i)
  have he (i) : ((q i).saved (Dusk.mark ∘ y i), List.ofFn ((Dusk.mark ∘ y i) ∘ (q i).emb)) = arg i := by
    obtain ⟨hin,hout⟩ := (a i).lanes (q i).emb (x i)
    apply Prod.ext
    · exact (q i).saved_eq _ _ (fun n hn => congrArg Dusk.mark (hout n hn))
    · exact congrArg List.ofFn (congrArg (fun f => Dusk.mark ∘ f) hin)
  have task := (install_bank q (fun i => Dusk.mark ∘ y i)).conform (fun i => congrArg size (he i))
    (fun i => congrArg (fun z => 2 * size z) (he i)) (fun i => congrArg send (he i)) (fun _ => rfl)
  have h (i) : size (arg i) ≤ 2 * V i := (q i).install_cost (x i) ((a i).run (x i ∘ (q i).emb))
  exact task.bound 2 4 (fun i => by have := h i; omega) (fun i => by have := h i; omega)

#print axioms install_action
end Site
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
