/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotBooks

/-! Replace each abstract table by the result of its actual scheduled
Rows.Row arithmetic, evaluated in physical suffix order. The `step`
parameter below is a read map, not a forward push. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageScript
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p d n K : ℕ} [Fact p.Prime] {M A B X : Type}

def tableRun {F : (A → Vec p d) → B → Vec p d} (book : Book K p d F)
    (Y : A → Fin n → Vec p d) (b : B) (t : Fin n) (i : Fin d) :=
  (Recipe.row (book.job b i) Y).result t

theorem tableRun_eq {F : (A → Vec p d) → B → Vec p d} (book : Book K p d F)
    (Y : A → Fin n → Vec p d) (b : B) (t : Fin n) :
    tableRun book Y b t = F (fun a => Y a t) b := by
  funext i; exact (row_eq _ Y t).trans (book.law b i _)

def walk (step : M → Fin n → Fin n) : {A B : Type} → (s : Program M (Vec p d) A B) → Books K s →
    (A → Fin n → Vec p d) → B → Fin n → Vec p d
  | _,_,@Program.table _ _ _ _ _ _ _,book,Y,b,t => tableRun book Y b t
  | _,_,@Program.route _ _ _ _ _ _ src move,_,Y,b,t => Y (src b) (step (move b) t)
  | _,_,.seq s u,book,Y,b,t => walk step u book.2 (walk step s book.1 Y) b t

theorem walk_eq (step : M → Fin n → Fin n) (e : M → Equiv.Perm X) (loc : X → Fin n)
    (he : ∀ q x, step q (loc x) = loc ((e q).symm x)) (s : Program M (Vec p d) A B)
    (book : Books K s) (Y : A → Fin n → Vec p d) (b : B) (x : X) :
    walk step s book Y b (loc x) = StageScript.eval e s (fun a u => Y a (loc u)) b x := by
  induction s generalizing x with
  | table => rw [walk,StageScript.eval]; exact tableRun_eq _ _ _ _
  | route => rw [walk,StageScript.eval,he]
  | seq s u hs hu =>
    rw [walk,StageScript.eval,hu]
    exact congrArg (fun F => StageScript.eval e u F b x)
      (show (fun a t => walk step s book.1 Y a (loc t)) =
        StageScript.eval e s (fun a t => Y a (loc t)) from funext fun a => funext fun t => hs _ Y a t)
end
#print axioms tableRun_eq
#print axioms walk_eq
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
