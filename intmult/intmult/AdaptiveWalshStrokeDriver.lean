/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictBound

/-! A concrete two-frame protocol for rectangle boundaries. The second frame
is present only while a transformed image is in the exposed bank. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

private theorem lists {X : Type} [Codec X] (h : Function.Injective (send : X → Tree)) :
    Function.Injective (send : List X → Tree) := by
  intro a b e
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases e
  | cons x xs ih => cases b with
    | nil => cases e
    | cons y ys =>
      rw [send_cons,send_cons] at e
      obtain ⟨e,f⟩ := Tree.fork.inj e
      rw [h e,ih f]

variable {p : Parent}

def bank (x : p.Bank) := send (p.words x)

theorem distinct : Function.Injective (bank (p := p)) := by
  have w : Function.Injective (send : List Bool → Tree) := lists (by
    intro a b e; cases a <;> cases b <;> cases e <;> rfl)
  have z : Function.Injective (send : Dusk.Pair → Tree) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    change Tree.fork (send a) (send b) = Tree.fork (send c) (send d) at e
    exact Prod.ext (w (Tree.fork.inj e).1) (w (Tree.fork.inj e).2)
  intro x y h
  have e := List.ofFn_injective (lists z h : p.words x = p.words y)
  funext i
  have a : Dusk.mark (x i) = Dusk.mark (y i) := congrFun e i
  ext
  · apply ZMod.val_injective _
    simpa [Dusk.mark] using congrArg (fun r : Dusk.Pair => Bits.value r.1) a
  · apply ZMod.val_injective _
    simpa [Dusk.mark] using congrArg (fun r : Dusk.Pair => Bits.value r.2) a

def readBank (p : Parent) := Function.invFun (bank (p := p))

@[simp] theorem read_back (x : p.Bank) : readBank p (bank x) = x :=
  Function.leftInverse_invFun distinct x

structure Ops (p : Parent) where
  gather : ℕ → ℕ → Fin (walshShiftCount p.k) → p.Bank → p.Bank
  scatter : ℕ → ℕ → Fin (walshShiftCount p.k) → p.Bank → p.Bank → p.Bank
  front : Rect p.k → p.Bank → p.Bank
  middle : Rect p.k → p.Bank → p.Bank
  back : Rect p.k → p.Bank → p.Bank → p.Bank

abbrev Calls (p : Parent) := Block p.k → p.Programs

def base (saved x a : p.Bank) : State p := (a,.fork (bank x) (bank saved))
def exposed (saved x a y : p.Bank) : State p := (y,.fork (bank a) (.fork (bank x) (bank saved)))

def work (o : Ops p) (b : Block p.k) (u : State p) : State p :=
  match b.2, u.2 with
  | .prepare i d s, .fork x _ => (o.gather i d s (readBank p x),.fork (bank u.1) u.2)
  | .collect i d s, .fork a ctx => (o.scatter i d s u.1 (readBank p a),ctx)
  | .source f, .fork x _ => (o.front f (readBank p x),.fork (bank u.1) u.2)
  | .deliver f, _ => (o.middle f u.1,u.2)
  | .commit f, .fork a ctx => (o.back f u.1 (readBank p a),ctx)
  | _, _ => u

def driver (o : Ops p) (c : Calls p) : Driver p := ⟨work o,c⟩

def fire (c : Calls p) (src : CoreSource) (b : Block p.k) (x : p.Bank) :=
  (visits src (scheduledFreeRoles p.k) b).foldl (p.advance (c b)) x

variable (o : Ops p) (c : Calls p) (src : CoreSource) (saved x a y : p.Bank) (n i d : ℕ)
  (s : Fin (walshShiftCount p.k)) (f : Rect p.k)

def step := Tape.next p (Forecast.wrap p saved (driver o c)) src

theorem prepare : step o c src saved (base saved x a) (n,.prepare i d s) =
    exposed saved x a (fire c src (n,.prepare i d s) (o.gather i d s x)) := by
  simp only [step,Tape.next,Forecast.wrap,driver,work,base,exposed,read_back,fire]

theorem collect : step o c src saved (exposed saved x a y) (n,.collect i d s) =
    base saved x (o.scatter i d s y a) := by
  simp only [step,Tape.next,Forecast.wrap,driver,work,base,exposed,read_back,visits,req,List.map_nil,List.foldl_nil]

theorem source : step o c src saved (base saved x a) (n,.source f) =
    exposed saved x a (fire c src (n,.source f) (o.front f x)) := by
  simp only [step,Tape.next,Forecast.wrap,driver,work,base,exposed,read_back,fire]

theorem deliver : step o c src saved (exposed saved x a y) (n,.deliver f) =
    exposed saved x a (fire c src (n,.deliver f) (o.middle f y)) := by rfl

theorem commit : step o c src saved (exposed saved x a y) (n,.commit f) =
    base saved x (o.back f y a) := by
  simp only [step,Tape.next,Forecast.wrap,driver,work,base,exposed,read_back,visits,req,List.map_nil,List.foldl_nil]

#print axioms prepare
#print axioms collect
#print axioms source
#print axioms deliver
#print axioms commit
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
