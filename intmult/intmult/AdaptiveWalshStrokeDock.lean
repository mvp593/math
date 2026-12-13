/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGate

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape AdaptiveWalshVisitSpace
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 1024

inductive Dock where
  | gather | scatter | middle

namespace Dock
variable (d : Dock) (u : Frame)

def input : Tree := match d with
  | .gather => bank u.x
  | .scatter => .fork (bank u.y) (bank u.a)
  | .middle => bank u.y

def park : Tree := match d with
  | .scatter => send u.ctx
  | _ => .fork (bank u.a) (send u.ctx)

def fromState : State u.p := match d with
  | .gather => base u.saved u.x u.a
  | _ => exposed u.saved u.x u.a u.y

def toState (z : u.p.Bank) : State u.p := (z,park d u)

def request := Tree.fork (send (Routes.ready u.p u.b)) (packed u.p (fromState d u))
def prepared := Tree.fork (.fork (send (Routes.ready u.p u.b)) (input d u)) (park d u)

private def openA (v : Tree × Tree × Tree × Tree) := ((v.1,v.2.2.1),v.2)
private def openB (v : Tree × Tree × Tree × Tree) := ((v.1,v.2.1,v.2.2.1),v.2.2.2)
private def openC (v : Tree × Tree × Tree) := ((v.1,v.2.1),v.2.2)

theorem unpack : BoundedTask (fun v => (request d v).count)
    (fun v => (request d v).count + (request d v).count) (request d) (prepared d) := by
  cases d
  · have h : Easy openA := by unfold openA; fun_prop
    exact BoundedTask.of_time (h.on (fun v : Frame => (send (Routes.ready v.p v.b),bank v.a,bank v.x,bank v.saved)))
  · have h : Easy openB := by unfold openB; fun_prop
    exact BoundedTask.of_time (h.on (fun v : Frame => (send (Routes.ready v.p v.b),bank v.y,bank v.a,send v.ctx)))
  · have h : Easy openC := by unfold openC; fun_prop
    exact BoundedTask.of_time (h.on (fun v : Frame => (send (Routes.ready v.p v.b),bank v.y,
      Tree.fork (bank v.a) (send v.ctx))))

theorem park_le : (park d u).count ≤ 5*u.p.volume := by
  have a : (bank u.a).count ≤ u.p.volume := u.p.words_le _
  have z : (send u.ctx).count ≤ 3*u.p.volume := u.ctx_size
  have := volume_pos u.p
  cases d <;> simp only [park,Tree.count] <;> omega

theorem run : ∃ wrap : Cmd → Cmd, ∃ B : ℕ → ℕ, ∀ (c : Cmd) (K : ℕ) (v : Frame) (z : v.p.Bank),
    Routes.Local c K v.p v.b (input d v) (bank z) →
    Routes.Local (wrap c) (B K) v.p v.b (packed v.p (fromState d v)) (packed v.p (toState d v z)) := by
  obtain ⟨M,hm⟩ := Frame.widths
  obtain ⟨first,A,r⟩ := unpack d
  let U := A*(2*M+1)
  refine ⟨fun c => first.join (keep c),fun K => U+K+15,?_⟩
  intro c K v z h e a b ha
  have vpos := volume_pos v.p
  have width : (request d v).count ≤ M*v.p.volume := by
    cases d
    · exact (hm v).1
    · exact (hm v).2
    · exact (hm v).2
  have up (w : ℕ) (hw : w ≤ 2*(request d v).count+1) : A*w ≤ U*v.p.volume := by
    unfold U; rw [Nat.mul_assoc,Nat.add_mul,one_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have high := up ((request d v).count+(request d v).count+1) (by omega)
  have pre := (r v e a b ha).mono (up ((request d v).count+1) (by omega)) (Nat.add_le_add_left high b) high
  have last := keep_fit (h e _ _ (ha.pile 0 (park d v)))
  have cap : (U+K+15)*v.p.volume = U*v.p.volume+K*v.p.volume+15*v.p.volume := by ring
  have := park_le d v
  have r1 := pre.mono le_rfl (show _ ≤ b+(U+K+15)*v.p.volume by omega) le_rfl
  have r2 := last.mono le_rfl (show _ ≤ b+(U+K+15)*v.p.volume by omega)
    (show _ ≤ (U+K+15)*v.p.volume by omega)
  exact (r1.join r2 (by omega)).mono (by dsimp only; omega) le_rfl le_rfl

#print axioms run
end Dock
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
