/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTrajectory

/-! A family of piece programs has one command shape for all inputs. A leaf's
routing/packing task is typed against the very operands used by its numerical
instruction. Sequencing does not accept an independently supplied trajectory. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

set_option maxHeartbeats 1000000

abbrev WalshPieceState {I : Type} (k m : I → ℕ) := (i : I) → Fin (m i) → Record (k i)

def walshPieceProgBank {k m : ℕ} (x : Fin m → Record k) : List Dusk.Pair :=
  List.ofFn fun j => Dusk.mark (x j)

/-- Each leaf can have input-dependent controls but its `BoundedTask` is uniform
in the family index. The MAC preparation routes both live operands and produces
the coefficient bank. The arithmetic scan itself is not a parameter. -/
inductive WalshPieceProg {I : Type} (k m : I → ℕ) :
    WalshPieceState k m → WalshPieceState k m → (I → ℕ) → (I → ℕ) → Type where
  | copy {x : WalshPieceState k m} {time room : I → ℕ}
      (p : (i : I) → Fin (m i) ≃ Fin (m i))
      (route : BoundedTask time room (fun i => send (walshPieceProgBank (x i)))
        (fun i => send (walshPieceProgBank (x i ∘ p i)))) :
      WalshPieceProg k m x (fun i => x i ∘ p i) time room
  | mac {x : WalshPieceState k m} {time room : I → ℕ}
      (b : I → ℕ) (q : (i : I) → Fin (m i) → HermiteFraction)
      (src acc : (i : I) → Fin (m i) → Fin (m i))
      (valid : ∀ i j, hermiteFractionValid (q i j))
      (width : ∀ i j, (q i j).1.2.length + (q i j).2.length + 1 ≤ b i)
      (prep : BoundedTask time room (fun i => send (walshPieceProgBank (x i)))
        (fun i => send (List.ofFn fun j =>
          (q i j, Dusk.mark (x i (src i j)), Dusk.mark (x i (acc i j)))))) :
      WalshPieceProg k m x (fun i => fun j => (walshArrayMulAddPlan (q i) (src i) (acc i) j).rounded (x i))
        (fun i => time i + (size (List.ofFn fun j =>
          (q i j, Dusk.mark (x i (src i j)), Dusk.mark (x i (acc i j)))) +
          (m i * (384 * k i + 24) + 1) + m i * (16384 * ((768 * k i + 2 * b i + 52) * b i))))
        (fun i => max (room i) (size (List.ofFn fun j =>
          (q i j, Dusk.mark (x i (src i j)), Dusk.mark (x i (acc i j)))) +
          (m i * (384 * k i + 24) + 1) + 16384 * (768 * k i + 2 * b i + 52)))
  | seq {x y z : WalshPieceState k m} {t s u v : I → ℕ}
      (p : WalshPieceProg k m x y t s) (q : WalshPieceProg k m y z u v) :
      WalshPieceProg k m x z (fun i => t i + u i) (fun i => max (s i) (v i))

namespace WalshPieceProg

variable {I : Type} {k m : I → ℕ} {x y : WalshPieceState k m} {time room : I → ℕ}

def segment : {x y : WalshPieceState k m} → {time room : I → ℕ} →
    WalshPieceProg k m x y time room → (i : I) → WalshTrajectorySegment (m i)
  | _, _, _, _, .copy e _, i => ⟨1, fun _ j => .copy (e i j)⟩
  | _, _, _, _, .mac _ q src acc _ _ _, i => ⟨1, fun _ => walshArrayMulAddPlan (q i) (src i) (acc i)⟩
  | _, _, _, _, .seq p q, i =>
    let a := p.segment i
    let b := q.segment i
    ⟨a.1 + b.1, concatPlan a.2 a.1 b.2⟩

theorem records (p : WalshPieceProg k m x y time room) (i : I) :
    walshArrayRecords (p.segment i).2 (x i) (p.segment i).1 = y i := by
  induction p with
  | copy => rfl
  | mac => rfl
  | seq p q hp hq =>
    simp only [segment]
    rw [walshArrayRecords_concatPlan, hp, hq]

theorem compile (p : WalshPieceProg k m x y time room) :
    BoundedTask time room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (walshArrayRecords (p.segment i).2 (x i) (p.segment i).1))) := by
  have task : BoundedTask time room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (y i))) := by
    induction p with
    | copy _ route => exact route
    | mac b q src acc _ width prep =>
      exact prep.compose (walshArrayMulAddStage_bounded m k b q src acc _ width)
    | seq _ _ hp hq => exact hp.compose hq
  simpa only [records] using task

theorem valid (p : WalshPieceProg k m x y time room) (i : I) :
    ∀ t < (p.segment i).1, ∀ j, ((p.segment i).2 t j).Valid := by
  induction p with
  | copy => exact fun _ _ _ => trivial
  | mac _ _ _ _ hv _ _ => exact fun _ _ j => hv i j
  | seq p q hp hq => exact concatPlan_valid hp hq

/-- The bounds required of the elementary stages. Copy needs no coefficient
certificate; a MAC is measured on its routed source and accumulator maps. -/
def StagesBounded : {x y : WalshPieceState k m} → {time room : I → ℕ} →
    WalshPieceProg k m x y time room → ℝ → I → Prop
  | _, _, _, _, .copy _ _, A, _ => 1 ≤ A
  | _, _, _, _, .mac _ q src acc _ _ _, A, i => ‖walshArrayOperator (walshArrayMulAddPlan (q i) (src i) (acc i))‖ ≤ A
  | _, _, _, _, .seq p q, A, i => p.StagesBounded A i ∧ q.StagesBounded A i

theorem stageNorm (p : WalshPieceProg k m x y time room) (A : ℝ) (i : I)
    (h : p.StagesBounded A i) :
    ∀ t < (p.segment i).1, ‖walshArrayOperator ((p.segment i).2 t)‖ ≤ A := by
  induction p with
  | copy e route =>
    exact fun _ _ => (walshArrayOperator_copyEquiv_opNorm (e i)).trans h
  | mac => exact fun _ _ => h
  | seq p q hp hq =>
    change p.StagesBounded A i ∧ q.StagesBounded A i at h
    intro t ht
    change t < (p.segment i).1 + (q.segment i).1 at ht
    simp only [segment, concatPlan]
    split
    · rename_i hs
      exact hp h.1 t hs
    · rename_i hs
      exact hq h.2 _ (by omega)

theorem schedule (p : WalshPieceProg k m x y time room) (A : ℝ) (B : ℕ) (i : I)
    (h : p.StagesBounded A i) (hcount : (p.segment i).1 ≤ B) :
    WalshArraySchedule (p.segment i).2 A B 0 0 (p.segment i).1 := by
  refine ⟨hcount, fun t ht => ?_⟩
  simpa only [zero_add] using p.stageNorm A i h t ht

/-- The existing emitted-trajectory interface, with no external matching proof. -/
def trajectory (p : WalshPieceProg k m x y time room) (i : I) :
    WalshEmittedTrajectory (m i) (k i) :=
  ⟨(p.segment i).1, (p.segment i).2, x i, p.valid i⟩

@[simp] theorem trajectory_final (p : WalshPieceProg k m x y time room) (i : I) :
    (p.trajectory i).final = y i := p.records i

#print axioms WalshPieceProg.trajectory_final
#print axioms WalshPieceProg.stageNorm
#print axioms WalshPieceProg.schedule
#print axioms WalshPieceProg.segment
#print axioms WalshPieceProg.records
#print axioms WalshPieceProg.compile
#print axioms WalshPieceProg.valid

end WalshPieceProg
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
