/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePositionTableBudget
import OAI.Computability.NearSquareRoot.PhysicalWalshXorSweep

/-! Execute arbitrary legal instruction forests directly on binary words.
The payload can contain an entire suffix of spectator bits. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Loom
open EffectiveTask NamedPacked Reflections Controlled.PositionRows PhysicalWalsh.XorSweep
noncomputable section

abbrev Rows (k w : ℕ) := (Fin k → Bool) → Fin w → Bead

def packet {k w : ℕ} (f : Rows k w) :=
  stripe (line 2 k) (fun a => strip (Series.natural w) (f (prefixBit a)))

def key (k : ℕ) (q : Op) := send (tally k,q)

def step (k w : ℕ) (q : Op) : Equiv.Perm (Rows k w) :=
  let change := fun f : Rows k w => f ∘ fun a => act (guardWidth k) a q
  (show Function.Involutive change from by
    intro f; funext a; exact congrArg f (act_twice _ q a)).toPerm change

theorem stream {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (dispatch : OpcodeRunsAtRate c F) :
    ∃ d : ℕ, ∀ {X : Type} (k w : X → ℕ) (ops : X → List Op),
      (∀ x q, q ∈ ops x → WellFormed (k x) (guardWidth (k x)) q) →
      Runs (sweepCmd c) (fun i : (x : X) × Rows (k x) (w x) =>
        (ops i.1).length * (130 * (2 ^ k i.1 * (w i.1 + (k i.1 + 1) ^ d) * F (k i.1))) + 1)
        (fun i => .fork (Task.forest (key (k i.1)) (ops i.1)) (packet i.2))
        (fun i => packet ((ops i.1).foldl (fun f q => f ∘ fun a => act (guardWidth (k i.1)) a q) i.2)) := by
  obtain ⟨d, execute⟩ := dispatch
  let e := max d 2
  refine ⟨e, ?_⟩
  intro X k w ops ok
  let tick (x : X) := 2 ^ k x * (w x + (k x + 1) ^ e) * F (k x)
  let Stage := (x : X) × {q // q ∈ ops x} × Rows (k x) (w x)
  let pick (i : Stage) : Call id := ⟨k i.1, i.2.1.val, ok _ _ i.2.1.prop, w i.1, i.2.2 ∘ prefixBit⟩
  have prog : Runs c (fun i : Stage => tick i.1)
      (fun i => .fork (key (k i.1) i.2.1) (packet i.2.2))
      (fun i => packet (step (k i.1) (w i.1) i.2.1 i.2.2)) := by
    refine ((execute.on pick).bound 1 (b := fun i => tick i.1) ?_).conform
      (fun _ => rfl) (fun _ => rfl) ?_
    · intro i
      rw [one_mul]
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 2)) _))
    · intro i
      change stripe (line 2 (k i.1)) (fun a => strip (Series.natural (w i.1))
        (i.2.2 (prefixBit (nativeOp (k i.1) (guardWidth (k i.1)) i.2.1 a)))) = _
      simp only [nativeOp_bits]
      rfl
  have cost (x : X) (q : Op) (hq : q ∈ ops x) :
      tick x + (key (k x) q).count + 1 ≤ 130 * tick x := by
    have hk : (key (k x) q).count ≤ 128 * (k x + 1) ^ 2 := keySize _ _ (ok x q hq)
    have width : (k x + 1) ^ e ≤ tick x :=
      (Nat.le_add_left ..).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        (Nat.le_mul_of_pos_right _ (positive _)))
    have two : (k x + 1) ^ 2 ≤ tick x :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 2)).trans width
    have one : 1 ≤ tick x := (Nat.pow_pos (Nat.succ_pos _) : 0 < (k x + 1) ^ 2).trans_le two
    omega
  exact physicalScheduleRuns (D := fun x => Rows (k x) (w x)) ops (key ∘ k) (fun _ => packet)
    (fun x => step (k x) (w x)) (fun x _ => tick x) (fun x => 130 * tick x) c prog cost

abbrev code (k : ℕ) := program (k / 3) (guardWidth k)

theorem xorRows {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (dispatch : OpcodeRunsAtRate c F) :
    ∃ d : ℕ, ∀ {X : Type} (k w : X → ℕ),
      Runs (sweepCmd c) (fun i : (x : X) × Rows (k x) (w x) =>
        (code (k i.1)).length * (130 * (2 ^ k i.1 * (w i.1 + (k i.1 + 1) ^ d) * F (k i.1))) + 1)
        (fun i => .fork (Task.forest (key (k i.1)) (code (k i.1))) (packet i.2))
        (fun i => packet (i.2 ∘ directed (gate (k i.1 / 3)))) := by
  obtain ⟨d, run⟩ := stream positive dispatch
  refine ⟨d, ?_⟩
  intro X k w
  refine (run k w (code ∘ k) (fun _ _ h => program_valid _ h)).conform
    (fun _ => rfl) (fun _ => rfl) ?_
  intro i
  exact congrArg packet (program_rows (G := guardWidth (k i.1)) (by simp [guardWidth]) i.2)

#print axioms stream
#print axioms xorRows
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
