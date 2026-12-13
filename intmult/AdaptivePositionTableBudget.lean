/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePositionRouterBudget
import OAI.Computability.NearSquareRoot.CRTPositionEffectiveTable

/-! Charge the emitted image-table sweep using the actual width-dependent
opcode factor and the number of descriptors emitted by the pinned table
compiler. Polynomial header overhead fits inside the carved low reserve. -/

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Loom
open EffectiveTask NamedPacked Reflections Controlled.PositionRows

open private HeaderRuns tablePrepCmd header_exists from
  OAI.Computability.NearSquareRoot.CRTPositionEffectiveTable

/-- Execute every admitted native opcode on its actual data. The uniform
polynomial reserve pays for the encoded key and any setup on that key. -/
def OpcodeRunsAtRate (cmd : Cmd) (F : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, Runs cmd (fun x : Call id => 2 ^ x.k * (x.width + (x.k + 1) ^ d) * F x.k)
    Call.input Call.output

private theorem sweepRunsAtRate {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (dispatch : OpcodeRunsAtRate c F) :
    ∃ d : ℕ, Runs (sweepCmd c) (fun i : (s : TableShape) × s.Data =>
      i.1.stream.length * (130 * (2 ^ i.1.k * (i.1.width + (i.1.k + 1) ^ d) * F i.1.k)) + 1)
      (fun i => .fork (Task.forest i.1.key i.1.stream) (i.1.packet i.2))
      (fun i => i.1.packet (i.2 ∘ (permuteNative i.1.p).symm)) := by
  obtain ⟨d, execute⟩ := dispatch
  let e := max d 2
  let tick (s : TableShape) := 2 ^ s.k * (s.width + (s.k + 1) ^ e) * F s.k
  let pick (i : StageCase) : Call id := ⟨i.1.k, i.2.1.val, table_wf i, i.1.width, i.2.2⟩
  have prog : Runs c (fun i : StageCase => tick i.1)
      (fun i => .fork (i.1.key i.2.1) (i.1.packet i.2.2))
      (fun i => i.1.packet (i.1.rowPerm i.2.1 i.2.2)) :=
    (execute.on pick).bound 1 (fun i => by
      rw [one_mul]
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 2)) _)))
  have cost (s : TableShape) (q : Op) (hq : q ∈ s.stream) :
      tick s + (s.key q).count + 1 ≤ 130 * tick s := by
    have key : (s.key q).count ≤ 128 * (s.k + 1) ^ 2 :=
      keySize s.k q (assemble_valid s.p q hq)
    have width : (s.k + 1) ^ e ≤ tick s := by
      change (s.k + 1) ^ e ≤ 2 ^ s.k * (s.width + (s.k + 1) ^ e) * F s.k
      exact (Nat.le_add_left ..).trans
        ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
          (Nat.le_mul_of_pos_right _ (positive _)))
    have two : (s.k + 1) ^ 2 ≤ tick s :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 2)).trans width
    have one : 1 ≤ tick s := (Nat.pow_pos (Nat.succ_pos _) : 0 < (s.k + 1) ^ 2).trans_le two
    omega
  have run := physicalScheduleRuns TableShape.stream TableShape.key TableShape.packet TableShape.rowPerm
    (fun s _ => tick s) (fun s => 130 * tick s) c prog cost
  refine ⟨e, run.conform (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  exact congrArg i.1.packet (assemble_native_rows (G := guardWidth i.1.k) (by simp [guardWidth]) i.1.p i.2)

private theorem tableRunsAtRate {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (dispatch : OpcodeRunsAtRate c F) :
    ∃ D : ℕ, ∀ {X : Type} (k : X → ℕ) (p : (x : X) → Equiv.Perm (Fin (k x)))
      {U : X → Type} (u : (x : X) → Series (U x)) (f : (x : X) → Block 2 (k x) → U x → Bead),
      Runs (tableCmd c)
        (fun x => 2 ^ (k x) * ((u x).count + (k x + 1) ^ D) * ((1 + Nat.clog 2 (k x + 1)) * F (k x)))
        (together (fun x => send (table (p x))) (cloth (fun x => line 2 (k x)) u f))
        (cloth (fun x => line 2 (k x)) u (fun x a => f x ((permuteNative (p x)).symm a))) := by
  obtain ⟨d, sweep⟩ := sweepRunsAtRate positive dispatch
  obtain ⟨a, B, setup⟩ : HeaderRuns tablePrepCmd := header_exists.choose_spec
  let D := max a d
  refine ⟨D, ?_⟩
  intro X k p U u f
  let s (x : X) : TableShape := ⟨k x, p x, (u x).count⟩
  let forward (x : X) (v : Block 2 (k x) → U x → Bead) : (s x).Data :=
    fun b i => v b ((u x).follow i)
  let row (x : X) : (s : TableShape) × s.Data := ⟨s x, forward x (f x)⟩
  have packed (x : X) (v : Block 2 (k x) → U x → Bead) :
      (s x).packet (forward x v) = stripe (line 2 (k x)) (fun y => stripe (u x) (fun t => send (v y t))) := by
    apply congrArg (stripe _)
    funext t
    exact stripe_natural_follow (u x) (fun i => send (v t i))
  have run := (setup.comp sweep).on row
  have transfer := run.conform (fun _ => rfl)
    (show ∀ x : X, _ = together (fun x => send (table (p x))) (cloth (fun x => line 2 (k x)) u f) x from
      fun x => congrArg (Tree.fork (send (table (p x)))) (packed x (f x)))
    (show ∀ x : X, _ = cloth (fun x => line 2 (k x)) u (fun x y => f x ((permuteNative (p x)).symm y)) x from
      fun x => packed x (fun y => f x ((permuteNative (p x)).symm y)))
  apply transfer.bound (B + 1804 * 130 + 2)
  intro x
  let n := (s x).k
  let w := (s x).width
  let L := 1 + Nat.clog 2 (n + 1)
  let paid := 2 ^ n * (w + (n + 1) ^ D) * (L * F n)
  let step := 2 ^ n * (w + (n + 1) ^ d) * F n
  have stepBound : step ≤ 2 ^ n * (w + (n + 1) ^ D) * F n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right a d)) _))
  have setupBound : (n + 1) ^ a ≤ paid := by
    have base : (n + 1) ^ a ≤ w + (n + 1) ^ D :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left a d)).trans (Nat.le_add_left ..)
    exact base.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by unfold L; omega) (positive n))))
  have count : (s x).stream.length ≤ 1804 * L := table_stream_length (s x)
  have serial : (s x).stream.length * (130 * step) ≤ (1804 * 130) * paid := by
    calc
      _ ≤ (1804 * L) * (130 * (2 ^ n * (w + (n + 1) ^ D) * F n)) :=
        Nat.mul_le_mul count (Nat.mul_le_mul_left _ stepBound)
      _ = _ := by unfold paid; ring
  have pre := Nat.mul_le_mul_left B setupBound
  change B * (n + 1) ^ a + ((s x).stream.length * (130 * step) + 1) + 1 ≤
    (B + 1804 * 130 + 2) * (paid + 1)
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one]
  omega

/-- The literal table compiler and sweep supply the grouped callback at a
width-dependent rate. The logarithmic factor counts the emitted opcodes. -/
theorem tableGroupedAtRate {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k) (monotone : Monotone F)
    (dispatch : OpcodeRunsAtRate c F) :
    RowCommand.GroupedRunsAtRate (tableCmd c) (fun k => (1 + Nat.clog 2 (k + 1)) * F k) := by
  obtain ⟨d, run⟩ := tableRunsAtRate positive dispatch
  let clock (k w : ℕ) := 2 ^ k * (w + (k + 1) ^ d) * ((1 + Nat.clog 2 (k + 1)) * F k)
  have exactRun : Runs (tableCmd c) (fun z : Window.Row => clock z.1.mid (RowCommandLow.wide z).count)
      RowCommandLow.middleInput RowCommandLow.groupedOut := by
    rw [RowCommandLow.middleInput, RowCommandLow.groupedIn_eq, RowCommandLow.groupedOut_eq]
    exact run (fun z : Window.Row => z.1.mid) (fun z => z.1.perm.symm)
      RowCommandLow.wide RowCommandLow.data
  refine ⟨d, fun pick low => (exactRun.on pick).bound 2 (fun z => ?_)⟩
  let x := (pick z).1
  let w := 2 ^ x.lo * x.w
  have hw : (RowCommandLow.wide (pick z)).count = w := by
    simp only [RowCommandLow.wide, Window.natural, Series.count_cart, lineSize, Series.count_natural, w, x]
  have mid : x.mid ≤ x.k := by unfold Window.mid; omega
  have slack : (x.mid + 1) ^ d ≤ w :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ mid) d).trans
      ((payload_capacity d x.k x.w x.pos).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (low z))))
  have windowFactor : (1 + Nat.clog 2 (x.mid + 1)) * F x.mid ≤
      (1 + Nat.clog 2 (x.k + 1)) * F x.k :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.succ_le_succ mid)) 1) (monotone mid)
  change clock x.mid (RowCommandLow.wide (pick z)).count + 1 ≤
    2 * (2 ^ x.mid * w * ((1 + Nat.clog 2 (x.k + 1)) * F x.k) + 1)
  rw [hw]
  have cost : clock x.mid w ≤ 2 * (2 ^ x.mid * w * ((1 + Nat.clog 2 (x.k + 1)) * F x.k)) := by
    calc
      _ ≤ 2 ^ x.mid * (w + w) * ((1 + Nat.clog 2 (x.k + 1)) * F x.k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_left slack _)) windowFactor
      _ = _ := by ring
  rw [Nat.mul_add]
  omega

#print axioms tableGroupedAtRate

end OAI.Computability.NearSquareRoot.Controlled.PositionProgram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
