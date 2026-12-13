/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictClose
import AdaptiveWalshAstraPredictInstall

/-! The only ordinary-machine assumption now remaining inside the predictor
is the rectangle work: opcodes 2 through 6. A final phase sweep (opcode 8)
is generated, executed and paid by the same dispatcher. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Phase
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Filter Route
open Tape (State Mark packed Driver)
open Tape.Credit
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

inductive Local (rect : Cmd) (L : ℕ) : Parent → Mark → Tree → Tree → Prop
  | scalar (mode : Horner.Mode) (f : Horner.Frame) : Local rect L f.p (Horner.address mode f.addr)
      (packed f.p (Horner.incoming mode f)) (packed f.p (Horner.outgoing mode f))
  | final (a : Last) : Local rect L a.p (mark a.p)
      (packed a.p (a.x,send (a.p.words a.saved))) (packed a.p (scale a.p a.x,Tree.atom false))
  | rectangle {p m x y} : 2 ≤ opcode m → opcode m ≤ 6 →
      Tape.Ordinary rect (L*p.volume) m x y → Local rect L p m x y

def Remaining (p : Parent) (d : Driver p) (src : CoreSource) (rect : Cmd) (L : ℕ) (x : State p) :=
  ∀ u ∈ Tape.log p d src x, Local rect L p (Tape.mark p u.1)
    (packed p u.2) (packed p (d.work u.1 u.2))

theorem install (rect : Cmd) (L : ℕ) : ∃ op : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, Good p k → ∀ (d : Driver p) (src : CoreSource) (x : State p),
    Remaining p d src rect L x → Horner.Required p d src op B x := by
  obtain ⟨finish,C,run⟩ := grant
  obtain ⟨op,A,h⟩ := Tape.Credit.gate 8 rect finish
  refine ⟨op,A*(C+L),?_⟩
  filter_upwards [run] with k f p g d src x localOk u hu
  have step {q : Parent} {m : Mark} {a b : Tree} (hg : Good q k) (w : Local rect L q m a b) :
      Horner.Applied op (A*(C+L)) q m a b := by
    cases w with
    | scalar t v => exact .heavy t v
    | final a =>
      have z : opcode (mark a.p) = 8 := by rfl
      refine .other (by omega) (by omega) (by omega) ?_
      rw [Nat.mul_assoc]
      apply h
      rw [ite_eq_left z]
      exact (f a hg).mono (Nat.mul_le_mul_right _ (by omega))
    | @rectangle q m a b lo hi r =>
      refine .other (by omega) (by omega) (by omega) ?_
      rw [Nat.mul_assoc]
      apply h
      rw [ite_eq_right (by omega)]
      have z : Ticket q rect (L*q.volume) m a b := by
        intro env deck base cap
        exact (r env deck base cap).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl le_rfl
      exact z.mono (Nat.mul_le_mul_right _ (by omega))
  exact step g (localOk u hu)

#print axioms install
end
end AdaptiveTape.SharedExecution.AstraPredict.Phase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
