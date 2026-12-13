/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictSelect
import AdaptiveWalshAstraPredictFrames

/-! Remaining arithmetic is restricted to the rectangle bodies and last
phase/factorial. The seed, count pencil initialization and descending
injection have no executable premise. Their semantic data are the actual
rounded input/output banks with explicit parked layout. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitSpace Filter Route
open Tape (State Mark packed Driver mark)
open Tape.Credit
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

inductive Applied (fallback : Cmd) (L : ℕ) : Parent → Mark → Tree → Tree → Prop
  | heavy (mode : Mode) (f : Frame) : Applied fallback L f.p (address mode f.addr)
      (packed f.p (incoming mode f)) (packed f.p (outgoing mode f))
  | other {p m x y} : opcode m ≠ 0 → opcode m ≠ 1 → opcode m ≠ 7 →
      Ticket p fallback (L*p.volume) m x y → Applied fallback L p m x y

def Required (p : Parent) (d : Driver p) (src : CoreSource) (fallback : Cmd) (L : ℕ) (x : State p) :=
  ∀ u ∈ Tape.log p d src x, Applied fallback L p (mark p u.1)
    (packed p u.2) (packed p (d.work u.1 u.2))

private theorem grant (mode : Mode) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ f : Frame, Good f.p k → Ticket f.p cmd (K*f.p.volume) (address mode f.addr)
      (packed f.p (incoming mode f)) (packed f.p (outgoing mode f)) := by
  obtain ⟨cmd,K,h⟩ := perform mode
  refine ⟨cmd,K,?_⟩
  filter_upwards [h] with k run f g env r b hr
  have e : extra f.p (address mode f.addr) = walshShiftCount f.p.k := by
    cases mode <;> simp [extra,address,mark,Tape.pin,block,Frame.p]
  exact (run f g env r b hr).mono (by rw [e]; exact le_of_eq (by ring)) le_rfl le_rfl

theorem install (fallback : Cmd) (L : ℕ) : ∃ op : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, Good p k → ∀ (d : Driver p) (src : CoreSource) (x : State p),
    Required p d src fallback L x → Locals p d src op B x := by
  obtain ⟨init,I,seed⟩ := grant .seed
  obtain ⟨half,H,beg⟩ := grant .beginPass
  obtain ⟨add,J,inj⟩ := grant .inject
  obtain ⟨op,A,h⟩ := mux fallback init half add
  let M := L+I+H+J
  refine ⟨op,A*M,?_⟩
  filter_upwards [seed,beg,inj] with k first second third p g d src x ok u hu
  have step {p : Parent} {m : Mark} {x y : Tree} (g : Good p k) (w : Applied fallback L p m x y) :
      Ticket p (choose fallback init half add m) (M*p.volume) m x y := by
    cases w with
    | other a b c z =>
      rw [choose,ite_eq_right a,ite_eq_right b,ite_eq_right c]
      exact z.mono (Nat.mul_le_mul_right _ (by unfold M; omega))
    | heavy mode f =>
      cases mode
      · rw [show choose fallback init half add (address .seed f.addr) = init by rfl]
        exact (first f g).mono (Nat.mul_le_mul_right _ (by unfold M; omega))
      · rw [show choose fallback init half add (address .beginPass f.addr) = half by rfl]
        exact (second f g).mono (Nat.mul_le_mul_right _ (by unfold M; omega))
      · rw [show choose fallback init half add (address .inject f.addr) = add by rfl]
        exact (third f g).mono (Nat.mul_le_mul_right _ (by unfold M; omega))
  rw [Nat.mul_assoc]
  exact h _ _ _ _ _ (step g (ok u hu))

#print axioms install
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
