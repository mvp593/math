/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSumOrdinal
import AdaptiveNativeMatchPhase
import AdaptiveNativeMatchAdvance

/-! Read the actual masked source clocks and run the two branch prefixes on
one input column. The phase uses the old left digit. -/
namespace AdaptiveTape.NativeMatch.SumNode
open NativePairLoop.Path NativeCycle NativeSite NativeLarge NativeFieldZmod
open AdaptiveNativeDigitOrdinal AdaptiveNativeTilePhase
noncomputable section
set_option maxHeartbeats 1000000

variable {p b d m n P S : ℕ} [Fact p.Prime] {l : Limits}

/-- Dimensions of the two sites and the phase block at a sum node. -/
def Dims (a : Compiler l) (id P b d T : ℕ) : Prop :=
  (a.site id false).P = P ∧
  (a.site id false).b = b ∧
  (a.site id false).S = d*b*T ∧
  (a.site id true).P = P*b*d ∧
  (a.site id true).b = b ∧
  (a.site id true).S = T ∧
  (a.block id).P = P ∧
  (a.block id).c = b ∧
  (a.block id).d = d ∧
  (a.block id).S = b*T

/-- Readback of a phase matrix from the block words. -/
def PhaseWords (a : Compiler l) (id : ℕ) (A : Fin b → Fin d → Fin d → ZMod p) : Prop :=
  ∀ (hc : (a.block id).c = b) (hd : (a.block id).d = d)
    (i : Fin b) (j k : Fin d),
    wordValZ p ((a.block id).aw (Fin.cast hc.symm i) (Fin.cast hd.symm j) (Fin.cast hd.symm k)) =
      A i j k

variable (a : Compiler l) (w id : ℕ)

private theorem phase_at (A : Fin b → Fin d → Fin d → ZMod p)
    (hP : (a.block id).P = P) (hb : (a.block id).c = b)
    (hd : (a.block id).d = d) (hS : (a.block id).S = S) (haw : PhaseWords a id A)
    (hn : P*(b*d)*S = l.n) (pre : Fin P) (i : Fin b) (k : Fin d) (post : Fin S) :
    tokAct (M := p) a.emit w (.phase id) (column hn pre (jointIdx i k) post 1) =
      ∑ k', column hn pre (jointIdx i k') post (A i k' k) := by
  subst P b d S
  rw [tokAct_phase_column]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [mul_one, ← haw rfl rfl i k' k]
  rfl

variable [NeZero b]

private theorem advance_at (right : Bool)
    (hP : (a.site id right).P = P) (hb : (a.site id right).b = b) (hS : (a.site id right).S = S)
    (hn : P*b*S = l.n) (pre : Fin P) (i : ZMod b) (post : Fin S) (z : ZMod p) :
    tokAct (M := p) a.emit w (.advance id right) (column hn pre (digit i) post z) =
      column hn pre (digit (i+1)) post z := by
  subst P b S
  rw [tokAct_advance_column]
  have he : (⟨((digit i).val + 1) % (a.site id right).b,
      Nat.mod_lt _ (a.site id right).hb⟩ : Fin (a.site id right).b) = digit (i+1) :=
    Fin.ext (digit_succ i).symm
  rw [he]

variable (hn : P * (b*b*d*m*n) * S = l.n) (hdims : Dims a id P b d (m*n*S))
  (pre : Fin P) (post : Fin S) (i j : ZMod b) (k : Fin d) (u : Fin m) (v : Fin n)

include hdims

theorem slot_support {t : Fin l.n} (ht : slot hn pre post i j k u v (1 : ZMod p) t ≠ 0)
    (r : Bool) : t.val / (a.site id r).S % (a.site id r).b = if r then j.val else i.val := by
  obtain ⟨_,hLb,hLS,_,hRb,hRS,_⟩ := hdims
  cases r with
  | false =>
    have hL : P*b*(d*b*(m*n*S)) = l.n := by rw [← hn]; ring
    rw [slot_leftSite hn pre post i j k u v _ hL] at ht
    rw [hLS, hLb]
    exact column_support ht
  | true =>
    have hR : P*b*d*b*(m*n*S) = l.n := by rw [← hn]; ring
    rw [slot_rightSite hn pre post i j k u v _ hR] at ht
    rw [hRS, hRb]
    exact column_support ht

theorem left_prefix :
    evalOps (tokAct (M := p) a.emit w) (slot hn pre post i j k u v 1) [.advance id false] =
      slot hn pre post (i+1) j k u v 1 := by
  obtain ⟨hP,hb,hS,_⟩ := hdims
  have hL : P*b*(d*b*(m*n*S)) = l.n := by rw [← hn]; ring
  simp only [evalOps]
  rw [slot_leftSite hn pre post i j k u v _ hL,
    slot_leftSite hn pre post (i+1) j k u v _ hL, advance_at a w id false hP hb hS]

theorem right_prefix (A : Fin b → Fin d → Fin d → ZMod p) (haw : PhaseWords a id A) :
    evalOps (tokAct (M := p) a.emit w) (slot hn pre post i j k u v 1)
      [.phase id, .advance id true] =
      ∑ k', A (digit i) k' k • slot hn pre post i (j+1) k' u v 1 := by
  obtain ⟨_,_,_,hP,hb,hS,hP',hb',hd',hS'⟩ := hdims
  have hB : P*(b*d)*(b*(m*n*S)) = l.n := by rw [← hn]; ring
  have hR : P*b*d*b*(m*n*S) = l.n := by rw [← hn]; ring
  change evalOpsLinearMap (M := p) a w [.advance id true]
      (tokAct a.emit w (.phase id) (slot hn pre post i j k u v 1)) = _
  rw [slot_block hn pre post i j k u v _ hB, phase_at a w id A hP' hb' hd' hS' haw, map_sum]
  apply Finset.sum_congr rfl
  intro k' _
  rw [← slot_block hn pre post i j k' u v _ hB, ← slot_smul,
    slot_rightSite hn pre post i j k' u v _ hR,
    slot_rightSite hn pre post i (j+1) k' u v _ hR]
  exact advance_at a w id true hP hb hS hR _ _ _ _

#print axioms slot_support
#print axioms left_prefix
#print axioms right_prefix
end
end AdaptiveTape.NativeMatch.SumNode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
