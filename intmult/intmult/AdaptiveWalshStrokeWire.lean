/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRoleInput
import AdaptiveWalshVisitFunding
import OAI.Computability.NearSquareRoot.BoundedProgramForget

namespace AdaptiveTape.NativeSite.AstraMint.StrokeWire
open OAI.Computability.IntegerMultiplication Code Bits Strip Carry Staff
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open AdaptiveTape.SharedExecution.VisitSplice WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot.PhysicalWalsh (Mint)
open private clog2_realizes from AdaptiveWalshEmittedSweep
noncomputable section
set_option maxHeartbeats 450000

abbrev Active := {p : Parent // p.s.w = componentBits p.k ∧ count (A p.k) p.s ≤ 2^(2*p.k)}
abbrev wire (p : Parent) := Header.wire (A p.k) p.s
abbrev cells (p : Parent) := PhysicalWalshNode.inner (A p.k) p.s
abbrev slabs (p : Parent) := groups (W p.k) p.s * labelWidth p.k

theorem wire_size (i : Active) : size (wire i.1) ≤ compactBound i.1.k := by
  have h := Header.scale_le_of_count (A_ge_two i.1.k) i.1.s i.2.2
  have hw := i.2.1
  have hc : componentBits i.1.k = 96 * i.1.k + 4 := rfl
  simp only [Header.scale] at h
  unfold compactBound wire
  omega

def regime : Regime Active := ⟨fun i => compactBound i.1.k,fun i => send (wire i.1),
  (Dom.base _).mono wire_size⟩

theorem data : regime.Has (fun i : Active => wire i.1) := Regime.self

theorem width : Realizes regime (fun i => i.1.k) := by
  have h : regime.Has (fun i : Active => (wire i.1).1.2.2) :=
    data.ez (f := fun w : Header.Wire => w.1.2.2) (by fun_prop)
  have ht : Realizes regime (fun i => 96*i.1.k + 4 + 1) := by
    have eq : (fun i : Active => (wire i.1).1.2.2) = (fun i => tally (96*i.1.k+4+1)) := by
      funext i
      change tally (i.1.s.w + 1) = _
      rw [i.2.1]; rfl
    rw [eq] at h; exact h
  have d := (ht.minused (Realizes.fix 5)).dividing (Realizes.fix 96)
  convert d using 1
  funext i; omega

theorem roles : regime.Has (fun i : Active => roleInput i.1.k) := by
  obtain ⟨d,C,h⟩ := roleInput_tally_bounded
  refine Regime.Small.chain width ⟨_,⟨d,C,?_⟩,h.forget.on (fun i : Active => i.1.k)⟩
  intro i
  have hk : i.1.k ≤ compactBound i.1.k := by unfold compactBound; omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hk _) _)

theorem shifts : Realizes regime (fun i => walshShiftCount i.1.k) :=
  roles.ez (f := fun t : Tally × Tally × Tally => t.2.1) (by fun_prop)

theorem checks : Realizes regime (fun i => walshRepairChecks i.1.k) :=
  roles.ez (f := fun t : Tally × Tally × Tally => t.2.2) (by fun_prop)

theorem labels : Realizes regime (fun i => labelWidth i.1.k) :=
  roles.ez (f := fun t : Tally × Tally × Tally => t.1) (by fun_prop)

theorem slab : Figure regime (fun i => slabs i.1) := by
  have pref : Figure regime (fun i => i.1.s.pref) :=
    ⟨_,data.ez (Easy.snd.compose Easy.fst),fun i => Header.binary_value _⟩
  have gs := (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken (shifts.times labels)))
  exact gs.multiplied (Figure.of_spoken labels)

theorem cell : Figure regime (fun i => cells i.1) := by
  have active : Realizes regime (fun i => grow (A i.1.k) i.1.s.level) :=
    data.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have suff : Figure regime (fun i => i.1.s.suff) :=
    ⟨_,data.ez (Easy.snd.compose Easy.snd),fun i => Header.binary_value _⟩
  exact ((Figure.natural 2).repeated active).multiplied suff

def rulers (p : Parent) :=
  (((tally (Nat.clog 2 (walshShiftCount p.k)),tally p.k), tally (walshShiftCount p.k), tally (slabs p),
    tally (slabs p * walshShiftCount p.k), tally (cells p)), tally (slabs p*cells p), tally (walshRepairChecks p.k))

theorem mint : Mint regime (fun i => rulers i.1) :=
  (((Mint.of_has (clog2_realizes shifts)).pair (Mint.of_has width)).pair
    ((Mint.of_has shifts).pair ((Mint.tally slab).pair
      ((Mint.tally (slab.multiplied (Figure.of_spoken shifts))).pair (Mint.tally cell))))).pair
    ((Mint.tally (slab.multiplied cell)).pair (Mint.of_has checks))

#print axioms wire_size
#print axioms roles
#print axioms mint
end
end AdaptiveTape.NativeSite.AstraMint.StrokeWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
