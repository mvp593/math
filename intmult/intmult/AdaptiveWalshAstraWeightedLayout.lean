/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRead
import AdaptiveWalshPerDegreePacket

/-! Layout and generated forward moment sweep for a physical bank at any
positive depth. In checkPX the *input* bank is PX, not X. The generated
coefficients on both sides are exactly j^l / 2^scale_l. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private degree from AdaptiveWalshScheduledChecks
open private markSlice from AdaptiveWalshMomentFold
open private packedBank momentRow from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 1000000

abbrev slabs (p : Parent) := groups (W p.k) p.s * labelWidth p.k
abbrev cells (p : Parent) := PhysicalWalshNode.inner (A p.k) p.s
abbrev sites (p : Parent) := slabs p * cells p
abbrev extent (p : Parent) := count (A p.k) p.s

theorem dimensions (p : Parent) : slabs p * walshShiftCount p.k * cells p = extent p := by
  change (groups (W p.k) p.s * labelWidth p.k) * walshShiftCount p.k * cells p = p.s.pref * cells p
  rw [Nat.mul_assoc (groups _ _), Nat.mul_comm (labelWidth _)]
  exact congrArg (· * cells p) (groups_mul p.hl p.hd)

/-- Bijection in the physically generated ordinal convention: grouped
prefix and label, then shift, then the active and spectator cell. -/
def physical (p : Parent) : Shift p.k × Fin (sites p) ≃ Fin (extent p) :=
  (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := slabs p) (n := cells p)).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (dimensions p))))))

def placeRank (p : Parent) : Place p ≃ Fin (sites p) :=
  (Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl _) (label p.k)).trans finProdFinEquiv)
    (cell p.k p.s p.hl)).trans finProdFinEquiv

variable {p : Parent}

theorem physical_val (b : Shift p.k) (g : Fin (slabs p)) (i : Fin (cells p)) :
    (physical p (b,finProdFinEquiv (g,i))).val =
      (g.val * walshShiftCount p.k + b.val) * cells p + i.val := by
  simp only [physical, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply]
  change i.val + cells p * (b.val + walshShiftCount p.k * g.val) = _
  ring

theorem physical_slot (b : Shift p.k) (a : Place p) :
    physical p (b,placeRank p a) = slot a b := by
  apply Fin.ext
  change (physical p (b,finProdFinEquiv (finProdFinEquiv (a.1.1,label p.k a.1.2),
    cell p.k p.s p.hl a.2))).val = ordinal p.hl a.1.1 a.2.2 a.1.2 b a.2.1
  rw [physical_val, ordinal, role_val]
  change (((label p.k a.1.2).val + labelWidth p.k * a.1.1.val) * walshShiftCount p.k + b.val) *
      cells p + (cell p.k p.s p.hl a.2).val =
    (a.1.1.val * (walshShiftCount p.k * labelWidth p.k) +
      ((label p.k a.1.2).val * walshShiftCount p.k + b.val)) * cells p + (cell p.k p.s p.hl a.2).val
  ring

def gather {T : Type} (p : Parent) (x : Fin (extent p) → T) (b : Shift p.k) (j : Fin (sites p)) :=
  x (physical p (b,j))

/-- Noncheck shifts in the padded conversion bank are zero, rather than a
copy of the old value. This matters for the full-bank guard. -/
def store {T : Type} [Zero T] (p : Parent) (f : Check p.k → Fin (sites p) → T)
    (i : Fin (extent p)) : T :=
  let c := (physical p).symm i
  if h : c.1.val < walshRepairChecks p.k then f ⟨c.1.val,h⟩ c.2 else 0

theorem store_physical {T : Type} [Zero T] (f : Check p.k → Fin (sites p) → T)
    (b : Shift p.k) (j : Fin (sites p)) :
    store p f (physical p (b,j)) =
      if h : b.val < walshRepairChecks p.k then f ⟨b.val,h⟩ j else 0 := by
  simp only [store, Equiv.symm_apply_apply]

theorem store_at {T : Type} [Zero T] (f : Check p.k → Fin (sites p) → T)
    (a : Place p) (l : Check p.k) : store p f (checkSlot a l) = f l (placeRank p a) := by
  rw [checkSlot,← physical_slot,store_physical,dite_eq_left (show (degree l).val < _ from l.isLt)]
  rfl

def formedRow (x : p.Bank) (l : Check p.k) :=
  momentRow (walshEmittedScaledCoeff (walshScaledScale p.k l.val) l) (gather p x) (fun _ => 0)

def formed (x : p.Bank) : p.Bank := store p (formedRow x)

theorem formed_slot (x : p.Bank) (a : Place p) (l : Check p.k) :
    formed x (checkSlot a l) = formedRow x l (placeRank p a) := store_at _ _ _

/-- Every generated row is literally the restriction of the padded
conversion input bank, in the order of all `sites p`, not a four-point slab. -/
theorem formed_packed (x : p.Bank) :
    List.ofFn (fun l : Check p.k => markSlice (gather p (formed x) (degree l))) =
      List.ofFn (fun l => markSlice (formedRow x l)) := by
  apply congrArg List.ofFn
  funext l
  apply congrArg markSlice
  funext j
  rw [gather,formed,store_physical,dite_eq_left (show (degree l).val < _ from l.isLt)]
  rfl

/-- Actual width-uniform moment sweep. The precondition is the gathered
shift-major bank plus its seed controls, not supplied weights or output rows. -/
theorem formed_sweep {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank)
    (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2+(P i).k)) :
    ∃ C d D e : ℕ,
      let cost (i : I) := walshSeededSweepBudget (P i).k (sites (P i))
        (D*(walshWireScale (P i).k+1)^e)
        (walshShiftCount (P i).k) (walshRepairChecks (P i).k) (C*(walshWireScale (P i).k+1)^d)
        (size (walshPerDegreeGenerated (P i).k)) (size (packedBank (gather (P i) (x i))))
      BoundedTask (fun i => (cost i).1) (fun i => (cost i).2)
        (fun i => send ((tally (sites (P i)),tally (componentBits (P i).k+1)),
          (tally (P i).k,packedBank (gather (P i) (x i)))))
        (fun i => send (List.ofFn fun l : Check (P i).k =>
          markSlice (gather (P i) (formed (x i)) (degree l)))) := by
  simp_rw [formed_packed]
  exact walshPerDegreeForwardMoments_zero_bounded (fun i => (P i).k) (fun i => sites (P i))
    (fun i => by have h := criterion_of_log_two _ (hlog i); omega)
    (fun i => gather (P i) (x i))

#print axioms physical_slot
#print axioms formed_slot
#print axioms formed_packed
#print axioms formed_sweep
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
