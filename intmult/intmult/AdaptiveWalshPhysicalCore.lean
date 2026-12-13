/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshCoreRequestBudget
import AdaptiveWalshIdealDecomp

/-! Chronological repaired Walsh calls at arbitrary positive level. Each
request names its operand bank, recursion axis and actual physical role. -/
namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open private commonAxes freeDegree from AdaptiveWalshCoreRequestBudget

noncomputable section
variable {k : ℕ} {s : Shape}

/-- Operand identifiers, in execution order. -/
inductive CoreSource where
  | input | checkPX | checkX | inverseZ | inverseFZ | px | ppx | z
  deriving DecidableEq

abbrev CoreVisit (k : ℕ) := CoreSource × Fin (A k) × Fin (W k)

def physicalCore (k : ℕ) : List (CoreVisit k) :=
  let p (src : CoreSource) := (scheduledOrderedRectangleRequests k).map (fun q => (src,q))
  let c (src : CoreSource) := (scheduledCheckLedger k).map (fun q =>
    (src, q.2.2, role q.1 (q.2.1.castLE (Nat.div_le_self ..))))
  p .input ++ (c .checkPX ++ c .checkX ++ c .inverseZ ++ c .inverseFZ) ++
    p .px ++ p .ppx ++ p .z

theorem physicalCore_erasure (k : ℕ) :
    (physicalCore k).map (fun _ => (1,0)) = scheduledCoreChildLedger k := by
  simp only [physicalCore, List.map_append, List.map_map, Function.comp_def,
    scheduledOrderedRectangleRequests_map_rank, scheduledCoreChildLedger]

def visitShape (s : Shape) (v : CoreVisit k) := descend (A k) (W k) v.2.1 s

theorem visitShape_smaller (hl : 0 < s.level) (v : CoreVisit k) :
    (visitShape s v).level < s.level := by
  change s.level - 1 < s.level; omega

theorem visitShape_split (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref) (v : CoreVisit k) :
    W k * count (A k) (visitShape s v) = count (A k) s :=
  volume_split s v.2.1 hl hd

/-- The child chart contains *all* active addresses, not just four terminal cells. -/
def visitChart (hl : 0 < s.level) (axis : Fin (A k)) :
    Fin (groups (W k) s) × Addr (A k) (H k s) × Fin s.suff ≃
      Fin (count (A k) (descend (A k) (W k) axis s)) :=
  (Equiv.prodCongr (Equiv.refl _) (cell k s hl)).trans
    (finProdFinEquiv.trans (finCongr (child_count s axis hl).symm))

theorem visitChart_read (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (axis : Fin (A k)) (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    childLaneEmb s hl hd axis (role w b) (visitChart hl axis (g,z,t)) =
      projectionSlot hl hd g t w b z := by
  apply Fin.ext
  rw [IdealDecomp.childLaneEmb_val]
  change (((cell k s hl (z,t)).val + inner (A k) s * g.val) / inner (A k) s * W k + (role w b).val) * inner (A k) s +
    ((cell k s hl (z,t)).val + inner (A k) s * g.val) % inner (A k) s = ordinal hl g t w b z
  have hp : 0 < inner (A k) s := Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos
  have hc := (cell k s hl (z,t)).isLt
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]; rfl

/-- Per-parent invoice, without an arity factor on the predictors. -/
def physicalCharge (k : ℕ) : ℝ :=
  ↑(4 * walshWindowDegree k * (commonAxes k * (2 * freeDegree k + 1))) +
    4 * (A k : ℝ) / (walshQueryCount k : ℝ)^3

private theorem count_cast {n p c g d w f a q : ℕ} (hq : 0 < q)
    (hn : n = p + c) (hp : p ≤ 4*g*(d*w*(2*f+1))) (hc : c*q^3 ≤ 4*a*w) :
    (n : ℝ) ≤ (↑(4*g*(d*(2*f+1)) : ℕ) + 4*(a : ℝ)/(q : ℝ)^3) * w := by
  rw [hn, Nat.cast_add, add_mul]
  apply add_le_add
  · rw [show 4*g*(d*w*(2*f+1)) = 4*g*(d*(2*f+1))*w by ring] at hp
    exact_mod_cast hp
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hc

theorem physicalCore_count (k : ℕ) :
    ((physicalCore k).length : ℝ) ≤ physicalCharge k * W k := by
  obtain ⟨hlen,hp,hc⟩ := scheduledCoreChildLedger_splitBudget k
  have hl := congrArg List.length (physicalCore_erasure k)
  rw [List.length_map] at hl
  exact count_cast (q := walshQueryCount k) (Nat.add_pos_left Nat.one_pos _) (hl.trans hlen) hp hc

/-- Account for each occurrence (including repeats) at its own descended shape. -/
theorem physicalCore_childWeight (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref) :
    let V := fun i : Fin (physicalCore k).length => visitShape s ((physicalCore k).get i)
    ∑ i, (count (A k) (V i) : ℝ) * Real.sqrt (grow (A k) (V i).level) ≤
      (physicalCharge k / Real.sqrt (A k)) *
        ((count (A k) s : ℝ) * Real.sqrt (grow (A k) s.level)) := by
  intro V
  have e : (grow (A k) s.level : ℝ) = (A k : ℝ) * (grow (A k) (s.level-1) : ℝ) := by
    have eq : grow (A k) s.level = A k * grow (A k) (s.level-1) := by
      unfold grow; conv => lhs; rw [show s.level = s.level - 1 + 1 by omega, pow_succ]
      ring
    rw [eq, Nat.cast_mul]
  rw [e]
  refine walshExactSlot_childWeight (A := (A k : ℝ)) (f := (grow (A k) (s.level-1) : ℝ))
    (V := (count (A k) s : ℝ)) (B := physicalCharge k)
    (fun i => (count (A k) (V i) : ℝ)) (Nat.cast_pos.mpr (arity_pos k)) (Nat.cast_nonneg _) ?_
  have hw : 0 < (W k : ℝ) := by unfold W walshBatchWidth walshShiftCount; positivity
  apply le_of_mul_le_mul_left _ hw
  rw [Finset.mul_sum]
  have h (i) : (W k : ℝ) * count (A k) (V i) = count (A k) s := by
    exact_mod_cast visitShape_split hl hd ((physicalCore k).get i)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (physicalCore_count k) (Nat.cast_nonneg _)).trans_eq (by ring)

#print axioms physicalCore_erasure
#print axioms visitChart_read
#print axioms physicalCore_childWeight
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
