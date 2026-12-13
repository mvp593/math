/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedNodeNormalized
import OAI.Computability.NearSquareRoot.PhysicalWalshNode
import OAI.Computability.NearSquareRoot.KernelScaleLayout
import OAI.Computability.NearSquareRoot.PrecisionGrid

namespace AdaptiveTape.WalshGeneratedPhysical

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier

set_option maxHeartbeats 2000000

private theorem pair_val {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by
  change j.val + n*i.val = _
  ac_rfl

abbrev A (k : ℕ) := WalshGeneratedAxes k
abbrev W (k : ℕ) := walshBatchWidth k
abbrev H (k : ℕ) (s : Shape) := A k ^ (s.level - 1)

private theorem arity_pos (k : ℕ) : 0 < A k := by
  unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
  positivity

/-- Rectangle-table label order, with the shift as the low digit. -/
def label (k : ℕ) : WalshFilmLabel k ≃
    Fin ((2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)) :=
  (Equiv.piCongrRight fun _ => walshLetterIndex _).trans (walshTupleIndex _ _)

def role {k : ℕ} (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) : Fin (W k) :=
  finProdFinEquiv (label k w, b) |>.cast (Nat.mul_comm _ _)

@[simp] theorem role_val {k : ℕ} (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    (role w b).val = (label k w).val * walshShiftCount k + b.val := by
  change (finProdFinEquiv (label k w,b)).val = _
  exact pair_val _ _

private theorem role_inj {k : ℕ} {w w' : WalshFilmLabel k}
    {b b' : Fin (walshShiftCount k)} (eq : role w b = role w' b') : w = w' ∧ b = b' := by
  have e : (label k w,b) = (label k w',b') :=
    finProdFinEquiv.injective (Fin.cast_injective _ eq)
  exact ⟨(label k).injective (congrArg Prod.fst e), congrArg Prod.snd e⟩

private theorem inner_eq (k : ℕ) (s : Shape) (hl : 0 < s.level) :
    inner (A k) s = 2 ^ (A k * (2 * H k s)) * s.suff := by
  unfold PhysicalWalshNode.inner grow H
  rw [show s.level = s.level - 1 + 1 by omega, pow_succ]
  congr 2
  rw [show s.level - 1 + 1 - 1 = s.level - 1 by omega]
  ring

/-- The active coordinate is from `KernelScaleLayout`, whose rank matches the
physical selector, not `KernelComputableAddress.pack` (a different order). -/
def active (k : ℕ) (s : Shape) : Addr (A k) (H k s) ≃ Fin (2 ^ (A k * (2 * H k s))) :=
  let e : A k - 1 + 1 = A k := Nat.sub_add_cancel (arity_pos k)
  (Equiv.cast (congrArg (fun a => Addr a (H k s)) e.symm)).trans
    ((KernelScaleLayout.addressEquiv (A k - 1) (H k s)).symm.trans
      (finCongr (congrArg (fun a => 2 ^ (a * (2 * H k s))) e)))

def cell (k : ℕ) (s : Shape) (hl : 0 < s.level) :
    Addr (A k) (H k s) × Fin s.suff ≃ Fin (inner (A k) s) :=
  (Equiv.prodCongr (active k s) (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (inner_eq k s hl).symm))

@[simp] theorem cell_val (k : ℕ) (s : Shape) (hl : 0 < s.level)
    (z : Addr (A k) (H k s)) (t : Fin s.suff) :
    (cell k s hl (z,t)).val = (active k s z).val * s.suff + t.val := by
  change (finProdFinEquiv (active k s z,t)).val = _
  exact pair_val _ _

def ordinal {k : ℕ} {s : Shape} (hl : 0 < s.level) (g : Fin (groups (W k) s))
    (t : Fin s.suff) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (H k s)) : ℕ :=
  (g.val * W k + (role w b).val) * inner (A k) s + (cell k s hl (z,t)).val

theorem ordinal_lt {k : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    ordinal hl g t w b z < count (A k) s := by
  have p : g.val * W k + (role w b).val < s.pref := by
    rw [← groups_mul hl hd]
    simpa only [pair_val] using (finProdFinEquiv (g,role w b)).isLt
  simpa only [pair_val, ordinal, count] using
    (finProdFinEquiv ((⟨_,p⟩ : Fin s.pref), cell k s hl (z,t))).isLt

theorem lane_record {k : ℕ} {s : Shape} (hl : 0 < s.level) (x : Data s)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    lane (A k) (W k) s x (role w b) (g.val * inner (A k) s + (cell k s hl (z,t)).val) =
      x (ordinal hl g t w b z) := by
  have p : 0 < inner (A k) s := Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos
  have c := (cell k s hl (z,t)).isLt
  simp only [lane, ordinal, Nat.mul_comm g.val (inner (A k) s),
    Nat.add_comm (inner (A k) s * g.val), Nat.add_mul_div_left _ _ p,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Nat.zero_add]

/-- Split both exact dyadic components. No numerical approximation is made at
this projection; the film is rational-linear and runs on either component. -/
def component {k : ℕ} (imag : Bool) (x : Record k) : ℚ :=
  (if imag then (Grid.aspect x).im else (Grid.aspect x).re) / (2 : ℚ) ^ fractionBits k

def rows {k : ℕ} {s : Shape} (hl : 0 < s.level) (width : s.w = componentBits k)
    (x : Data s) (g : Fin (groups (W k) s)) (t : Fin s.suff) (imag : Bool) :
    WalshGeneratedRows k (H k s) :=
  fun w b z => component (k := k) imag (cast (congrArg Dusk.Grain width) (x (ordinal hl g t w b z)))

/-- Exact scatter at a single spectator slice. The quotient/remainder uses the
same lane ruler as `PhysicalWalshNode.lane`. On all unselected ordinals this
returns the original stored record without decoding or reencoding it. -/
def rejoin {k : ℕ} {s : Shape} (hl : 0 < s.level) (x : Data s)
    (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (y : WalshFilmLabel k → Fin (walshShiftCount k) → Addr (A k) (H k s) → Dusk.Grain s.w) : Data s :=
  fun n =>
    let r := inner (A k) s
    let c : Fin r := ⟨n % r, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos)⟩
    let (z,t') := (cell k s hl).symm c
    let lane := n / r
    let b : Fin (W k) := ⟨lane % W k, Nat.mod_lt _ (by unfold W walshBatchWidth walshShiftCount; positivity)⟩
    let (l,v) := finProdFinEquiv.symm (b.cast (Nat.mul_comm _ _))
    if lane / W k = g.val ∧ t' = t then y ((label k).symm l) v z else x n

theorem rejoin_parked {k : ℕ} {s : Shape} (hl : 0 < s.level) (x : Data s)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (y) (n : ℕ)
    (hn : ¬ (n / inner (A k) s / W k = g.val ∧
      ((cell k s hl).symm ⟨n % inner (A k) s,
        Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos)⟩).2 = t)) :
    rejoin hl x g t y n = x n := by
  simp only [rejoin, hn, ite_false]

/-- Scatter writes exactly the addressed live slot. -/
theorem rejoin_live {k : ℕ} {s : Shape} (hl : 0 < s.level) (x : Data s)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (y)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    rejoin hl x g t y (ordinal hl g t w b z) = y w b z := by
  have rp : 0 < inner (A k) s := Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos
  have wp : 0 < W k := by unfold W walshBatchWidth walshShiftCount; positivity
  have cd := (cell k s hl (z,t)).isLt
  have rd := (role w b).isLt
  have d : ordinal hl g t w b z / inner (A k) s = g.val * W k + (role w b).val := by
    unfold ordinal
    rw [Nat.mul_comm _ (inner (A k) s), Nat.add_comm, Nat.add_mul_div_left _ _ rp, Nat.div_eq_of_lt cd, Nat.zero_add]
  have m : ordinal hl g t w b z % inner (A k) s = (cell k s hl (z,t)).val := by
    unfold ordinal
    rw [Nat.mul_comm _ (inner (A k) s), Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt cd]
  have gd : (g.val * W k + (role w b).val) / W k = g.val := by
    rw [Nat.mul_comm g.val, Nat.add_comm, Nat.add_mul_div_left _ _ wp, Nat.div_eq_of_lt rd, Nat.zero_add]
  have gm : (g.val * W k + (role w b).val) % W k = (role w b).val := by
    rw [Nat.mul_comm g.val, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rd]
  simp only [rejoin, d, m, gm, gd, Fin.eta, Equiv.symm_apply_apply, true_and, ite_true]
  change (let (l,v) := finProdFinEquiv.symm (finProdFinEquiv (label k w,b));
    y ((label k).symm l) v z) = _
  simp only [Equiv.symm_apply_apply]

/-- The two endpoints apply to the very records selected by the physical
lane rank. This is the exact rational identity, before any output rounding. -/
theorem normalized (k : ℕ) :
    ∃ front back : Plan (A k) 1 1, front.calls = 0 ∧ back.calls = 0 ∧
    ∀ (s : Shape) (hl : 0 < s.level) (width : s.w = componentBits k)
      (x : Data s) (g : Fin (groups (W k) s)) (t : Fin s.suff) (imag : Bool),
      walshGeneratedOuter back (walshGeneratedFilmRepairedCore
        (walshGeneratedOuter front (rows hl width x g t imag))) =
        fun w => walshCheckSample (rows hl width x g t imag w) := by
  obtain ⟨front, back, fc, bc, _, _, eq⟩ := walshGeneratedFilmNode_normalized k
  exact ⟨front, back, fc, bc, fun _ _ _ _ _ _ _ => eq _ _⟩

#print axioms lane_record
#print axioms ordinal_lt
#print axioms rejoin_parked
#print axioms rejoin_live
#print axioms normalized

end AdaptiveTape.WalshGeneratedPhysical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
