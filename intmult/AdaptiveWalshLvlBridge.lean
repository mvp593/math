/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshErrorDischarge
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceGeometry
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshKernel

set_option maxHeartbeats 10000000
set_option autoImplicit false

/-! # `LvlFoldEqIdealFold` truth test and the lvl-fold = flatWalsh verdict

Question (endpoint-inventory §walsh, Lane 1): the migrated
`AdaptiveWalshPlanRealizesProd` (§10, working tree) postulates the bridge
`LvlFoldEqIdealFold` — agenda fold of `lvlRowEETot` = agenda fold of
`idealRowEE` on production inputs — replacing the false `mBase`/`mStep`.
Is the agenda fold of `lvlRowEETot` equal to `BoxFin.flatWalsh (lowWin …) *ᵥ ·`
(the emission error target), or to the ideal fold `idealFold`?

Small cases are computed here by kernel (`decide`/`norm_num` on concrete
rationals; no `native_decide`), and the universal identities are refuted.

## Verdict: both universal identities are FALSE (production counterexample at `k = 4, s = 4`)

At production parameters `k = 4`, `s = bits.card = 4` (`4 ≤ 4`,
`contractArity 4 = 70` by `decide`),
`Pieces.schedule (contractArity 4) (walshBatchWidth 4) _ 4 4 (componentBits 4)`
has **exactly two pieces, both level 0** (`schedule_k4_s4_length_two`,
`schedule_k4_s4_levels`): `walshPieceDigits 70 4 = [2]`, digit `2` at
`j = 0`, repetitions `t = 0, 1` (`offset 0`, `offset 2`; suff `4` then `1`).
Hence `lvlRowEETot` at level 0 is `terminalRowEE` (`lvlRowEETot_level_zero`),
which is shape-blind and involutive, so the 2-piece level-0 fold is the
**identity** (`foldl_lvlRowEETot_k4_s4`).

The emission target is not the identity: `foldl_terminal_flatWalsh`
(`AdaptiveWalshErrorDischarge`, via upstream `Pieces.ideal_selected`) says
`activeRow (s % 2) 1 (idealFold u) = flatWalsh (lowWin k s _) *ᵥ u`; at
`s = 4`, `activeRow 0 1 = id` (`FlatWalshNode.activeRow_zero`), so
`idealFold = flatWalsh *ᵥ ·` at `s = 4` (`idealFold_k4_s4_eq_flatWalsh`).
But `flatWalsh (lowWin 4 4 _) *ᵥ δ₂` at row `2` is `-1/4` while the
identity at row `2` on `δ₂` is `1` (`flatWalsh_lowWin_k4_apply_two`,
`lvlFold_k4_s4_ne_flatWalsh`).  Therefore:

* **`foldl lvlRowEETot = flatWalsh *ᵥ ·` is FALSE**
  (`not_foldl_lvlRowEETot_eq_flatWalsh`), already at the production
  schedule `(4, 4)` — no agenda-shape (contractRange/suff) hypothesis on
  the *schedule* can save it there, because the production schedule
  itself is the counterexample (two level-0 pieces).  The only locus
  where the two sides can agree is where the lvl fold happens to equal
  flatWalsh on the chosen input; there is no schedule-wide identity.
* **`LvlFoldEqIdealFold` (lvl fold = ideal fold) is FALSE**
  (`not_lvlFold_eq_idealFold_k4_s4`): at `(4, 4)`, `δ₂`, row `2`,
  `lvlFold = 1 ≠ -1/4 = idealFold`.  Since the lvl fold at `(4,4)` is
  the identity on *every* input and the ideal fold is flatWalsh on
  every input, no production-input restriction at `(4,4)` (which only
  restricts the input, not either fold) can save the bridge either.

Small cases: at `(1, 1)` the schedule is empty (`s/2 = 0`, no digits),
so lvl fold = ideal fold = identity (`foldl_lvl_k1_s1_eq_ideal`), yet
`flatWalsh` already differs (`foldl_lvlRowEETot_k1_s1_ne_flatWalsh`:
entry `w = (√2)⁻¹ ≠ 1`).  At `(2, 2)` the schedule is one level-0 piece,
lvl fold = one `terminalRowEE` (`foldl_lvlRowEETot_k2_s2`).

Consequence for the §5.2 error route: neither bypass works — the
trajectory exact operator is **not** the `lvlRowEETot` schedule fold
identified with flatWalsh, and the `LvlFoldEqIdealFold` bridge has no
inhabitant.  A correct route must identify the exact operator directly
(e.g. via ChildExactAllT's segment action at the *trajectory's* shapes,
not the `Pieces.schedule` fold), or restate the error target.

## Why the row definitions are inlined

`AdaptiveWalshPlanRealizesProd` (working tree, migrated) cannot be
imported in the current lane cache: its olean is stale (pre-migration,
02:26) and rebuilding it requires `AdaptiveWalshEmissionStepPrefix →
AdaptiveWalshFamilyDispatch`, which is currently broken by the
uncommitted `walshPieceBank → walshPieceProgBank` rename in
`AdaptiveWalshWireProducerReindex` (FamilyDispatch still uses the old
name).  Following that file's own §5b pattern, the needed row vocabulary
(`terminalRowEE`, `lvlRowEE`, `lvlRowEETot`, `pairEntry_bits`, `w_sq`,
`flatWalsh4`) is reproved inline verbatim; `idealRowEE`, `lowWin`,
`contractArity`, `walshBatchWidth`, `foldl_terminal_flatWalsh` come from
the importable `AdaptiveWalshErrorDischarge` closure (fresh oleans),
and `childLaneEmb`/`child_divisible`/`descend` from
`AdaptiveTape.LevelRecursion`/upstream (transitively imported there).

No `sorry`/`admit`/`native_decide`/custom axioms. -/

namespace AdaptiveTape.LvlBridge

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.LevelRecursion
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.EmissionError
open AdaptiveTape.EmissionErrorDischarge

/-! ## §1 Inlined row vocabulary (verbatim from PlanRealizesProd §5b/§5c)

Justification in the header: the migrated module is not importable in
the current cache.  Definitions are identical. -/

/-- `pairEntry` of two 2-bit letters ((1/2)·H⊗H entrywise). -/
theorem pairEntry_bits (b j : Fin 4) :
    KernelPass.pairEntry (PhysicalWalshBase.bits b) (PhysicalWalshBase.bits j) =
      if (b.val % 2 * (j.val % 2) + b.val / 2 * (j.val / 2)) % 2 = 0
        then (1 / 2 : ℚ) else -1 / 2 := by
  fin_cases b <;> fin_cases j <;>
    norm_num [KernelPass.pairEntry, show -(1 / 2 : ℚ) = -1 / 2 by ring] <;> decide

/-- `(SynchronizedPair.w : ℂ) * w = 1 / 2`. -/
theorem w_sq : ((SynchronizedPair.w : ℂ)) * (SynchronizedPair.w : ℂ) = 1 / 2 := by
  unfold SynchronizedPair.w
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The level-0 terminal row in consecutive-block addressing. -/
noncomputable def terminalRowEE (σ : Shape) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  let g := n / 4
  let b : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩
  ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
    (PhysicalWalshBase.bits j) : ℂ) * x (4 * g + j.val)

/-- The lane-restricted input as an `ℕ → ℂ` function. -/
noncomputable def laneRestrict {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) : ℕ → ℂ :=
  fun t => if ht : t < count A τ then y (e ⟨t, ht⟩).val else 0

/-- The lane-lifted child step for an arbitrary child row. -/
noncomputable def laneLvlStep {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ))
    (row : (ℕ → ℂ) → ℕ → ℂ) (y : ℕ → ℂ) (i : ℕ) : ℂ :=
  if hi : i < count A σ then
    if h : ∃ a, e a = ⟨i, hi⟩ then
      row (laneRestrict e y) (Classical.choose h).val
    else y i
  else y i

/-- The corrected level-indexed row (identical to PlanRealizesProd's). -/
noncomputable def lvlRowEE (A W : ℕ) :
    ∀ (l : ℕ) (σ : Shape), σ.level = l → W ^ l ∣ σ.pref → (ℕ → ℂ) → ℕ → ℂ
  | 0, σ, _, _, x, n => terminalRowEE σ x n
  | l + 1, σ, h, hd, x, n =>
    (((List.finRange A).flatMap fun axis =>
        (List.finRange W).map fun role =>
          laneLvlStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
            (lvlRowEE A W l (descend A W axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := W) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd))).foldl
      (fun y s => s y) x) n

theorem lvlRowEE_zero (A W : ℕ) (σ : Shape) (h : σ.level = 0) (hd : W ^ 0 ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) :
    lvlRowEE A W 0 σ h hd x n = terminalRowEE σ x n := rfl

/-- Total (proof-free) form of the corrected row (identical to
PlanRealizesProd's `lvlRowEETot`): `lvlRowEE` at `l := σ.level` when
divisible, else `0`. -/
noncomputable def lvlRowEETot (A W : ℕ) (σ : Shape) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if hd : W ^ σ.level ∣ σ.pref then
    lvlRowEE A W σ.level σ rfl hd x n
  else 0

/-! ## §2 Level-0 collapse and involutivity -/

/-- At level 0 the total corrected row is `terminalRowEE`
(`W ^ 0 = 1 ∣ pref` always). -/
theorem lvlRowEETot_level_zero {A W : ℕ} {σ : Shape} (hσ : σ.level = 0)
    (x : ℕ → ℂ) (n : ℕ) :
    lvlRowEETot A W σ x n = terminalRowEE σ x n := by
  unfold lvlRowEETot
  rw [dif_pos (by rw [hσ]; simp : W ^ σ.level ∣ σ.pref)]
  have hz := lvlRowEE_zero A W σ hσ (by simp) x n
  simpa [hσ] using hz

/-- The 2-bit Walsh row orthogonality. -/
theorem pairEntry_comp_pairEntry_B (b m : Fin 4) :
    (∑ j : Fin 4,
        (KernelPass.pairEntry (PhysicalWalshBase.bits b)
          (PhysicalWalshBase.bits j) : ℂ) *
        (KernelPass.pairEntry (PhysicalWalshBase.bits j)
          (PhysicalWalshBase.bits m) : ℂ)) =
      if b = m then 1 else 0 := by
  fin_cases b <;> fin_cases m <;>
    rw [Fin.sum_univ_four] <;>
    norm_num [pairEntry_bits] <;> decide

/-- **`T` is an involution**: `T σ₁ (T σ₂ x) n = x n`. -/
theorem terminalRowEE_involutive_B (σ₁ σ₂ : Shape) (x : ℕ → ℂ) (n : ℕ) :
    terminalRowEE σ₁ (terminalRowEE σ₂ x) n = x n := by
  have hform : ∀ (σ : Shape) (y : ℕ → ℂ) (m : ℕ),
      terminalRowEE σ y m =
        ∑ j : Fin 4,
          (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩)
            (PhysicalWalshBase.bits j) : ℂ) * y (4 * (m / 4) + j.val) :=
    fun σ y m => rfl
  rw [hform σ₁]
  have hinner : ∀ j : Fin 4,
      (terminalRowEE σ₂ x) (4 * (n / 4) + j.val) =
        ∑ i : Fin 4,
          (KernelPass.pairEntry (PhysicalWalshBase.bits j)
            (PhysicalWalshBase.bits i) : ℂ) * x (4 * (n / 4) + i.val) := by
    intro j
    rw [hform σ₂ x (4 * (n / 4) + j.val)]
    have h1 : (4 * (n / 4) + j.val) / 4 = n / 4 := by
      have hj : j.val < 4 := j.isLt; omega
    have h2 : (⟨(4 * (n / 4) + j.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = j := by
      apply Fin.ext; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    rw [h1, h2]
  simp_rw [hinner]
  have hdist : (∑ j : Fin 4,
      (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
        (PhysicalWalshBase.bits j) : ℂ) *
      (∑ i : Fin 4,
        (KernelPass.pairEntry (PhysicalWalshBase.bits j)
          (PhysicalWalshBase.bits i) : ℂ) * x (4 * (n / 4) + i.val))) =
    ∑ j : Fin 4, ∑ i : Fin 4,
      (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
        (PhysicalWalshBase.bits j) : ℂ) *
      ((KernelPass.pairEntry (PhysicalWalshBase.bits j)
          (PhysicalWalshBase.bits i) : ℂ) * x (4 * (n / 4) + i.val)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hdist, Finset.sum_comm]
  have hcollapse : ∀ i : Fin 4,
      (∑ j : Fin 4,
          (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
            (PhysicalWalshBase.bits j) : ℂ) *
          (KernelPass.pairEntry (PhysicalWalshBase.bits j)
            (PhysicalWalshBase.bits i) : ℂ)) =
        if (⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = i then 1 else 0 :=
    fun i => pairEntry_comp_pairEntry_B _ _
  have hfactor : ∀ i : Fin 4,
      (∑ j : Fin 4,
          (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
            (PhysicalWalshBase.bits j) : ℂ) *
          ((KernelPass.pairEntry (PhysicalWalshBase.bits j)
            (PhysicalWalshBase.bits i) : ℂ) * x (4 * (n / 4) + i.val))) =
        (∑ j : Fin 4,
          (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
            (PhysicalWalshBase.bits j) : ℂ) *
          (KernelPass.pairEntry (PhysicalWalshBase.bits j)
            (PhysicalWalshBase.bits i) : ℂ)) * x (4 * (n / 4) + i.val) := by
    intro i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ => hfactor i)]
  rw [Finset.sum_eq_single ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩]
  · rw [hcollapse, if_pos rfl, one_mul]
    have h4 : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    rw [h4]
  · intro i _ hi
    rw [hcollapse, if_neg (fun h => hi h.symm), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ## §3 Production schedule at small parameters (kernel-computed) -/

theorem contractArity_four : contractArity 4 = 70 := by decide

theorem contractArity_one : contractArity 1 = 70 := by decide

theorem contractArity_two : contractArity 2 = 70 := by decide

/-- `walshPieceDigits 70 4 = [2]` (kernel). -/
theorem walshPieceDigits_70_4 : walshPieceDigits 70 4 = [2] := by decide

/-- The production schedule at `(k, s) = (4, 4)` has exactly 2 pieces. -/
theorem schedule_k4_s4_length_two :
    (Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
      4 4 (componentBits 4)).length = 2 := by
  rw [contractArity_four]
  simp [Pieces.schedule, walshPieceDigits_70_4, Pieces.digit]

/-- Both production pieces at `(4, 4)` are level 0. -/
theorem schedule_k4_s4_levels :
    ∀ σ ∈ Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4), σ.level = 0 := by
  intro σ hσ
  rw [contractArity_four] at hσ
  rw [Pieces.mem_schedule] at hσ
  obtain ⟨j, t, rfl⟩ := hσ
  fin_cases j <;> rfl

/-- The production schedule at `(1, 1)` is empty (kernel). -/
theorem schedule_k1_s1_empty :
    Pieces.schedule (contractArity 1) (walshBatchWidth 1) (walshBatchWidth_pos 1)
      1 1 (componentBits 1) = [] := by
  rw [contractArity_one]
  simp [Pieces.schedule, walshPieceDigits]

/-- The production schedule at `(2, 2)`: one level-0 piece (kernel). -/
theorem schedule_k2_s2 :
    (Pieces.schedule (contractArity 2) (walshBatchWidth 2) (walshBatchWidth_pos 2)
      2 2 (componentBits 2)).length = 1 ∧
    ∀ σ ∈ Pieces.schedule (contractArity 2) (walshBatchWidth 2) (walshBatchWidth_pos 2)
        2 2 (componentBits 2), σ.level = 0 := by
  have hdig : walshPieceDigits 70 2 = [1] := by decide
  constructor
  · rw [contractArity_two]
    simp [Pieces.schedule, hdig, Pieces.digit]
  · intro σ hσ
    rw [contractArity_two] at hσ
    rw [Pieces.mem_schedule] at hσ
    obtain ⟨j, t, rfl⟩ := hσ
    have hj0 : (j : ℕ) = 0 := by
      have hlt := j.isLt
      simp only [hdig, List.length_cons, List.length_nil] at hlt
      omega
    show (j : ℕ) = 0
    exact hj0

/-! ## §4 The lvl folds at small cases -/

/-- **At `(k, s) = (4, 4)` the production lvl fold is the identity.** -/
theorem foldl_lvlRowEETot_k4_s4 (x : ℕ → ℂ) (n : ℕ) :
    ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4)).foldl
      (fun y σ => lvlRowEETot (contractArity 4) (walshBatchWidth 4) σ y) x) n = x n := by
  have hlen := schedule_k4_s4_length_two
  have hlev := schedule_k4_s4_levels
  obtain ⟨σ₁, σ₂, hsch⟩ :
      ∃ a b, Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4) = [a, b] := by
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    exact ⟨a, b, hab⟩
  rw [hsch]
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : σ₁.level = 0 := hlev σ₁ (by rw [hsch]; simp)
  have h2 : σ₂.level = 0 := hlev σ₂ (by rw [hsch]; simp)
  have e1 : lvlRowEETot (contractArity 4) (walshBatchWidth 4) σ₂ =
      terminalRowEE σ₂ := funext fun y => funext fun m => lvlRowEETot_level_zero h2 y m
  have e2 : lvlRowEETot (contractArity 4) (walshBatchWidth 4) σ₁ =
      terminalRowEE σ₁ := funext fun y => funext fun m => lvlRowEETot_level_zero h1 y m
  rw [e1, e2]
  exact terminalRowEE_involutive_B σ₁ σ₂ x n

/-- At `(1, 1)` the production lvl fold is the identity (empty schedule). -/
theorem foldl_lvlRowEETot_k1_s1 (x : ℕ → ℂ) (n : ℕ) :
    ((Pieces.schedule (contractArity 1) (walshBatchWidth 1) (walshBatchWidth_pos 1)
        1 1 (componentBits 1)).foldl
      (fun y σ => lvlRowEETot (contractArity 1) (walshBatchWidth 1) σ y) x) n = x n := by
  rw [schedule_k1_s1_empty]
  rfl

/-- At `(2, 2)` the lvl fold is one `terminalRowEE`. -/
theorem foldl_lvlRowEETot_k2_s2 (x : ℕ → ℂ) (n : ℕ) :
    ∃ σ : Shape, σ.level = 0 ∧
      ((Pieces.schedule (contractArity 2) (walshBatchWidth 2) (walshBatchWidth_pos 2)
          2 2 (componentBits 2)).foldl
        (fun y τ => lvlRowEETot (contractArity 2) (walshBatchWidth 2) τ y) x) n =
        terminalRowEE σ x n := by
  obtain ⟨hlen, hlev⟩ := schedule_k2_s2
  obtain ⟨σ, hsch⟩ :
      ∃ a, Pieces.schedule (contractArity 2) (walshBatchWidth 2) (walshBatchWidth_pos 2)
        2 2 (componentBits 2) = [a] := by
    obtain ⟨a, ha⟩ : ∃ a, Pieces.schedule (contractArity 2) (walshBatchWidth 2)
        (walshBatchWidth_pos 2) 2 2 (componentBits 2) = [a] := by
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨a, ha⟩
    exact ⟨a, ha⟩
  refine ⟨σ, hlev σ (by rw [hsch]; simp), ?_⟩
  rw [hsch]
  simp only [List.foldl_cons, List.foldl_nil]
  exact lvlRowEETot_level_zero (hlev σ (by rw [hsch]; simp)) x n

/-! ## §5 flatWalsh entries at `(4, 4)` and `(1, 1)` -/

theorem lowWin_four_four : lowWin 4 4 (by norm_num) = Finset.univ := by
  ext i
  simp only [lowWin, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => i.isLt⟩

/-- `flatWalsh (lowWin 4 4 _) ⟨2,_⟩ ⟨2,_⟩ = -1/4`:
`fullFlat` gives `∏ p : Fin 4, bitFactor (2.testBit p) (2.testBit p)`;
bit `1` is the only set bit of `2`, so the product is `-w^4 = -1/4`
using `w_sq : w * w = 1/2`. -/
theorem flatWalsh_k4_entry_two_two :
    BoxFin.flatWalsh (lowWin 4 4 (by norm_num)) ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ = -1 / 4 := by
  rw [lowWin_four_four, FlatWalshKernel.fullFlat, Fin.prod_univ_four]
  have h0 : ((2 : ℕ).testBit (0 : Fin 4).val) = false := by decide
  have h1 : ((2 : ℕ).testBit (1 : Fin 4).val) = true := by decide
  have h2 : ((2 : ℕ).testBit (2 : Fin 4).val) = false := by decide
  have h3 : ((2 : ℕ).testBit (3 : Fin 4).val) = false := by decide
  rw [h0, h1, h2, h3]
  simp only [FlatWalshKernel.bitFactor, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    ite_false, ite_true]
  have hw2 : (SynchronizedPair.w : ℂ) ^ 2 = 1 / 2 := by
    rw [pow_two]; exact w_sq
  have hw4 : (SynchronizedPair.w : ℂ) ^ 4 = 1 / 4 := by
    have h : (SynchronizedPair.w : ℂ) ^ 4 = ((SynchronizedPair.w : ℂ) ^ 2) ^ 2 := by ring
    rw [h, hw2]
    norm_num
  simp only [Bool.false_eq_true, ite_false]
  linear_combination -hw4

/-- `(flatWalsh (lowWin 4 4 _) *ᵥ δ₂) 2 = -1/4`. -/
theorem flatWalsh_lowWin_k4_apply_two :
    (BoxFin.flatWalsh (lowWin 4 4 (by norm_num)) *ᵥ
        (fun i : Fin (2 ^ 4) => (fun m => if m = 2 then (1 : ℂ) else 0) i.val))
      ⟨2, by norm_num⟩ = -1 / 4 := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single_of_mem (⟨2, by norm_num⟩ : Fin (2 ^ 4)) (Finset.mem_univ _)]
  · rw [flatWalsh_k4_entry_two_two]
    simp
  · intro i _ hi2
    have hi2v : i.val ≠ 2 := by
      intro h
      exact hi2 (Fin.ext h)
    simp [hi2v]

/-- At `(1, 1)`: `(flatWalsh (lowWin 1 1 _) *ᵥ δ₀) 0 ≠ 1`
(entry `w = (√2)⁻¹ ≠ 1`). -/
theorem flatWalsh_lowWin_k1_apply_zero_ne :
    (BoxFin.flatWalsh (lowWin 1 1 (by norm_num)) *ᵥ
        (fun i : Fin (2 ^ 1) => (fun m => if m = 0 then (1 : ℂ) else 0) i.val))
      ⟨0, by norm_num⟩ ≠ 1 := by
  have hwin : lowWin 1 1 (by norm_num : 1 ≤ 1) = Finset.univ := by
    ext i
    simp only [lowWin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => i.isLt⟩
  rw [hwin, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single_of_mem (⟨0, by norm_num⟩ : Fin (2 ^ 1)) (Finset.mem_univ _)]
  · rw [FlatWalshKernel.fullFlat, Fin.prod_univ_one]
    simp only [FlatWalshKernel.bitFactor]
    have hz : ∀ p : Fin 1, ((0 : ℕ).testBit p.val) = false := by intro p; fin_cases p; decide
    simp only [hz, FlatWalshKernel.bitFactor, Bool.false_and, ite_false, mul_one]
    intro h
    have hR : (SynchronizedPair.w : ℝ) = 1 := by
      have hre := congrArg Complex.re h
      simpa using hre
    unfold SynchronizedPair.w at hR
    have hsqrt : Real.sqrt 2 = 1 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h' : (Real.sqrt 2)⁻¹ = 1 := hR
      rw [inv_eq_one] at h'
      exact h'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsqrt] at hsq
    norm_num at hsq
  · intro i _ hi2
    have hi2v : i.val ≠ 0 := by
      intro h
      exact hi2 (Fin.ext h)
    simp [hi2v]

/-! ## §6 Refutations -/

/-- **lvl fold ≠ flatWalsh (universal form refuted at production `(4,4)`)**. -/
theorem not_foldl_lvlRowEETot_eq_flatWalsh :
    ¬ ∀ {k : ℕ} (hs : k = 4) (u : ℕ → ℂ) (n : ℕ) (hn : n < 2 ^ k),
      ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
          k k (componentBits k)).foldl
        (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y) u) n =
      (BoxFin.flatWalsh (lowWin k k (by omega)) *ᵥ (fun i => u i.val)) ⟨n, hn⟩ := by
  intro H
  have h := H (k := 4) rfl (fun m => if m = 2 then (1 : ℂ) else 0) 2 (by norm_num)
  rw [foldl_lvlRowEETot_k4_s4, flatWalsh_lowWin_k4_apply_two] at h
  simp only [] at h
  norm_num at h

/-- At `(4,4)`, `δ₂`: lvl fold `≠` flatWalsh target. -/
theorem lvlFold_k4_s4_ne_flatWalsh :
    ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4)).foldl
      (fun y σ => lvlRowEETot (contractArity 4) (walshBatchWidth 4) σ y)
      (fun m => if m = 2 then (1 : ℂ) else 0)) 2 ≠
    (BoxFin.flatWalsh (lowWin 4 4 (by norm_num)) *ᵥ
      (fun i : Fin (2 ^ 4) => (fun m => if m = 2 then (1 : ℂ) else 0) i.val))
      ⟨2, by norm_num⟩ := by
  rw [foldl_lvlRowEETot_k4_s4, flatWalsh_lowWin_k4_apply_two]
  simp only []
  norm_num

/-- **Ideal fold at `(4,4)` is flatWalsh** (via `foldl_terminal_flatWalsh`
+ `activeRow_zero`, since `4 % 2 = 0`). -/
theorem idealFold_k4_s4_eq_flatWalsh (u : ℕ → ℂ) :
    (fun z : Fin (2 ^ 4) =>
      ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
          4 4 (componentBits 4)).foldl
        (fun y σ => idealRowEE (contractArity 4) σ y) u) z.val) =
    BoxFin.flatWalsh (lowWin 4 4 (by norm_num)) *ᵥ (fun i => u i.val) := by
  have h := EmissionErrorDischarge.foldl_terminal_flatWalsh (k := 4) (s := 4) (by norm_num) u
  have h0 : (4 : ℕ) % 2 = 0 := by norm_num
  rw [h0] at h
  simp only [OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_zero] at h
  exact h

/-- **`LvlFoldEqIdealFold` is FALSE at production `(4,4)`** (lvl = identity,
ideal = flatWalsh, at `δ₂`, row `2`: `1 ≠ -1/4`). -/
theorem not_lvlFold_eq_idealFold_k4_s4 :
    ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4)).foldl
      (fun y σ => lvlRowEETot (contractArity 4) (walshBatchWidth 4) σ y)
      (fun m => if m = 2 then (1 : ℂ) else 0)) 2 ≠
    ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4)).foldl
      (fun y σ => idealRowEE (contractArity 4) σ y)
      (fun m => if m = 2 then (1 : ℂ) else 0)) 2 := by
  rw [foldl_lvlRowEETot_k4_s4]
  have hId := idealFold_k4_s4_eq_flatWalsh (fun m => if m = 2 then (1 : ℂ) else 0)
  have h2 := congrFun hId ⟨2, by norm_num⟩
  rw [flatWalsh_lowWin_k4_apply_two] at h2
  rw [show ((Pieces.schedule (contractArity 4) (walshBatchWidth 4) (walshBatchWidth_pos 4)
        4 4 (componentBits 4)).foldl
      (fun y σ => idealRowEE (contractArity 4) σ y)
      (fun m => if m = 2 then (1 : ℂ) else 0)) 2 = -1 / 4 from h2]
  simp only []
  norm_num

/-- **Already at `(1,1)` lvl fold ≠ flatWalsh** (empty fold vs entry `w`). -/
theorem foldl_lvlRowEETot_k1_s1_ne_flatWalsh :
    ((Pieces.schedule (contractArity 1) (walshBatchWidth 1) (walshBatchWidth_pos 1)
        1 1 (componentBits 1)).foldl
      (fun y σ => lvlRowEETot (contractArity 1) (walshBatchWidth 1) σ y)
      (fun m => if m = 0 then (1 : ℂ) else 0)) 0 ≠
    (BoxFin.flatWalsh (lowWin 1 1 (by norm_num)) *ᵥ
      (fun i : Fin (2 ^ 1) => (fun m => if m = 0 then (1 : ℂ) else 0) i.val))
      ⟨0, by norm_num⟩ := by
  rw [foldl_lvlRowEETot_k1_s1]
  simp only []
  exact fun h => flatWalsh_lowWin_k1_apply_zero_ne h.symm

/-- At `(1,1)` lvl fold = ideal fold (both empty). -/
theorem foldl_lvl_k1_s1_eq_ideal :
    ∀ (u : ℕ → ℂ) (n : ℕ),
      ((Pieces.schedule (contractArity 1) (walshBatchWidth 1) (walshBatchWidth_pos 1)
          1 1 (componentBits 1)).foldl
        (fun y σ => lvlRowEETot (contractArity 1) (walshBatchWidth 1) σ y) u) n =
      ((Pieces.schedule (contractArity 1) (walshBatchWidth 1) (walshBatchWidth_pos 1)
          1 1 (componentBits 1)).foldl
        (fun y σ => idealRowEE (contractArity 1) σ y) u) n := by
  intro u n
  rw [schedule_k1_s1_empty]
  rfl

end AdaptiveTape.LvlBridge

#print axioms AdaptiveTape.LvlBridge.foldl_lvlRowEETot_k4_s4
#print axioms AdaptiveTape.LvlBridge.not_foldl_lvlRowEETot_eq_flatWalsh
#print axioms AdaptiveTape.LvlBridge.lvlFold_k4_s4_ne_flatWalsh
#print axioms AdaptiveTape.LvlBridge.idealFold_k4_s4_eq_flatWalsh
#print axioms AdaptiveTape.LvlBridge.not_lvlFold_eq_idealFold_k4_s4
#print axioms AdaptiveTape.LvlBridge.foldl_lvlRowEETot_k1_s1_ne_flatWalsh
#print axioms AdaptiveTape.LvlBridge.foldl_lvl_k1_s1_eq_ideal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
