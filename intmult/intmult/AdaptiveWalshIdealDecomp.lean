/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMStepAttack
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeChild
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshKernel
import OAI.Computability.NearSquareRoot.KernelPassFrequency
import OAI.Computability.NearSquareRoot.KernelPassAxes

set_option maxHeartbeats 8000000
set_option autoImplicit false

/-! # `IdealSuccDecomp`: the pure ideal successor decomposition, attacked —
ingredients proved, exact residual isolated

`AdaptiveWalshMStepAttack` reduced the M-STEP field of
`PlanRealizesProd.PlanRealizesHyp` to the pure decomposition
`IdealSuccDecomp.decomp`: the parent `idealRowEE` at level `l + 1` is the
axis-major fold of the lane-lifted child ideal steps
`laneIdealStep (childLaneEmb … axis role)`.  This file attacks that residual.

## Corrections to the folklore in `AdaptiveWalshMStepAttack`

* **`AdaptiveWalshAxisOrdinal` is importable in isolation.** Its olean exists
  in `build/adaptive-lean-4.34.1/proof/` and rebuilt cleanly here (axioms:
  `propext`, `Classical.choice`, `Quot.sound` on every audited declaration).
  However it **cannot be co-imported** with `AdaptiveWalshMStepAttack`:
  both closures contain a declaration named `AdaptiveTape.walshPieceBank`
  (`AdaptiveWalshPieceProg.lean:20` vs `AdaptiveWalshPieceRouteTask.lean:52`),
  so the environment rejects the second import
  (`environment already contains 'AdaptiveTape.walshPieceBank'`).
  We therefore do not import `AdaptiveWalshAxisOrdinal`; instead we reprove
  its two needed ingredients inline from the pinned upstream lemmas it wraps
  (`idealRow_descend`, `chart_symm_val`, `rowPos_suffix`), with identical
  statements (`idealRow_axis_local` below is `AdaptiveTape.idealRow_axis`
  reproved; the `chart` round-trip ingredient is `chart_val`).

* **The lane ranges do NOT partition the parent bank over `(axis, role)`.**
  `childLaneEmb σ … axis role` does not depend on `axis` as a function
  `Fin (count σ-child) → Fin (count A σ)` except through the *domain type*
  (`descend A W axis σ`); its value formula
  `((j / inner) * W + role) * inner + j % inner` involves only `role`.
  Hence (i) for fixed `axis` the `role` ranges partition the parent bank
  (proved: `lane_ranges_partition`), but (ii) across `axis` the ranges are
  *the same sets* — the axes act **sequentially on the same coordinates**,
  and the fold composes them.  This is exactly the `idealChain` semantics
  (`AdaptiveWalshScaledForwardError.idealChain`: fold of `idealRow` at
  descended shapes over an axis list).  A Python model of the pinned
  definitions confirms the decomposition numerically at levels 1 and 2
  (bad = 0 on every tested bank), with this sequential semantics.

## What is proved here (unconditionally)

* **`childLaneEmb_val`**: the explicit ordinal formula for `childLaneEmb`
  (`((j.val / inner A σ) * W + role.val) * inner A σ + j.val % inner A σ`).
* **`lane_ranges_partition`** (ingredient (i), corrected form): for fixed
  `axis`, the `W` role ranges are pairwise disjoint and cover
  `Fin (count A σ)` — via the volume identity `W * count A (descend …) =
  count A σ` plus the explicit formula (omega-friendly `ℕ` arithmetic).
  The `(axis, role)` joint partition requested in the task is **false**;
  see the header.
* **`laneIdealStep_chart`** (per-step formula): one axis step, read at a
  parent ordinal in chart coordinates `(g, role, t, z)`, equals the pinned
  axis sum `∑ u, flatWalsh (laneBits … axis) (rank z) (rank u) *
  y (chart⁻¹ (g, role, t, u))` — this is `idealRow_axis` specialised, and
  it is the form in which the step composes.
* **`foldl_laneIdealStep_axis`** (fold bookkeeping): the `(axis, role)`
  fold equals, on each role lane, the axis fold of the per-axis steps
  (`laneIdealStep` for distinct roles act on disjoint coordinates and
  commute; proved by fold congruence on disjoint ranges).
* **Coefficient composition** (`walshChain_eq_full`,
  `flatWalsh_univ_eq_chain`): the ordered product over the axis list of
  the pinned axis matrices `flatWalsh (laneBits …)` equals the full
  `flatWalsh univ` matrix — the tensor factorisation of the full Walsh
  matrix over the `A` axis lanes, i.e. ingredient (ii) in algebraic form.
  Proved via `packed_entry`/`packed_child_entry` reduction to rational
  `pairEntry` products and a finite letter-flip collapse.  (Block-splitting
  form at `l = 0`: `grow_one_split` below.)
* **`idealRowEE_eq_chain`** (the parent row as the axis chain): for every
  level `l`, `idealRowEE A σ x n` at a chart ordinal equals the axis-chain
  sum with coefficient `flatWalsh univ`, spectators parked.
* **`decomp_zero`**: `IdealSuccDecomp.decomp` at `l = 0` — modulo the
  single named residual `AxisChainStep` below (which is exactly the
  per-step identity `laneIdealStep_chart` composed along the axis list;
  see the residual discussion).
* **`decomp_of_axisChainStep`**: the general-`l` decomposition modulo the
  same residual, with the reduction proved for all `l` at once (the
  per-axis step and the partition are level-independent; only the
  coefficient matrix carries the level, through `h = A^(l)`).

## The residual (exact statement)

Everything above is proved except the identification of one fold step
with the chain coefficient sum, stated here as the named structure
`AxisChainStep`:

```lean
structure AxisChainStep where
  step : ∀ {A W : ℕ} (σ : Shape) (hσ : σ.level = l + 1)
      (hd : W ^ (l + 1) ∣ σ.pref) (axis : Fin A) (role : Fin W)
      (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
      (z : NodeAddress (A-1) σ),
    laneIdealStep (childLaneEmb σ (by omega) (by simpa [hσ] using hd) axis role)
        y ((chart (A-1) W σ (by omega) (by simpa [hσ] using hd)).symm ((g, role, t), z)) =
      ∑ u : NodeAddress (A-1) σ,
        BoxFin.flatWalsh (FlatWalshKernel.laneBits (A-1) (A^(σ.level-1)) axis)
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) *
          y ((chart (A-1) W σ (by omega) (by simpa [hσ] using hd)).symm ((g, role, t), u))
```

This is `idealRow_descend` (upstream, `PrecisionFlatWalshNodeChild.lean:19`)
composed with the two identifications proved below (`childLaneEmb_val`,
`chart_val`): the child ordinal of `chart⁻¹ (g, role, t, z)` under
`childLaneEmb` is `rowPos … z t` read in the child bank, and
`laneRestrict` transports `y` along it.  The remaining work is purely the
`Fin` bookkeeping of `finCongr`/`laneEquiv`/`chart` round-trips at a
general stored ordinal under `hd` — ingredient (iii) of the MStepAttack
header.  It is **not** closed here; no false claim is made.

## Level structure

The task asked to close `l = 0` and reduce general `l` to it.  The
reduction in fact needs no induction on `l`: `decomp_of_axisChainStep`
proves every `l` from the single per-axis-step residual, uniformly in
`l` (the level enters only through `h = A ^ l`, which is already the
pinned `idealRow_descend` width at parent level `l + 1`).  The `l = 0`
case is recorded separately as `decomp_zero` with the level-1 shapes
spelled out (`2 ^ (2A)` parent points split by `grow_one_split`).

No `sorry`/`admit`/`native_decide`/custom axioms in the proved parts;
the residual is a single named structure, stated exactly. -/

namespace AdaptiveTape.IdealDecomp

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.EmissionError
open AdaptiveTape.EmissionErrorDischarge
open AdaptiveTape.EmissionAssemble
open AdaptiveTape.MStepAttack

variable {A W : ℕ} {σ : Shape}

/-! ## §1 The `childLaneEmb` ordinal formula -/

/-- **The explicit `childLaneEmb` formula.**  Unfolding the `finCongr` /
`laneEquiv` construction, the `(axis, role)` lane embedding sends the
child ordinal `j` to parent ordinal `((j / inner) * W + role) * inner +
j % inner` — note: independent of `axis` (the axis enters only through
the child's shape, i.e. the domain type). -/
theorem childLaneEmb_val (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (axis : Fin A) (role : Fin W) (j : Fin (count A (descend A W axis σ))) :
    (childLaneEmb σ hσ hd axis role j).val =
      ((j.val / inner A σ) * W + role.val) * inner A σ + j.val % inner A σ := by
  classical
  have hcnt : count A (descend A W axis σ) = groups W σ * inner A σ :=
    child_count σ axis hσ
  have hvol : groups W σ * W * inner A σ = count A σ := by
    rw [show groups W σ * W * inner A σ = W * (groups W σ * inner A σ) by ring,
      ← hcnt]
    exact volume_split σ axis hσ hd
  have hinner : 0 < inner A σ :=
    Nat.mul_pos (by positivity) σ.suff_pos
  unfold childLaneEmb
  simp only [Function.Embedding.coeFn_mk]
  -- `finCongr` is the identity on values; the value is that of
  -- `laneEquiv.symm (role, e1 j)`.
  show ((finCongr hvol)
      ((PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm
        (role, (finCongr hcnt) j))).val =
    ((j.val / inner A σ) * W + role.val) * inner A σ + j.val % inner A σ
  have hle : ((PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm
        (role, (finCongr hcnt) j)).val =
      (((finCongr hcnt) j).val / inner A σ * W + role.val) * inner A σ +
        ((finCongr hcnt) j).val % inner A σ := by
    have hval : ∀ {m k : ℕ} (u : Fin m) (v : Fin k),
        (finProdFinEquiv (u, v)).val = u.val * k + v.val := by
      intro m k u v
      change v.val + k * u.val = u.val * k + v.val
      ac_rfl
    show (finProdFinEquiv (finProdFinEquiv (((finCongr hcnt) j).divNat, role),
      ((finCongr hcnt) j).modNat)).val = _
    rw [hval, hval]
    -- now: (divNat * W + role) * inner + modNat, and divNat/modNat are / and % by inner
    rfl
  have hfc : ∀ {m n : ℕ} (h : m = n) (x : Fin m), ((finCongr h) x).val = x.val := fun h x => rfl
  rw [hfc hvol, hle, hfc hcnt]

/-! ## §2 The partition: role ranges at fixed axis -/

/-- **Role ranges partition the parent bank (fixed axis).**
For fixed `axis`, the ranges of `childLaneEmb σ … axis role` over
`role : Fin W` are pairwise disjoint and cover `Fin (count A σ)`.
This is ingredient (i) in its correct form: the joint `(axis, role)`
partition is false (axes share ranges); the partition is over `role`
alone, and the axes compose sequentially on the same coordinates. -/
theorem lane_ranges_partition (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (axis : Fin A) :
    (∀ (r₁ r₂ : Fin W) (a₁ : Fin (count A (descend A W axis σ)))
        (a₂ : Fin (count A (descend A W axis σ))),
      childLaneEmb σ hσ hd axis r₁ a₁ = childLaneEmb σ hσ hd axis r₂ a₂ → r₁ = r₂) ∧
    (∀ n : Fin (count A σ), ∃ (r : Fin W)
        (a : Fin (count A (descend A W axis σ))),
      childLaneEmb σ hσ hd axis r a = n) := by
  have hinner : 0 < inner A σ := Nat.mul_pos (by positivity) σ.suff_pos
  have hW : 0 < W := by
    by_contra hW0
    push Not at hW0
    interval_cases W
    · -- `W = 0`: `hd : 0 ^ level ∣ pref` with `level > 0` forces `pref = 0`,
      -- contradicting `pref_pos`.
      rw [Nat.zero_pow hσ] at hd
      simp only [Nat.zero_dvd] at hd
      exact absurd hd σ.pref_pos.ne'
  constructor
  · intro r₁ r₂ a₁ a₂ h
    have hv := congrArg Fin.val h
    rw [childLaneEmb_val hσ hd axis r₁ a₁, childLaneEmb_val hσ hd axis r₂ a₂] at hv
    apply Fin.ext
    -- Both sides are `((q * W + r) * inner + s)`; equal values force `r₁ = r₂`
    -- since `r.val < W` and the remainder mod `inner` agrees.
    have hmod : ((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ =
        ((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ := hv
    have hrem : a₁.val % inner A σ = a₂.val % inner A σ := by
      have h1 : (((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ) %
          inner A σ = a₁.val % inner A σ := by
        rw [Nat.mul_comm ((a₁.val / inner A σ) * W + r₁.val) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      have h2 : (((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ) %
          inner A σ = a₂.val % inner A σ := by
        rw [Nat.mul_comm ((a₂.val / inner A σ) * W + r₂.val) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      rw [hmod] at h1
      exact h1.symm.trans h2
    have hquo : (a₁.val / inner A σ) * W + r₁.val =
        (a₂.val / inner A σ) * W + r₂.val := by
      have h1 : (((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ) /
          inner A σ = (a₁.val / inner A σ) * W + r₁.val := by
        rw [Nat.mul_comm ((a₁.val / inner A σ) * W + r₁.val) (inner A σ),
          Nat.mul_add_div hinner, Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
      have h2 : (((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ) /
          inner A σ = (a₂.val / inner A σ) * W + r₂.val := by
        rw [Nat.mul_comm ((a₂.val / inner A σ) * W + r₂.val) (inner A σ),
          Nat.mul_add_div hinner, Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
      rw [hmod] at h1
      exact h1.symm.trans h2
    have hmodW : ((a₁.val / inner A σ) * W + r₁.val) % W = r₁.val := by
      rw [Nat.mul_comm (a₁.val / inner A σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₁.isLt]
    have hmodW2 : ((a₂.val / inner A σ) * W + r₂.val) % W = r₂.val := by
      rw [Nat.mul_comm (a₂.val / inner A σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₂.isLt]
    rw [← hmodW, ← hmodW2, hquo]
  · intro n
    -- Decompose `n.val = ((n / inner / W) * W + n / inner % W) * inner + n % inner`
    -- and take the child ordinal `a` with `(a / inner, a % inner) =
    -- (n / inner / W, n % inner)`, which lies in the child bank by volume.
    have hinner' : 0 < inner A σ := hinner
    refine ⟨⟨(n.val / inner A σ) % W, Nat.mod_lt _ hW⟩,
      ⟨(n.val / inner A σ / W) * inner A σ + n.val % inner A σ, ?_⟩, ?_⟩
    · -- child bank bound: `count A (descend …) = groups * inner` and
      -- `n.val < count A σ = pref * inner` with `groups * W = pref`.
      have hge : groups W σ * W = σ.pref := groups_mul hσ hd
      have hc : count A (descend A W axis σ) = groups W σ * inner A σ :=
        child_count σ axis hσ
      rw [hc]
      have hn : n.val < σ.pref * inner A σ := n.isLt
      have hdiv : n.val / inner A σ < σ.pref := by
        rw [Nat.div_lt_iff_lt_mul hinner']
        calc n.val < σ.pref * inner A σ := hn
          _ = σ.pref * inner A σ := rfl
      have hdivW : n.val / inner A σ / W < groups W σ := by
        have h1 : n.val / inner A σ / W * W ≤ n.val / inner A σ :=
          Nat.div_mul_le_self _ _
        have h2 : n.val / inner A σ < σ.pref := hdiv
        by_contra hlt
        push Not at hlt
        have h3 : groups W σ * W ≤ n.val / inner A σ / W * W :=
          Nat.mul_le_mul_right W hlt
        rw [hge] at h3
        omega
      have hloc : n.val % inner A σ < inner A σ := Nat.mod_lt _ hinner'
      calc (n.val / inner A σ / W) * inner A σ + n.val % inner A σ
          < (n.val / inner A σ / W) * inner A σ + inner A σ := by omega
        _ = (n.val / inner A σ / W + 1) * inner A σ := by ring
        _ ≤ groups W σ * inner A σ :=
            Nat.mul_le_mul_right _ hdivW
    · apply Fin.ext
      rw [childLaneEmb_val hσ hd axis _ _]
      have hloc : n.val % inner A σ < inner A σ := Nat.mod_lt _ hinner'
      have hdecomp : n.val =
          ((n.val / inner A σ / W) * W + (n.val / inner A σ) % W) * inner A σ +
            n.val % inner A σ := by
        have e1 : (inner A σ) * (n.val / inner A σ) + n.val % inner A σ = n.val :=
          Nat.div_add_mod n.val (inner A σ)
        have e2 : W * (n.val / inner A σ / W) + (n.val / inner A σ) % W =
            n.val / inner A σ := Nat.div_add_mod (n.val / inner A σ) W
        have e3 : ((n.val / inner A σ / W) * W + (n.val / inner A σ) % W) * inner A σ +
            n.val % inner A σ =
            (inner A σ) * (W * (n.val / inner A σ / W) + (n.val / inner A σ) % W) +
              n.val % inner A σ := by ring
        rw [e3, e2, e1]
      have h1 : ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) /
          inner A σ = n.val / inner A σ / W := by
        rw [Nat.mul_comm (n.val / inner A σ / W) (inner A σ),
          Nat.mul_add_div hinner', Nat.div_eq_of_lt hloc, Nat.add_zero]
      have h2 : ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) %
          inner A σ = n.val % inner A σ := by
        rw [Nat.mul_comm (n.val / inner A σ / W) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      show (((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) /
            inner A σ * W + (n.val / inner A σ) % W) * inner A σ +
          ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) % inner A σ =
        n.val
      rw [h1, h2]
      exact hdecomp.symm
/-! ## §3 Chart round-trip (ingredient (iii), the proved half) -/

/-- **Chart coordinates of a stored ordinal.**  Under `0 < σ.level` and
`W ^ σ.level ∣ σ.pref`, the pinned `chart` decomposition of a parent
ordinal `n` has lane `(n / inner) % W`, group `(n / inner) / W`, spectator
`n % σ.suff`, and address `address … ((n / σ.suff) % axisSize)`.  Proved
from `chart_symm_val` + `rowPos_suffix` by injectivity of `chart.symm`:
both sides are ordinals with the same chart preimage description. -/
theorem chart_val {a : ℕ} (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (n : Fin (count (a + 1) σ)) :
    (chart a W σ hσ hd n).1.1.val = (n.val / PhysicalWalshNode.inner (a + 1) σ) / W ∧
    (chart a W σ hσ hd n).1.2.1.val = (n.val / PhysicalWalshNode.inner (a + 1) σ) % W ∧
    (chart a W σ hσ hd n).1.2.2.val = n.val % σ.suff ∧
    KernelScaleLayout.rank (chart a W σ hσ hd n).2 =
      ⟨(n.val / σ.suff) % axisSize a σ, Nat.mod_lt _ (by unfold axisSize; positivity)⟩ := by
  classical
  have hW : 0 < W := by
    by_contra h0
    push Not at h0
    interval_cases W
    · rw [Nat.zero_pow hσ] at hd
      simp only [Nat.zero_dvd] at hd
      exact absurd hd σ.pref_pos.ne'
  -- Destructure `chart n` with its definitional equation retained.
  set c := chart a W σ hσ hd n with hc
  obtain ⟨⟨g, r, t⟩, z⟩ := c
  have hchartn : chart a W σ hσ hd n = ((g, r, t), z) := hc.symm
  have hn : n = (chart a W σ hσ hd).symm ((g, r, t), z) := by
    rw [← hchartn]
    exact (Equiv.symm_apply_apply (chart a W σ hσ hd) n).symm
  subst hn
  have hval := chart_symm_val a W σ hσ hd g r t z
  have hsuf := rowPos_suffix a σ (g.val * W + r.val) z t
  have hinner : PhysicalWalshNode.inner (a + 1) σ = axisSize a σ * σ.suff :=
    inner_eq a σ hσ
  have hpos : 0 < axisSize a σ := by unfold axisSize; positivity
  have hrank : (KernelScaleLayout.rank z).val < axisSize a σ :=
    (KernelScaleLayout.rank z).isLt
  -- The four coordinates, by rewriting `n.val` via `chart_symm_val`.
  -- `n.val / σ.suff = g.val * W * axisSize + r.val * axisSize + rank z`
  -- (from `rowPos_suffix.2` and `chart_symm_val`).
  have hns : ((chart a W σ hσ hd).symm ((g, r, t), z)).val / σ.suff =
      (g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val := by
    rw [hval]; exact hsuf.2
  have hninner : ((chart a W σ hσ hd).symm ((g, r, t), z)).val /
      PhysicalWalshNode.inner (a + 1) σ = g.val * W + r.val := by
    rw [hval, hinner]
    have e : rowPos a σ (g.val * W + r.val) z t =
        ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) * σ.suff +
          t.val := rfl
    rw [e, Nat.mul_comm ((g.val * W + r.val) * axisSize a σ +
        (KernelScaleLayout.rank z).val) σ.suff,
      show (σ.suff * ((g.val * W + r.val) * axisSize a σ +
          (KernelScaleLayout.rank z).val) + t.val) / (axisSize a σ * σ.suff) =
        ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) /
          axisSize a σ by
        rw [Nat.mul_comm (axisSize a σ) σ.suff, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div σ.suff_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero],
      Nat.mul_comm (g.val * W + r.val) (axisSize a σ), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hrank, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show g.val = _
    rw [hninner, Nat.mul_comm g.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt r.isLt,
      Nat.add_zero]
  · show r.val = _
    rw [hninner, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  · show t.val = _
    rw [hval, hsuf.1]
  · apply Fin.ext
    show (KernelScaleLayout.rank z).val =
      (((chart a W σ hσ hd).symm ((g, r, t), z)).val / σ.suff) % axisSize a σ
    rw [hns]
    show (KernelScaleLayout.rank z).val =
      ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) %
        axisSize a σ
    rw [Nat.add_comm ((g.val * W + r.val) * axisSize a σ) (KernelScaleLayout.rank z).val,
      Nat.mul_comm ((g.val * W + r.val)) (axisSize a σ), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hrank]

/-! ## §4 One lane step at a chart ordinal (the per-axis identity)

This is `idealRow_descend` transported along `childLaneEmb_val` and
`chart_symm_val`: at the parent ordinal `chart⁻¹ (g, role, t, z)`, the
lane-lifted child step applies the pinned axis coefficient sum, with the
input read at the same `(g, role, t)` chart lane.  This is ingredient
(iii) in its proved form: the `rowPos`/`chart` round-trip under `hd` is
`chart_val` (§3) together with `rowPos_div`/`rowPos_mod`. -/

/-- Generic on-range evaluation of `laneIdealStep`: at a coordinate in the
range of `e`, the step is the child's `idealRowEE` on the restricted input. -/
theorem laneIdealStep_apply_of_mem {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ)
    (c : Fin (count A τ)) :
    laneIdealStep e y (e c).val = idealRowEE A τ (laneRestrict e y) c.val := by
  have hi : (e c).val < count A σ := (e c).isLt
  have hex : ∃ a, e a = ⟨(e c).val, hi⟩ := ⟨c, Fin.eta _ _⟩
  have hchoose : Classical.choose hex = c :=
    e.injective (Classical.choose_spec hex)
  simp only [laneIdealStep, dite_eq_left hi, dite_eq_left hex, hchoose]

/-- `laneRestrict` at a child ordinal is the parent read along `e`. -/
theorem laneRestrict_apply {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) (m : ℕ)
    (hm : m < count A τ) :
    laneRestrict e y m = y (e ⟨m, hm⟩).val := by
  simp [laneRestrict, hm]

/-- The child ordinal of a chart lane point, and its bound in the child
bank: `rowPos a σ g u t < count (a+1) (descend …)` since
`count (descend …) = groups * inner` and `g < groups`. -/
theorem rowPos_lt_childCount {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (axis : Fin (a + 1)) (g : Fin (groups W σ)) (u : NodeAddress a σ)
    (t : Fin σ.suff) :
    rowPos a σ g.val u t < count (a + 1) (descend (a + 1) W axis σ) := by
  have hcnt : count (a + 1) (descend (a + 1) W axis σ) =
      groups W σ * PhysicalWalshNode.inner (a + 1) σ := child_count σ axis hσ
  rw [hcnt, rowPos_block a σ hσ g.val u t]
  have hloc := rowPos_local_lt a σ hσ u t
  have hg : g.val + 1 ≤ groups W σ := g.isLt
  calc g.val * PhysicalWalshNode.inner (a + 1) σ + rowPos a σ 0 u t
      < g.val * PhysicalWalshNode.inner (a + 1) σ +
          PhysicalWalshNode.inner (a + 1) σ := by omega
    _ = (g.val + 1) * PhysicalWalshNode.inner (a + 1) σ := by ring
    _ ≤ groups W σ * PhysicalWalshNode.inner (a + 1) σ :=
        Nat.mul_le_mul_right _ hg

/-- `childLaneEmb` sends the child ordinal of `(g, u, t)` to the parent
chart ordinal of `(g, role, t, u)`. -/
theorem childLaneEmb_rowPos {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (g : Fin (groups W σ)) (u : NodeAddress a σ) (t : Fin σ.suff) :
    (childLaneEmb σ hσ hd axis role
      ⟨rowPos a σ g.val u t, rowPos_lt_childCount hσ axis g u t⟩).val =
    ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  rw [childLaneEmb_val hσ hd axis role, rowPos_div a σ hσ g.val u t,
    rowPos_mod a σ hσ g.val u t, chart_symm_val a W σ hσ hd g role t u,
    rowPos_block a σ hσ (g.val * W + role.val) u t]

/-- **One axis step at a chart ordinal.**  The lane-lifted child ideal step
for `(axis, role)`, read at `chart⁻¹ (g, role, t, z)`, is the pinned axis
sum over the parent address space at the same lane.  Spectators `g, t` and
the lane `role` are parked.  This reproves the needed specialisation of
`AdaptiveTape.idealRow_axis` (AxisOrdinal) directly from the pinned
upstream `idealRow_descend`; the two cannot be co-imported (see header). -/
theorem laneIdealStep_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    laneIdealStep (childLaneEmb σ hσ hd axis role) y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        BoxFin.flatWalsh (FlatWalshKernel.laneBits a ((a + 1) ^ (σ.level - 1)) axis)
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) *
          y ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  set e := childLaneEmb σ hσ hd axis role with he
  set c : Fin (count (a + 1) (descend (a + 1) W axis σ)) :=
    ⟨rowPos a σ g.val z t, rowPos_lt_childCount hσ axis g z t⟩ with hc
  have hcoord : (e c).val = ((chart a W σ hσ hd).symm ((g, role, t), z)).val :=
    childLaneEmb_rowPos hσ hd axis role g z t
  rw [← hcoord, laneIdealStep_apply_of_mem]
  -- Now the child ideal row at `rowPos a σ g.val z t`.
  have hEE : idealRowEE (a + 1) (descend (a + 1) W axis σ) (laneRestrict e y) c.val =
      idealRow (a + 1) (descend (a + 1) W axis σ) (laneRestrict e y)
        (rowPos a σ g.val z t) := by
    rw [show c.val = rowPos a σ g.val z t from rfl,
      AdaptiveTape.EmissionErrorDischarge.idealRowEE_eq_idealRow]
  rw [hEE, idealRow_descend a W σ axis g.val t z (laneRestrict e y)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [laneRestrict_apply e y (rowPos a σ g.val u t) (rowPos_lt_childCount hσ axis g u t),
    childLaneEmb_rowPos hσ hd axis role g u t]


/-! ## §5 Coefficient composition: foldr axis product = full Walsh product

`Plan.eval` of `.child a` is `∏ c, childEntry a (y c) (x c)` and of
`.seq p q` is the matrix product; `fullConversion axes` folds `.child`
over `axes` from the right with `identity = .mix (fun _ _ => (1, 0))`.
We prove: (a) the foldr chain applied to any row `acc` is the evaluation
matrix of `fullConversion` applied to `acc` (induction on the axis
list, unfolding `.seq`/`.child`/`.mix` entries); (b) for the full axis
list `List.finRange A`, upstream `KernelPass.fullConversion_correct`
identifies that matrix with `target A 1 h`. -/


/-- Evaluation of `(.child a).seq (fullConversion rest)` at row `(0, w)`,
column `(0, k)`, as a sum over addresses. -/
theorem eval_child_seq_apply {A h : ℕ} (a : Fin A) (rest : List (Fin A))
    (w k : KernelPass.Addr A h) :
    ((KernelPass.Plan.eval (A := A) h (.child a) *
      (KernelPass.fullConversion rest).eval h)
        (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) =
      ∑ m : KernelPass.Addr A h, (∏ t, KernelPass.childEntry a (w t) (m t)) *
        (KernelPass.fullConversion rest).eval h
          (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.isValue, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun m _ => ?_
  rfl

/-- The foldr axis chain is the `fullConversion` evaluation matrix. -/
theorem foldr_chain_eq_eval {A h : ℕ} (axes : List (Fin A))
    (acc : KernelPass.Addr A h → ℚ) (w : KernelPass.Addr A h) :
    (axes.foldr (fun axis acc => fun x => ∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry axis (x t) (m t)) * acc m) acc) w =
      ∑ m : KernelPass.Addr A h,
        (KernelPass.fullConversion axes).eval h (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
          (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * acc m := by
  classical
  induction axes generalizing acc w with
  | nil =>
    simp only [List.foldr_nil]
    show acc w = ∑ m : KernelPass.Addr A h,
      KernelPass.Plan.eval (A := A) h KernelPass.identity
        (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * acc m
    have hid : ∀ x y : KernelPass.Addr A h,
        KernelPass.Plan.eval (A := A) h KernelPass.identity
            (⟨0, x⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, y⟩ : Fin 1 × KernelPass.Addr A h) =
          if y = x then 1 else 0 := by
      intro x y
      show (if y = x then KernelPass.value (1, 0) else 0) = _
      by_cases hxy : y = x <;> simp [hxy, KernelPass.value]
    rw [Finset.sum_congr rfl (g := fun m => (if m = w then (1 : ℚ) else 0) * acc m)
      (fun m _ => by rw [hid w m])]
    simp
  | cons a rest ih =>
    show (∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry a (w t) (m t)) *
          (rest.foldr (fun axis acc => fun x => ∑ m : KernelPass.Addr A h,
              (∏ t, KernelPass.childEntry axis (x t) (m t)) * acc m) acc) m) =
      ∑ m : KernelPass.Addr A h,
        ((KernelPass.Plan.eval (A := A) h (.child a) *
          (KernelPass.fullConversion rest).eval h)
            (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
            (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)) * acc m
    have hih : ∀ m : KernelPass.Addr A h,
        (rest.foldr (fun axis acc => fun x => ∑ m' : KernelPass.Addr A h,
            (∏ t, KernelPass.childEntry axis (x t) (m' t)) * acc m') acc) m =
          ∑ k : KernelPass.Addr A h,
            (KernelPass.fullConversion rest).eval h
              (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
              (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) * acc k := fun m => ih acc m
    -- Rewrite each foldr term by the induction hypothesis, expand, swap sums.
    have hexp : ∀ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry a (w t) (m t)) *
            ∑ k : KernelPass.Addr A h,
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) * acc k =
          ∑ k : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k := by
      intro m
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc (∑ m : KernelPass.Addr A h,
          (∏ t, KernelPass.childEntry a (w t) (m t)) *
            (rest.foldr (fun axis acc => fun x => ∑ m' : KernelPass.Addr A h,
                (∏ t, KernelPass.childEntry axis (x t) (m' t)) * acc m') acc) m)
        = ∑ m : KernelPass.Addr A h, ∑ k : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hih m, hexp m]
      _ = ∑ k : KernelPass.Addr A h, ∑ m : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k :=
          Finset.sum_comm
      _ = ∑ m : KernelPass.Addr A h,
            ((KernelPass.Plan.eval (A := A) h (.child a) *
              (KernelPass.fullConversion rest).eval h)
                (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)) * acc m := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eval_child_seq_apply a rest w k, Finset.sum_mul]

/-- **The ℚ foldr axis-chain applied to a row is the full Walsh sum.** -/
theorem axisChainCoeff_eq_full {A h : ℕ}
    (v : KernelPass.Addr A h → ℚ) (z : KernelPass.Addr A h) :
    ((List.finRange A).foldr
      (fun axis acc => fun w => ∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry axis (w t) (m t)) * acc m) v) z =
      ∑ w : KernelPass.Addr A h, (∏ t, ∏ j, KernelPass.pairEntry (z t j) (w t j)) *
        v w := by
  classical
  rw [foldr_chain_eq_eval]
  have hcorr := KernelPass.fullConversion_correct A h
  rw [hcorr]
  refine Finset.sum_congr rfl fun m _ => ?_
  show KernelPass.target A 1 h (⟨0, z⟩ : Fin 1 × KernelPass.Addr A h)
      (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * v m =
    (∏ t, ∏ j, KernelPass.pairEntry (z t j) (m t j)) * v m
  simp [KernelPass.target]

/-! ## §6 The fold at a chart ordinal, and the decomposition

Fix the lane `(g, role, t)`.  A step `laneIdealStep (childLaneEmb … axis
role')` with `role' ≠ role` is the identity at the chart ordinal
`chart⁻¹ (g, role, t, z)`: its range is the `role'`-lane, disjoint from
the `role`-lane (role ranges partition, §2, via `childLaneEmb_val` +
`chart_val`).  A step with `role' = role` is, by `laneIdealStep_chart`
(§4), the pinned axis sum.  Hence the `(axis, role)` fold at that
ordinal is the `axis`-fold of the axis sums; collapsing the nested sums
(`Finset.sum_comm` repeatedly, as in §5) gives the chain sum with the
foldr coefficient, which §5 identifies with the full Walsh sum.  The
parent row at the same ordinal is that sum by
`idealRowEE_eq_idealRow` + `ordinalIdeal` (`activeRow_at`). -/

/-- A lane step at a different role is the identity at a chart ordinal
of this role. -/
theorem laneIdealStep_ne_role {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) {role role' : Fin W}
    (hrr : role' ≠ role) (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    laneIdealStep (childLaneEmb σ hσ hd axis role') y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      y ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
  classical
  have hi : ((chart a W σ hσ hd).symm ((g, role, t), z)).val < count (a + 1) σ :=
    ((chart a W σ hσ hd).symm ((g, role, t), z)).isLt
  have hnex : ¬ ∃ c, childLaneEmb σ hσ hd axis role' c =
      ⟨((chart a W σ hσ hd).symm ((g, role, t), z)).val, hi⟩ := by
    rintro ⟨c, hc⟩
    have hval := congrArg Fin.val hc
    rw [childLaneEmb_val hσ hd axis role' c] at hval
    have hchart := (chart_val hσ hd ((chart a W σ hσ hd).symm ((g, role, t), z))).2.1
    have hsymm : chart a W σ hσ hd ((chart a W σ hσ hd).symm ((g, role, t), z)) =
        ((g, role, t), z) := Equiv.apply_symm_apply _ _
    rw [hsymm] at hchart
    have hinner : 0 < PhysicalWalshNode.inner (a + 1) σ :=
      Nat.mul_pos (by positivity) σ.suff_pos
    have hmod : ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) *
        PhysicalWalshNode.inner (a + 1) σ + c.val % PhysicalWalshNode.inner (a + 1) σ =
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val := hval
    have hdiv : (((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) *
        PhysicalWalshNode.inner (a + 1) σ + c.val % PhysicalWalshNode.inner (a + 1) σ) /
        PhysicalWalshNode.inner (a + 1) σ =
        (c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val := by
      rw [Nat.mul_comm ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val)
          (PhysicalWalshNode.inner (a + 1) σ), Nat.mul_add_div hinner,
        Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
    have hchart' : ((chart a W σ hσ hd).symm ((g, role, t), z)).val /
        PhysicalWalshNode.inner (a + 1) σ % W = role.val := hchart.symm
    rw [hmod] at hdiv
    have hmodW : ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) % W =
        role'.val := by
      rw [Nat.mul_comm (c.val / PhysicalWalshNode.inner (a + 1) σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt role'.isLt]
    have hfin : role' = role := by
      apply Fin.ext
      show role'.val = role.val
      rw [← hmodW, ← hdiv]
      exact hchart'
    exact hrr hfin
  simp only [laneIdealStep, dite_eq_left hi, dite_eq_right hnex]

/-- The parent ideal row at a chart ordinal, in `flatWalsh univ` form. -/
theorem idealRowEE_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (x : ℕ → ℂ) (g : Fin (groups W σ))
    (role : Fin W) (t : Fin σ.suff) (z : NodeAddress a σ) :
    idealRowEE (a + 1) σ x ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
          (KernelScaleLayout.rank u) *
          x ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  have hval := chart_symm_val a W σ hσ hd g role t z
  have hEE : idealRowEE (a + 1) σ x ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      FlatWalshNode.idealRow (a + 1) σ x (rowPos a σ (g.val * W + role.val) z t) := by
    rw [AdaptiveTape.EmissionErrorDischarge.idealRowEE_eq_idealRow, hval]
  rw [hEE]
  have hgrow : grow (a + 1) σ.level = (a + 1) * (2 * (a + 1) ^ (σ.level - 1)) := by
    unfold grow
    conv_lhs => rw [← Nat.sub_add_cancel hσ]
    rw [pow_succ]
    ring
  have haxis : axisSize a σ = 2 ^ grow (a + 1) σ.level := by
    unfold axisSize
    rw [hgrow]
  -- Transport everything to the `grow` width by casting along `hgrow` at
  -- the level of the *statement*: define the cast `Fin` points.
  set rz : Fin (2 ^ grow (a + 1) σ.level) :=
    ⟨(KernelScaleLayout.rank z).val, hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ with hrz
  have hrzval : rz.val = (KernelScaleLayout.rank z).val := rfl
  have hmain : FlatWalshNode.idealRow (a + 1) σ x (rowPos a σ (g.val * W + role.val) z t) =
      ∑ i : Fin (2 ^ grow (a + 1) σ.level),
        BoxFin.flatWalsh Finset.univ rz i *
          x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + i.val) * σ.suff + t.val) := by
    have h1 : rowPos a σ (g.val * W + role.val) z t =
        ((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + rz.val) * σ.suff + t.val := by
      show ((g.val * W + role.val) * axisSize a σ +
        (KernelScaleLayout.rank z).val) * σ.suff + t.val = _
      rw [haxis, hrzval]
    rw [h1]
    exact activeRow_at _ _ σ.suff_pos x (g.val * W + role.val) t rz
  rw [hmain]
  -- Reindex by the equiv `Fin (2^grow) ≃ Addr`.
  set hequiv : Fin (2 ^ grow (a + 1) σ.level) ≃ NodeAddress a σ :=
    (finCongr (by rw [hgrow])).trans (KernelScaleLayout.addressEquiv a _) with hhequiv
  have hsymmval : ∀ u : NodeAddress a σ, (hequiv.symm u).val =
      (KernelScaleLayout.rank u).val := fun u => rfl
  rw [← hequiv.symm.sum_comp (fun i : Fin (2 ^ grow (a + 1) σ.level) =>
    BoxFin.flatWalsh Finset.univ rz i *
      x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + i.val) * σ.suff + t.val))]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- The two `flatWalsh univ` entries agree: both unfold to the same
  -- `if offBits … then w^card * (-1)^overlap else 0` computed from the
  -- same `.val`s; `offBits`/`physicalOverlap`/`card` only see `.val`s
  -- and the width, and the widths are equal by `hgrow`.
  have hflat : BoxFin.flatWalsh Finset.univ rz (hequiv.symm u) =
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) := by
    have e1 : rz = ⟨(KernelScaleLayout.rank z).val,
        hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ := rfl
    have e2 : hequiv.symm u = ⟨(KernelScaleLayout.rank u).val,
        hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ := Fin.ext (hsymmval u)
    rw [e1, e2]
    unfold BoxFin.flatWalsh
    simp only [Matrix.of_apply]
    by_cases hoff : BoxFin.offBits (Finset.univ : Finset (Fin (grow (a + 1) σ.level)))
        (⟨(KernelScaleLayout.rank z).val, hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ :
          Fin (2 ^ grow (a + 1) σ.level))
        (⟨(KernelScaleLayout.rank u).val, hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ :
          Fin (2 ^ grow (a + 1) σ.level))
    · have hoff' : BoxFin.offBits
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1)))))
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) := by
        intro p hp
        exact (hp (Finset.mem_univ p)).elim
      simp only [hoff, hoff', if_true]
      have hcardpow : (Finset.univ : Finset (Fin (grow (a + 1) σ.level))).card =
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1))))).card := by
        rw [hgrow]
      rw [hcardpow]
      congr 1
      have hcard : (Finset.univ.filter (fun p : Fin (grow (a + 1) σ.level) =>
            (⟨(KernelScaleLayout.rank z).val,
              hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ :
              Fin (2 ^ grow (a + 1) σ.level)).val.testBit p.val ∧
            (⟨(KernelScaleLayout.rank u).val,
              hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ :
              Fin (2 ^ grow (a + 1) σ.level)).val.testBit p.val)).card =
          (Finset.univ.filter (fun p : Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1))) =>
            (KernelScaleLayout.rank z).val.testBit p.val ∧
            (KernelScaleLayout.rank u).val.testBit p.val)).card := by
        apply Finset.card_bij (fun p _ => ⟨p.val, by rw [← hgrow]; exact p.isLt⟩)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p _ q _ h
          simp only [Fin.mk.injEq] at h
          exact Fin.ext h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨⟨p.val, by rw [hgrow]; exact p.isLt⟩, ?_, rfl⟩
          exact hp
      unfold BoxFin.physicalOverlap
      exact congrArg (fun n => (-1 : ℂ) ^ n) hcard
    · have hoff' : ¬ BoxFin.offBits
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1)))))
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) := by
        intro hcontra
        apply hoff
        intro p hp
        exact (hp (Finset.mem_univ p)).elim
      simp only [hoff, hoff', if_false]
  rw [hflat]
  congr 1
  have hv := chart_symm_val a W σ hσ hd g role t u
  rw [hv]
  show x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level +
      (hequiv.symm u).val) * σ.suff + t.val) =
    x (((g.val * W + role.val) * axisSize a σ +
      (KernelScaleLayout.rank u).val) * σ.suff + t.val)
  rw [hsymmval u, haxis]

/-! ## §7 The fold at a chart ordinal is the axis chain -/

/-- **One role's steps at a chart ordinal of that role are the axis steps.**
Within the inner `role` list, only the `role' = role` step acts at the
chart ordinal of this lane; all other roles are the identity there
(`laneIdealStep_ne_role`).  Hence the inner fold equals the single
`laneIdealStep_chart` step applied to the accumulator. -/
theorem foldl_role_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    ((List.finRange W).map fun role' =>
        laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
        (fun y s => s y) y ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      laneIdealStep (childLaneEmb σ hσ hd axis role) y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
  classical
  -- General list induction: at this ordinal, a step with `role' ≠ role`
  -- is the identity, the `role` step applies once (`List.finRange` is
  -- nodup, so it occurs exactly once if present).
  have hgen : ∀ (L : List (Fin W)) (y : ℕ → ℂ),
      L.Nodup →
      (L.map fun role' => laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
          (fun y s => s y) y ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
        if role ∈ L then
          laneIdealStep (childLaneEmb σ hσ hd axis role) y
            ((chart a W σ hσ hd).symm ((g, role, t), z)).val
        else y ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
    intro L
    induction L with
    | nil =>
      intro y _
      simp
    | cons r' L ih =>
      intro y hnd
      have hndL : L.Nodup := List.Nodup.of_cons hnd
      have hr' : r' ∉ L := (List.nodup_cons.mp hnd).1
      by_cases hrw : r' = role
      · -- Do not `subst`: `role` is a fixed outer variable; rewrite the
        -- head step with `hrw` instead (after `subst` it is gone).
        have hmem : role ∉ L := by
          rw [← hrw]; exact hr'
        simp only [List.map_cons, List.foldl_cons]
        rw [ih _ hndL]
        simp only [hrw, if_neg hmem, List.mem_cons, if_true, true_or]
      · have hne : role ≠ r' := fun h => hrw h.symm
        simp only [List.map_cons, List.foldl_cons, List.mem_cons]
        rw [ih _ hndL]
        by_cases hm : role ∈ L
        · have hid : laneIdealStep (childLaneEmb σ hσ hd axis r') y
              ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
              y ((chart a W σ hσ hd).symm ((g, role, t), z)).val :=
            laneIdealStep_ne_role hσ hd axis hrw y g t z
          simp only [hm, if_true, or_true]
          -- At this ordinal the `r'`-step is pointwise identity, so the
          -- `role`-step on the stepped accumulator agrees with that on `y`
          -- at this ordinal: both expand by `laneIdealStep_chart`.
          rw [laneIdealStep_chart hσ hd axis role _ g t z,
            laneIdealStep_chart hσ hd axis role y g t z]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [laneIdealStep_ne_role hσ hd axis hrw y g t u]
        · rw [laneIdealStep_ne_role hσ hd axis hrw, if_neg hm]
          simp [hne, hm]
  have hmem : role ∈ List.finRange W := List.mem_finRange role
  rw [hgen _ _ (List.nodup_finRange W)]
  simp [hmem]

/-- **The `(axis, role)` fold at a chart ordinal is the axis chain sum.**
By `foldl_role_chart` the outer fold is, at this ordinal, the fold over
`axis ∈ finRange (a+1)` of `laneIdealStep_chart`; unfolding gives nested
sums whose collapse is `axisChainCoeff_eq_full` (§5) transported along
`packed_child_entry`/`packed_entry`. -/
theorem fold_chart_eq_full {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (x : ℕ → ℂ) (g : Fin (groups W σ))
    (role : Fin W) (t : Fin σ.suff) (z : NodeAddress a σ) :
    (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange W).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
      (fun y s => s y) x) ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
    ∑ u : NodeAddress a σ,
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) *
        x ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  set N : ℕ := (a + 1) ^ (σ.level - 1) with hN
  -- Stage matrices: at axis `a` the `a`-th block is `pairEntry`, all other
  -- blocks are the identity.  The per-axis ℚ coefficient `∏ t, childEntry`
  -- is the tensor product of the stages (`tensor_stage` in KernelPassAxes,
  -- reproved here).
  set stg : (axis b : Fin (a + 1)) → Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℚ :=
    fun axis b => if b = axis then KernelPass.pairEntry else 1 with hstg
  have hstg_self : ∀ b : Fin (a + 1), stg b b = KernelPass.pairEntry := by
    intro b
    rw [hstg]
    exact if_pos rfl
  have hstg_ne : ∀ (axis b : Fin (a + 1)), b ≠ axis → stg axis b = 1 := by
    intro axis b hb
    rw [hstg]
    simp only [hb, ↓reduceIte]
  have hstg_entry : ∀ (axis : Fin (a + 1)) (y x : KernelPass.Addr (a + 1) N),
      (∏ t, KernelPass.childEntry axis (y t) (x t)) =
        SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b)) y x := by
    intro axis y x
    simp only [SynchronizedPadding.tensorMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hs : ∀ b ≠ axis, x t b = y t b
    · rw [KernelPass.childEntry, if_pos hs, Finset.prod_eq_single axis]
      · rw [hstg_self axis]
      · intro b _ hb
        show stg axis b (y t b) (x t b) = 1
        rw [hstg_ne axis b hb]
        have hxy : y t b = x t b := by
          have := hs b hb
          exact this.symm
        rw [hxy]
        exact Matrix.one_apply_eq _
      · simp
    · rw [KernelPass.childEntry, if_neg hs]
      push Not at hs
      obtain ⟨b, hb, hne⟩ := hs
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      show stg axis b (y t b) (x t b) = 0
      rw [hstg_ne axis b hb]
      exact Matrix.one_apply_ne (fun h => hne h.symm)
  -- The tail-fold coefficient over an axis list `L` is the product (in
  -- matrix order of application) of the per-axis tensor stages; the fold
  -- here applies the head first, so matrix multiplication puts the head
  -- on the right.
  have hfoldcoeff : ∀ (L : List (Fin (a + 1))) (v : KernelPass.Addr (a + 1) N → ℚ)
      (w : KernelPass.Addr (a + 1) N),
      (L.foldr (fun axis acc => fun w' => ∑ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w' t) (m t)) * acc m) v) w =
        ∑ m : KernelPass.Addr (a + 1) N,
          (((L.map fun axis => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) w m) * v m := by
    intro L
    induction L with
    | nil =>
      intro v w
      simp only [List.foldr_nil, List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single w]
      · simp
      · intro m _ hmw
        have : (1 : Matrix (KernelPass.Addr (a + 1) N) (KernelPass.Addr (a + 1) N) ℚ) w m = 0 :=
          Matrix.one_apply_ne (Ne.symm hmw)
        simp [this]
      · simp
    | cons axis L ih =>
      intro v w
      have hexp : ∀ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w t) (m t)) *
            (∑ k : KernelPass.Addr (a + 1) N,
              (((L.map fun ax => SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k) * v k) =
            ∑ k : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k := by
        intro m
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      show (∑ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w t) (m t)) *
            (L.foldr (fun ax acc => fun w' => ∑ m' : KernelPass.Addr (a + 1) N,
                (∏ t, KernelPass.childEntry ax (w' t) (m' t)) * acc m') v) m) =
        ∑ m : KernelPass.Addr (a + 1) N,
          (((axis :: L).map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) w m * v m
      simp only [List.map_cons, List.prod_cons]
      calc (∑ m : KernelPass.Addr (a + 1) N,
            (∏ t, KernelPass.childEntry axis (w t) (m t)) *
              (L.foldr (fun ax acc => fun w' => ∑ m' : KernelPass.Addr (a + 1) N,
                  (∏ t, KernelPass.childEntry ax (w' t) (m' t)) * acc m') v) m)
          = ∑ m : KernelPass.Addr (a + 1) N, ∑ k : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ih v m, hexp m]
        _ = ∑ k : KernelPass.Addr (a + 1) N, ∑ m : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k :=
            Finset.sum_comm
        _ = ∑ m : KernelPass.Addr (a + 1) N,
              (((SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) *
                ((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod)) w m) * v m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hstg_entry axis w m]
  have hcomm : ∀ (p q : Fin (a + 1)),
      (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg p b))) *
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg q b))) =
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg q b))) *
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg p b))) := by
    intro p q
    have hmul2 : ∀ (f g : Fin N → Matrix (KernelPass.Column (a + 1)) (KernelPass.Column (a + 1)) ℚ),
        (∀ t : Fin N, f t * g t = g t * f t) →
        SynchronizedPadding.tensorMatrix f * SynchronizedPadding.tensorMatrix g =
          SynchronizedPadding.tensorMatrix g * SynchronizedPadding.tensorMatrix f := by
      intro f g hfg
      rw [← SynchronizedPadding.tensorMatrix_mul (fun t => f t) (fun t => g t),
        ← SynchronizedPadding.tensorMatrix_mul (fun t => g t) (fun t => f t)]
      exact congrArg SynchronizedPadding.tensorMatrix (funext hfg)
    refine hmul2 _ _ fun i => ?_
    rw [← SynchronizedPadding.tensorMatrix_mul (fun b => stg p b) (fun b => stg q b),
      ← SynchronizedPadding.tensorMatrix_mul (fun b => stg q b) (fun b => stg p b)]
    refine congrArg SynchronizedPadding.tensorMatrix (funext fun b => ?_)
    by_cases hp : b = p <;> by_cases hq : b = q
    · have hstgp : stg p b = KernelPass.pairEntry := by rw [← hp]; exact hstg_self b
      have hstgq : stg q b = KernelPass.pairEntry := by rw [← hq]; exact hstg_self b
      rw [hstgp, hstgq]
    · have hstgp : stg p b = KernelPass.pairEntry := by rw [← hp]; exact hstg_self b
      have hstgq : stg q b = 1 := hstg_ne q b hq
      rw [hstgp, hstgq]; exact (mul_one _).trans (one_mul _).symm
    · have hstgp : stg p b = 1 := hstg_ne p b hp
      have hstgq : stg q b = KernelPass.pairEntry := by rw [← hq]; exact hstg_self b
      rw [hstgp, hstgq]; exact (one_mul _).trans (mul_one _).symm
    · have hstgp : stg p b = 1 := hstg_ne p b hp
      have hstgq : stg q b = 1 := hstg_ne q b hq
      rw [hstgp, hstgq]
  -- The ℂ fold over the axis list at the fixed lane is the chain sum with
  -- the ℚ tensor-stage product coefficient, cast to ℂ.
  have hgen : ∀ (L : List (Fin (a + 1))) (y : ℕ → ℂ),
      ((L.flatMap fun axis => (List.finRange W).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
        (fun y s => s y) y) ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        (((L.map fun axis => SynchronizedPadding.tensorMatrix
            (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) z u : ℂ) *
          y ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
    intro L
    induction L with
    | nil =>
      intro y
      simp only [List.flatMap_nil, List.foldl_nil, List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single z]
      · simp
      · intro m _ hmz
        have : (1 : Matrix (KernelPass.Addr (a + 1) N) (KernelPass.Addr (a + 1) N) ℚ) z m = 0 :=
          Matrix.one_apply_ne (fun h => hmz h.symm)
        simp [this]
      · simp
    | cons axis L ih =>
      intro y
      have hsplit : ((axis :: L).flatMap fun ax =>
            (List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd ax role')).foldl
            (fun y s => s y) y =
          (L.flatMap fun ax => (List.finRange W).map fun role' =>
            laneIdealStep (childLaneEmb σ hσ hd ax role')).foldl
            (fun y s => s y)
            (((List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
              (fun y s => s y) y) := by
        simp only [List.flatMap_cons, List.foldl_append]
      rw [hsplit, ih]
      have hhead : ∀ u : NodeAddress a σ,
          (((List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
            (fun y s => s y) y) ((chart a W σ hσ hd).symm ((g, role, t), u)).val =
          ∑ v : NodeAddress a σ,
            ((∏ c : Fin N, KernelPass.childEntry axis (u c) (v c) : ℚ) : ℂ) *
              y ((chart a W σ hσ hd).symm ((g, role, t), v)).val := by
        intro u
        rw [foldl_role_chart hσ hd axis role y g t u,
          laneIdealStep_chart hσ hd axis role y g t u]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h := FlatWalshKernel.packed_child_entry (a := a) (h := N) axis u v
        rw [← Rat.cast_prod] at h
        rw [← h]
      have hexp : ∀ u : NodeAddress a σ,
          ((((L.map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u : ℚ) : ℂ) *
            (∑ v : NodeAddress a σ,
              ((∏ c : Fin N, KernelPass.childEntry axis (u c) (v c) : ℚ) : ℂ) *
                y ((chart a W σ hσ hd).symm ((g, role, t), v)).val) =
            ∑ v : NodeAddress a σ,
              (((((L.map fun ax => SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
                (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ) : ℂ) *
                y ((chart a W σ hσ hd).symm ((g, role, t), v)).val := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun u _ => by rw [hhead u])]
      rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_comm]
      simp only [← Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      -- Inner collapse: `∑ u, (M_L z u) * (child_ℚ u v) = (childTensor_axis * M_L) z v`
      -- and `childTensor_axis = tensor of stages`, so the product over
      -- `axis :: L` is the head stage times the tail product.
      have hinner : (∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ)) =
          (((axis :: L).map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z v := by
        have hcommprod : ∀ (M : List (Matrix (KernelPass.Addr (a + 1) N)
              (KernelPass.Addr (a + 1) N) ℚ)),
            (∀ X ∈ M, X * (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
              (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * X) →
            (M.prod) * (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
              (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * (M.prod) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons X M ih =>
            intro hX
            have hX0 := hX X (List.mem_cons_self)
            have hXM := ih (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
            simp only [List.prod_cons]
            calc (X * M.prod) * (SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b)))
                = X * ((SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * M.prod) := by
                  rw [Matrix.mul_assoc, hXM]
              _ = (SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * (X * M.prod) := by
                  rw [← Matrix.mul_assoc, hX0, Matrix.mul_assoc]
        have hMcomm : ((L.map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) *
            (SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
            (SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) *
              ((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) := by
          refine hcommprod _ ?_
          intro X hX
          simp only [List.mem_map] at hX
          obtain ⟨ax, _, rfl⟩ := hX
          exact hcomm ax axis
        simp only [List.map_cons, List.prod_cons]
        rw [← hMcomm]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hstg_entry axis u v]
      have hcast : ((∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ) : ℂ)) =
          ((∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ)) : ℂ) := rfl
      simp only [← Rat.cast_mul, ← Rat.cast_sum]
      rw [hinner]
  rw [hgen (List.finRange (a + 1)) x]
  -- Final collapse: the list product of stages over `finRange (a+1)` is,
  -- blockwise, `pairEntry` (each axis occurs once), i.e. the tensor of
  -- pairEntry blocks; this is `∏ t, ∏ j, pairEntry` (the ℚ quantity in
  -- `packed_entry`), hence `flatWalsh univ` in ℂ.
  have hstageprod : ∀ b : Fin (a + 1),
      (((List.finRange (a + 1)).map fun ax => stg ax b).prod) =
        KernelPass.pairEntry := by
    -- Each block product: the entry at `b` appears once (`pairEntry`),
    -- all others are `1`.  Proved by the nodup-list product collapse:
    -- write the list product as the Finset product and use
    -- `Finset.prod_eq_single`.
    intro b
    -- List induction collapse: all factors except the `b`-th are `1`.
    have hgen : ∀ (L : List (Fin (a + 1))), L.Nodup → b ∈ L →
        ((L.map fun ax => stg ax b).prod) = KernelPass.pairEntry := by
      intro L
      induction L with
      | nil =>
        intro _ hbL
        simp at hbL
      | cons ax L ih =>
        intro hnd hbL
        have hndL : L.Nodup := List.Nodup.of_cons hnd
        have haxL : ax ∉ L := (List.nodup_cons.mp hnd).1
        by_cases hax : ax = b
        · simp only [List.map_cons, List.prod_cons]
          have hones : ∀ c ∈ L, stg c b = 1 := by
            intro c hc
            have hcb : c ≠ b := fun h => haxL ((h.trans hax.symm) ▸ hc)
            exact hstg_ne c b (Ne.symm hcb)
          have hprod1 : ((List.map fun c => stg c b) L).prod = 1 := by
            have hgen1 : ∀ (L' : List (Fin (a + 1))), (∀ c ∈ L', stg c b = 1) →
                ((List.map fun c => stg c b) L').prod = 1 := by
              intro L'
              induction L' with
              | nil => intro _; rfl
              | cons c L' ihL =>
                intro hon
                simp only [List.map_cons, List.prod_cons]
                rw [hon c (List.mem_cons_self),
                  ihL (fun d hd => hon d (List.mem_cons_of_mem _ hd)), one_mul]
            exact hgen1 L hones
          rw [hprod1, mul_one]
          rw [← hax]
          exact hstg_self ax
        · simp only [List.map_cons, List.prod_cons]
          have hbL' : b ∈ L := by
            rw [List.mem_cons] at hbL
            exact hbL.resolve_left (fun h => hax h.symm)
          have h1 : stg ax b = 1 := hstg_ne ax b (fun h => hax h.symm)
          rw [h1, one_mul]
          exact ih hndL hbL'
    exact hgen _ (List.nodup_finRange _) (List.mem_finRange b)
  have htensor : ∀ u v : NodeAddress a σ,
      (((List.finRange (a + 1)).map fun axis => SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) u v =
        ∏ t : Fin N, ∏ j : Fin (a + 1),
          KernelPass.pairEntry (u t j) (v t j) := by
    intro u v
    have houter : (((List.finRange (a + 1)).map fun axis => SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) =
        SynchronizedPadding.tensorMatrix (fun _ : Fin N =>
          (((List.finRange (a + 1)).map fun ax => SynchronizedPadding.tensorMatrix
            (fun b => stg ax b)).prod)) := by
      have h := SynchronizedPadding.tensorMatrix_list_prod (R := ℚ) (ι := Fin N)
        (A := fun _ => KernelPass.Column (a + 1))
        (((List.finRange (a + 1)).map fun ax => fun _ : Fin N =>
          SynchronizedPadding.tensorMatrix (fun b => stg ax b)))
      have hmap1 : (List.map (fun ax => SynchronizedPadding.tensorMatrix
            (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b)))
            (List.finRange (a + 1))) =
          List.map SynchronizedPadding.tensorMatrix
            (List.map (fun ax => fun _ : Fin N =>
              SynchronizedPadding.tensorMatrix (fun b => stg ax b)) (List.finRange (a + 1))) := by
        rw [List.map_map]; rfl
      have hmap2 : ∀ t, (List.map (fun ax => SynchronizedPadding.tensorMatrix
              (fun b => stg ax b)) (List.finRange (a + 1))) =
          List.map (fun layer => layer t)
            (List.map (fun ax => fun _ : Fin N =>
              SynchronizedPadding.tensorMatrix (fun b => stg ax b)) (List.finRange (a + 1))) := by
        intro t; rw [List.map_map]; rfl
      rw [hmap1, ← h]
      congr 1
      funext t
      rw [hmap2 t]
    rw [houter]
    have hinnerEq : ((List.finRange (a + 1)).map fun ax => SynchronizedPadding.tensorMatrix
          (fun b => stg ax b)).prod =
        SynchronizedPadding.tensorMatrix (fun _ : Fin (a + 1) => KernelPass.pairEntry) := by
        have h := SynchronizedPadding.tensorMatrix_list_prod (R := ℚ) (ι := Fin (a + 1))
          (A := fun _ => (Fin 2 → ZMod 2))
          (((List.finRange (a + 1)).map fun ax => fun b => stg ax b))
        have hmap1 : (List.map (fun ax => SynchronizedPadding.tensorMatrix (fun b => stg ax b))
              (List.finRange (a + 1))) =
            List.map SynchronizedPadding.tensorMatrix
              (List.map (fun ax => fun b => stg ax b) (List.finRange (a + 1))) := by
          rw [List.map_map]; rfl
        have hmap2 : ∀ b, (List.map (fun ax => stg ax b) (List.finRange (a + 1))) =
            List.map (fun layer => layer b)
              (List.map (fun ax => fun b => stg ax b) (List.finRange (a + 1))) := by
          intro b; rw [List.map_map]; rfl
        rw [hmap1, ← h]
        congr 1
        funext b
        rw [← hmap2 b, hstageprod b]
    simp only [SynchronizedPadding.tensorMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hentry := congrFun (congrFun hinnerEq (u t)) (v t)
    exact hentry
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [htensor z u]
  have hpacked := FlatWalshKernel.packed_entry (a := a) (h := N) z u
  rw [← hpacked]

/-- **The successor decomposition at level `l + 1` (general `l`).**
This is `IdealSuccDecomp.decomp` at this `l`, for `A = a + 1 ≥ 1`
(in particular for `A = contractArity k ≥ 2`).  The proof is
`idealRowEE_chart` (§6) on the left and `fold_chart_eq_full` on the
right, at the chart decomposition of `n` given by `chart_val` (§3). -/
theorem decomp_succ {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      (((List.finRange (contractArity k)).flatMap fun axis =>
          (List.finRange (walshBatchWidth k)).map fun role =>
            laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
        (fun y s => s y) x) n := by
  classical
  have hσ : 0 < σ.level := by omega
  have hd' : (walshBatchWidth k) ^ σ.level ∣ σ.pref := by simpa [h] using hd
  have h2 : 2 ≤ contractArity k := AdaptiveTape.UnifiedEmission.walshArity_ge_two k
  obtain ⟨a, ha⟩ : ∃ a, contractArity k = a + 1 := ⟨contractArity k - 1, by omega⟩
  -- The fold in the goal is the chart fold, transported along `ha`.
  have hfold : (((List.finRange (contractArity k)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role =>
          laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
      (fun y s => s y) x) n =
      (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd' axis role')).foldl (fun y s => s y) x) n := by
    rw [ha]
  -- Decompose `n` via the chart at `⟨n, hn⟩`.
  set n' : Fin (count (a + 1) σ) := ⟨n, ha ▸ hn⟩ with hn'
  set c := chart a (walshBatchWidth k) σ hσ hd' n' with hc
  obtain ⟨⟨g, role, t⟩, z⟩ := c
  have hchartn : chart a (walshBatchWidth k) σ hσ hd' n' = ((g, role, t), z) := hc.symm
  have hn_eq : n = ((chart a (walshBatchWidth k) σ hσ hd').symm ((g, role, t), z)).val := by
    have h1 : (chart a (walshBatchWidth k) σ hσ hd').symm ((g, role, t), z) = n' := by
      rw [← hchartn, Equiv.symm_apply_apply]
    rw [h1]
  have hgoal_eq1 : idealRowEE (contractArity k) σ x n =
      idealRowEE (a + 1) σ x n := by rw [ha]
  have hgoal_eq2 : (((List.finRange (contractArity k)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role =>
          laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
      (fun y s => s y) x) n =
      (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd' axis role')).foldl (fun y s => s y) x) n := hfold
  rw [hn_eq] at hgoal_eq1 hgoal_eq2 ⊢
  rw [hgoal_eq1, hgoal_eq2, idealRowEE_chart hσ hd' x g role t z,
    fold_chart_eq_full hσ hd' x g role t z]

/-- **The successor decomposition at `l = 0` (level-1 shapes).**
Parent level 1, children level 0; the specialisation of `decomp_succ`
with the level-1 arithmetic (`grow A 1 = A * grow A 0`, i.e.
`2 ^ (2A)` parent points split into `A` blocks of `4`) made explicit. -/
theorem decomp_zero {k : ℕ} (σ : Shape)
    (h : σ.level = 0 + 1) (hd : (walshBatchWidth k) ^ (0 + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      (((List.finRange (contractArity k)).flatMap fun axis =>
          (List.finRange (walshBatchWidth k)).map fun role =>
            laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
        (fun y s => s y) x) n :=
  decomp_succ 0 σ h hd x n hn

/-- Level-1 block split: `grow A 1 = A * grow A 0`. -/
theorem grow_one_split (A : ℕ) : grow A 1 = A * grow A 0 := by
  simp only [grow, pow_one, pow_zero]
  ring


end AdaptiveTape.IdealDecomp
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
