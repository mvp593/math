/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRoundedHornerPrecision
import AdaptiveWalshFreeRectangleExecution
import AdaptiveWalshScheduledNumeratorBound
import AdaptiveWalshPredictorScale
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshWidthBudget
import Mathlib.Analysis.CStarAlgebra.Matrix
import AdaptiveWalshHornerFilm
import AdaptiveWalshHornerWordBridge

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped BigOperators Matrix.Norms.L2Operator Classical
open private sh N Bank Width Slice halfCount numeratorCoeff scaledBank slotScale from
  AdaptiveWalshScheduledDescriptorFilm
open private freeVector endFold endFold_row from AdaptiveWalshFreeRectangleExecution
open private beta from AdaptiveWalshSharedPencil
open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution
open private free_slot_surj from AdaptiveWalshMixedPrecision
open private bankRows chargedQuery from AdaptiveWalshScheduledDescriptorFilm
open private chargedExactStep visitCommon exactFold exactFold_row slot ChargedAt endpoints gatherEntries scatterEntries from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private p axes_eq queryWeight queries_eq from AdaptiveWalshSharedPencil
open private scheduledMiddleTerm_slot roleAddr predAxes scheduledRoleEmbedding from AdaptiveWalshFreeRectangleExecution

noncomputable section
set_option maxHeartbeats 20000000
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-! ## Slice bridge: complex word lemmas, folds, diagonal identification

The word lemmas above are stated for purely rational sources.  For a
physical record source the values split into the real and imaginary
rational rows (`bankRows`), and the helpers proved in this file
(`passAction_smul`/`passAction_add`, `exactFold_smul`/`exactFold_add`,
`scheduledMiddleComplex_smul`/`_add`) say every exact word action is
ℂ-linear in the source.  The complex word lemmas below therefore split
a source into its two component banks, apply the rational word lemmas
to each, and reassemble with `Complex.I •`.  Folding over the generated
charged and free word lists (the definition of `mixedReachedExact`)
and the rational delivery identity identifies the slice action with
the complex cast of `walshSharedShiftedCount`; the frequency identity
`walshSharedShiftedCount_frequency` then shows this is exactly the
`hornerRowLin` action, i.e. `hornerFilmLin`. -/

/-- One charged visit with a general complex source vector, in the
`chargedExactStep` form: the source splits into its real and imaginary
rational rows, each identified by `scheduledChargedVisit_readback`,
and the other-shift case copies the accumulator (`chargedVisit_complex`
concerned only the matching shift). -/
private theorem chargedStep_complex (hs : (sh mask j).level = 1)
    (r : ChargedAt k) (q : HermiteFraction) (src : Fin (N mask j) → Record k)
    (acc : Fin (N mask j) → ℂ) (e : Fin (p k + 1) × Fin (walshShiftCount k))
    (uR uI : RationalRows k (Width mask j)) (a : Slice mask j)
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((uR w b z : ℚ) : ℂ) + Complex.I * ((uI w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      chargedExactStep mask j hs r (scratchLabel k) q src acc e
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          if e.2 = b' then
            ((chargedQuery r q uR e.1 v b' z : ℚ) : ℂ) +
              Complex.I * ((chargedQuery r q uI e.1 v b' z : ℚ) : ℂ)
          else 0 := by
  intro v b' z
  by_cases hb : e.2 = b'
  · subst hb
    rw [if_pos rfl]
    have h := chargedVisit_complex mask j hs r q e.1 (scratchLabel k) e.2
      (WithLp.toLp 2 (value k ∘ src)) (WithLp.toLp 2 acc) a uR uI hu v z
    have hbank : ∀ (t : Addr (A k) (Width mask j)),
        ((visitCommon mask j hs r (scratchLabel k) e).action ((src, fun _ => 0) : (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k))
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
              (value k ∘ src) 0))) (scheduledFreeSlot mask j hs a ((scratchLabel k), e.2, t)) =
          ((emitChargedCommon mask j (I := Vector (N mask j)) hs (scratchLabel k) e.2
              (fun _ _ => (0 : Record k))).action (WithLp.toLp 2 (value k ∘ src))
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
              (value k ∘ src) 0))) (scheduledFreeSlot mask j hs a ((scratchLabel k), e.2, t)) := by
      intro t
      have h1 := emitChargedCommon_projected (I := (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k)) mask j hs r e.1 (scratchLabel k) e.2
        (chargedGather mask j hs r e.1 (scratchLabel k) e.2 ∘ Prod.fst)
        (src, fun _ => 0) (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0)) a t
      have h2 := emitChargedCommon_projected mask j (I := Vector (N mask j)) hs r e.1 (scratchLabel k) e.2
        (fun _ _ => (0 : Record k)) (WithLp.toLp 2 (value k ∘ src))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0)) a t
      unfold visitCommon
      exact h1.trans h2.symm
    unfold chargedExactStep
    have hsc1 := chargedScatter_exact mask j hs r e.1 (scratchLabel k) v e.2 q
      (fun n => ((visitCommon mask j hs r (scratchLabel k) e).action ((src, fun _ => 0) : (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) n) acc a z
    have hsc2 := chargedScatter_exact mask j hs r e.1 (scratchLabel k) v e.2 q
      (fun n => ((emitChargedCommon mask j (I := Vector (N mask j)) hs (scratchLabel k) e.2
          (fun _ _ => (0 : Record k))).action (WithLp.toLp 2 (value k ∘ src))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) n) acc a z
    dsimp only [slot] at hsc1 hsc2
    rw [hsc1]
    have hfun : (fun t => ((visitCommon mask j hs r (scratchLabel k) e).action (src, fun _ => 0)
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) (scheduledFreeSlot mask j hs a ((scratchLabel k), e.2, t))) =
      (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs (scratchLabel k) e.2
          (fun _ _ => (0 : Record k))).action (WithLp.toLp 2 (value k ∘ src))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) (scheduledFreeSlot mask j hs a ((scratchLabel k), e.2, t))) :=
      funext fun t => hbank t
    rw [hfun]
    rw [show (acc (scheduledFreeSlot mask j hs a (v, e.2, z)) +
      if v ∈ chargedEndpoint r then
        ((queryWeight k e.2 (e.1.cast (queries_eq k)) * hermiteFractionValue q : ℚ) : ℂ) *
          ((complexPlan (Width mask j)
              (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
                ((walshChargedKernelFactors (p k) r).output e.1 v)) *ᵥ
            (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs (scratchLabel k) e.2
                (fun _ _ => (0 : Record k))).action (WithLp.toLp 2 (value k ∘ src))
              (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
                (value k ∘ src) 0))) (scheduledFreeSlot mask j hs a ((scratchLabel k), e.2, t)))) z)
      else 0) =
        exactFold (scatterEntries mask j hs r e.1 (scratchLabel k) e.2 q)
          (fun n => ((emitChargedCommon mask j (I := Vector (N mask j)) hs (scratchLabel k) e.2
              (fun _ _ => (0 : Record k))).action (WithLp.toLp 2 (value k ∘ src))
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
              (value k ∘ src) 0))) n) acc (scheduledFreeSlot mask j hs a (v, e.2, z)) from hsc2.symm]
    exact h
  · rw [if_neg hb, add_zero]
    have h := scheduledChargedVisit_otherShift mask j hs r e.1 (scratchLabel k) v e.2 b' hb q
      ((visitCommon mask j hs r (scratchLabel k) e).action ((src, fun _ => 0) : (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) acc a z
    exact h

/-- One charged word with a general complex source: fold
`chargedStep_complex` over the visit entries and recognize the
rational charged fold on both components. -/
private theorem chargedWord_complex (hs : (sh mask j).level = 1)
    (r : ChargedAt k) (q : HermiteFraction) (src : Fin (N mask j) → Record k)
    (acc : Fin (N mask j) → ℂ) (a : Slice mask j)
    (uR uI : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((uR w b z : ℚ) : ℂ) + Complex.I * ((uI w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      chargedWordExact mask j hs src acc (r, q)
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          (((delivery (.inl r, q) uR v b' z : ℚ) : ℂ) +
            Complex.I * ((delivery (.inl r, q) uI v b' z : ℚ) : ℂ)) := by
  intro v b' z
  have hfold : ∀ (es : List (Fin (p k + 1) × Fin (walshShiftCount k)))
      (ca : Fin (N mask j) → ℂ) (a₀ x₀ : ℚ),
      es.foldl (chargedExactStep mask j hs r (scratchLabel k) q src) ca
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        ca (scheduledFreeSlot mask j hs a (v, b', z)) +
          (((es.foldl (fun a' e => a' + if e.2 = b' then chargedQuery r q uR e.1 v b' z else 0) a₀ : ℚ)) : ℂ) -
          ((a₀ : ℚ) : ℂ) +
          Complex.I *
            ((((es.foldl (fun a' e => a' + if e.2 = b' then chargedQuery r q uI e.1 v b' z else 0) x₀ : ℚ)) : ℂ) -
            ((x₀ : ℚ) : ℂ)) := by
    intro es ca a₀ x₀
    induction es generalizing ca a₀ x₀ with
    | nil => simp only [List.foldl_nil]; push_cast; ring
    | cons e es ih =>
      simp only [List.foldl_cons]
      by_cases hb : e.2 = b'
      · rw [if_pos hb]
        have hi := ih (chargedExactStep mask j hs r (scratchLabel k) q src ca e)
          (a₀ + chargedQuery r q uR e.1 v b' z) (x₀ + chargedQuery r q uI e.1 v b' z)
        rw [hi, chargedStep_complex mask j hs r q src ca e uR uI a hu v b' z, if_pos hb]
        have e1 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := uR) (v := v) (z := z) (x := a₀ + chargedQuery r q uR e.1 v b' z)
        have e2 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := uI) (v := v) (z := z) (x := x₀ + chargedQuery r q uI e.1 v b' z)
        simp only [hb, if_true, e1, e2]
        push_cast
        ring
      · rw [if_neg hb]
        have hi := ih (chargedExactStep mask j hs r (scratchLabel k) q src ca e)
          (a₀ + 0) (x₀ + 0)
        rw [hi, chargedStep_complex mask j hs r q src ca e uR uI a hu v b' z, if_neg hb]
        have e1 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := uR) (v := v) (z := z) (x := a₀ + 0)
        have e2 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := uI) (v := v) (z := z) (x := x₀ + 0)
        simp only [hb, if_false, e1, e2]
        push_cast
        ring
  have h := hfold (scheduledChargedEntries k) acc 0 0
  rw [chargedWordExact, h, scheduledChargedDescriptor_readback r q uR 0 v b' z,
    scheduledChargedDescriptor_readback r q uI 0 v b' z]
  push_cast
  ring

/-- The complex middle term at a slice-`a` slot depends only on the
values of its source function on slice-`a` slots: in the matched case
the chart of the slot is `(a, t)` (by injectivity of the role embedding
and `scheduledRoleIndex_at`), so every source slot read lies on slice
`a`; in the unmatched case the term is `0`. -/
private theorem scheduledMiddleComplex_congr_slice (hs : (sh mask j).level = 1)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (q : HermiteFraction) (e : ScheduledMiddleEntry f)
    (s₁ s₂ : Fin (N mask j) → ℂ) (a : Slice mask j)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j))
    (h : ∀ (w' : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      s₁ (scheduledFreeSlot mask j hs a (w', b', z)) =
        s₂ (scheduledFreeSlot mask j hs a (w', b', z))) :
    scheduledMiddleComplex mask j hs f q e s₁
        (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) =
      scheduledMiddleComplex mask j hs f q e s₂
        (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) := by
  by_cases hr : (e.2.2.1.val, e.2.2.2) = (w, b)
  · obtain ⟨hr1, hr2⟩ := Prod.mk.injEq .. |>.mp hr
    let hl : 0 < (sh mask j).level := by omega
    let chart := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
    let l := chart.symm (a, t)
    have here : scheduledRoleIndex mask j hs (w, b) l =
        scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t) :=
      scheduledRoleIndex_at mask j hs (w, b) a.1 a.2 t
    have he : ∃ x, scheduledRoleIndex mask j hs (e.2.2.1.val, e.2.2.2) x =
        scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t) :=
      ⟨l, hr ▸ here⟩
    have hl' : Classical.choose he = l := by
      apply (scheduledRoleEmbedding mask j hs (e.2.2.1.val, e.2.2.2)).injective
      exact (Classical.choose_spec he).trans (hr ▸ here).symm
    have hchart : chart (Classical.choose he) = (a, t) := by
      rw [hl', Equiv.apply_symm_apply]
    unfold scheduledMiddleComplex
    rw [dite_eq_left he, dite_eq_left he]
    dsimp only
    rw [hchart]
    apply Finset.sum_congr rfl
    intro z _
    rw [h]
  · have hnone : ¬ ∃ x, scheduledRoleIndex mask j hs (e.2.2.1.val, e.2.2.2) x =
        scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t) := by
      rintro ⟨x, hx⟩
      let hl : 0 < (sh mask j).level := by omega
      let chart := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
      have hh : scheduledRoleIndex mask j hs (e.2.2.1.val, e.2.2.2) x =
          scheduledFreeSlot mask j hs (chart x).1
            ((e.2.2.1.val, e.2.2.2, roleAddr mask j (chart x).2)) := by
        conv_lhs => rw [← chart.symm_apply_apply x]
        exact scheduledRoleIndex_at mask j hs (e.2.2.1.val, e.2.2.2)
          (chart x).1.1 (chart x).1.2 (chart x).2
      have hinj := scheduledFreeSlot_injective mask j hs
        (a₁ := ((chart x).1, (e.2.2.1.val, e.2.2.2, roleAddr mask j (chart x).2)))
        (a₂ := (a, (w, b, roleAddr mask j t))) (hh.symm.trans hx)
      exact hr (congrArg (fun y => (y.2.1, y.2.2.1)) hinj)
    unfold scheduledMiddleComplex
    rw [dite_eq_right hnone, dite_eq_right hnone]

/-- Reconstruction of a rational row `u` on slice `a`, zero off-slice. -/
private def sliceCastVector (hs : (sh mask j).level = 1) (a : Slice mask j)
    (u : RationalRows k (Width mask j)) : Vector (N mask j) :=
  WithLp.toLp 2 fun n =>
    if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n then
      ((u (Classical.choose hn).1 (Classical.choose hn).2.1
        (Classical.choose hn).2.2 : ℚ) : ℂ)
    else 0

private theorem sliceCastVector_apply (hs : (sh mask j).level = 1) (a : Slice mask j)
    (u : RationalRows k (Width mask j)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (t : Addr (A k) (Width mask j)) :
    (sliceCastVector mask j hs a u).ofLp (scheduledFreeSlot mask j hs a (w, b, t)) =
      ((u w b t : ℚ) : ℂ) := by
  show (if hn : ∃ r : Coord k (Width mask j),
        scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w, b, t) then
      ((u (Classical.choose hn).1 (Classical.choose hn).2.1
        (Classical.choose hn).2.2 : ℚ) : ℂ) else 0) = _
  rw [dite_eq_left ⟨⟨w, b, t⟩, rfl⟩]
  have hch : Classical.choose (⟨⟨w, b, t⟩, rfl⟩ :
      ∃ r : Coord k (Width mask j),
        scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w, b, t)) =
      (w, b, t) := by
    have hinj := scheduledFreeSlot_injective mask j hs
      (a₁ := (a, Classical.choose (⟨⟨w, b, t⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w, b, t))))
      (a₂ := (a, (w, b, t)))
    exact congrArg Prod.snd (hinj (Classical.choose_spec (⟨⟨w, b, t⟩, rfl⟩ :
      ∃ r : Coord k (Width mask j),
        scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w, b, t))))
  rw [hch]

/-- Slice-wise ℂ-linearity of an `endFold` sweep, via its projected
row formula (`endFold_row`): on slice `a` the action at `(v, b', z)`
depends only on the row `(v, b')` of the input, where it splits as
the sum of the two component actions. -/
private theorem endFold_split_slice (hs : (sh mask j).level = 1) (target : Bool)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (x : Bank (I := I) mask j) (i : I) (a : Slice mask j)
    (xR yR yI : Vector (N mask j))
    (hx : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      xR (scheduledFreeSlot mask j hs a (w, b, t)) =
        yR (scheduledFreeSlot mask j hs a (w, b, t)) +
          Complex.I * yI (scheduledFreeSlot mask j hs a (w, b, t)))
    (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
    (z : Addr (A k) (Width mask j)) :
    ((endFold mask j hs target f (scheduledFreeRoles k) x).action i xR)
        (scheduledFreeSlot mask j hs a (v, b', z)) =
      ((endFold mask j hs target f (scheduledFreeRoles k) x).action i yR)
          (scheduledFreeSlot mask j hs a (v, b', z)) +
        Complex.I * ((endFold mask j hs target f (scheduledFreeRoles k) x).action i yI)
          (scheduledFreeSlot mask j hs a (v, b', z)) := by
  have hrow : ∀ (y : Vector (N mask j)),
      ((endFold mask j hs target f (scheduledFreeRoles k) x).action i y)
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        ((complexPlan (Width mask j)
            (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
              (if target then (walshFreeKernelFactors (p k) f).target v
               else (walshFreeKernelFactors (p k) f).source v)) *ᵥ
          (fun t => y (scheduledFreeSlot mask j hs a (v, b', t))))) z := by
    intro y
    have he := endFold_row mask j hs target f (scheduledFreeRoles k)
      (Finset.nodup_toList _) x i y a.1 a.2 (v, b')
    dsimp only [] at he
    have hm : (v, b') ∈ scheduledFreeRoles k := Finset.mem_toList.mpr (Finset.mem_univ _)
    rw [ite_eq_left hm] at he
    have hcongr := congrFun he z
    have hslotEq : scheduledFreeSlot mask j hs a (v, b', z) =
        projectionSlot (show 0 < (sh mask j).level by omega)
          (geometry mask j).2.2 a.1 a.2 v b' z := rfl
    rw [hslotEq]
    exact hcongr
  rw [hrow xR, hrow yR, hrow yI]
  have hfun : (fun t => xR (scheduledFreeSlot mask j hs a (v, b', t))) =
      (fun t => yR (scheduledFreeSlot mask j hs a (v, b', t))) +
        Complex.I • (fun t => yI (scheduledFreeSlot mask j hs a (v, b', t))) := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hx v b' t
  rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- One free word with a general complex source: the exact free action
adds the complex combination of the two component deliveries.  The
source/target sweeps are split on the slice by `endFold_split_slice`
(via the projected row formulas), the middle sum is split by
`scheduledMiddleComplex_slot` after the complex split of the source
vector, and each component is read back by
`scheduledFreeDescriptor_readback`. -/
private theorem freeWord_complex (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I)
    (acc : Fin (N mask j) → ℂ) (d : FreeWord k) (a : Slice mask j)
    (uR uI : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src i (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((uR w b z : ℚ) : ℂ) + Complex.I * ((uI w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      freeWordExact mask j hs src i acc d
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          (((delivery (.inr d.1, d.2) uR v b' z : ℚ) : ℂ) +
            Complex.I * ((delivery (.inr d.1, d.2) uI v b' z : ℚ) : ℂ)) := by
  intro v b' z
  have hR : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      (sliceCastVector mask j hs a uR) (scheduledFreeSlot mask j hs a (w, b, t)) =
        ((uR w b t : ℚ) : ℂ) := fun w b t => sliceCastVector_apply mask j hs a uR w b t
  have hI : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      (sliceCastVector mask j hs a uI) (scheduledFreeSlot mask j hs a (w, b, t)) =
        ((uI w b t : ℚ) : ℂ) := fun w b t => sliceCastVector_apply mask j hs a uI w b t
  -- source split on the slice, via the projected source row
  set s := (emitScheduledFreeSources mask j hs d.1 src).action i (freeVector (src i)) with hs_def
  set sR := (emitScheduledFreeSources mask j hs d.1 src).action i
    (sliceCastVector mask j hs a uR) with hsR_def
  set sI := (emitScheduledFreeSources mask j hs d.1 src).action i
    (sliceCastVector mask j hs a uI) with hsI_def
  have hsR : readRows (scheduledFreeSlot mask j hs a) sR (freeSourceRows d.1 uR) :=
    emitScheduledFreeSources_rows mask j hs d.1 a src i _ uR (fun r => hR r.1 r.2.1 r.2.2)
  have hsI : readRows (scheduledFreeSlot mask j hs a) sI (freeSourceRows d.1 uI) :=
    emitScheduledFreeSources_rows mask j hs d.1 a src i _ uI (fun r => hI r.1 r.2.1 r.2.2)
  have hsrcsplit : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      s (scheduledFreeSlot mask j hs a (w, b, t)) =
        sR (scheduledFreeSlot mask j hs a (w, b, t)) +
          Complex.I * sI (scheduledFreeSlot mask j hs a (w, b, t)) := by
    intro w b t
    have hx : ∀ (w' : WalshFilmLabel k) (b'' : Fin (walshShiftCount k))
        (t' : Addr (A k) (Width mask j)),
        (freeVector (src i)) (scheduledFreeSlot mask j hs a (w', b'', t')) =
          ((uR w' b'' t' : ℚ) : ℂ) + Complex.I * ((uI w' b'' t' : ℚ) : ℂ) :=
      fun w' b'' t' => hu w' b'' t'
    have h := endFold_split_slice mask j hs false d.1 src i a
      (freeVector (src i)) (sliceCastVector mask j hs a uR) (sliceCastVector mask j hs a uI)
      (fun w' b'' t' => by rw [hx w' b'' t', hR w' b'' t', hI w' b'' t']) w b t
    exact h
  -- middle: complex split + component readbacks
  set m : Vector (N mask j) := WithLp.toLp 2 fun n =>
    ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
      scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x) n).sum with hm_def
  have hcastsum : ∀ l : List ℚ, (l.map fun x => ((x : ℚ) : ℂ)).sum = ((l.sum : ℚ) : ℂ) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  have hcompMid : ∀ (u : RationalRows k (Width mask j)) (su : Vector (N mask j))
      (hsu : readRows (scheduledFreeSlot mask j hs a) su (freeSourceRows d.1 u))
      (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)),
      ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
        scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => su.ofLp x)
          (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t))).sum =
        ((freeMiddleRows d.1 d.2 (freeSourceRows d.1 u) w b (roleAddr mask j t) : ℚ) : ℂ) := by
    intro u su hsu w b t
    have hcast : ∀ e : ScheduledMiddleEntry d.1,
        scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => su.ofLp x)
            (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) =
          ((scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) : ℚ) : ℂ) := by
      intro e
      exact scheduledMiddleComplex_slot mask j hs d.1 d.2 e (fun x => su.ofLp x) a w b t
        (freeSourceRows d.1 u) (fun r => hsu r)
    rw [List.map_congr_left (fun e _ => hcast e)]
    have hmap : ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          ((scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) : ℚ) : ℂ)) =
        ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t))).map fun x => ((x : ℚ) : ℂ) := by
      rw [List.map_map]; rfl
    rw [hmap, hcastsum]
    congr 1
    have hrows := scheduledMiddleSum_rows mask j hs d.1 d.2
      (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
        then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
          (Classical.choose hn).2.2 else 0) a w b t
    rw [hrows]
    congr 1
    funext w' b'' zz
    rw [dite_eq_left ⟨⟨w', b'', zz⟩, rfl⟩]
    have hch : Classical.choose (⟨⟨w', b'', zz⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w', b'', zz)) =
        (w', b'', zz) := by
      have hinj := scheduledFreeSlot_injective mask j hs
        (a₁ := (a, Classical.choose (⟨⟨w', b'', zz⟩, rfl⟩ :
          ∃ r : Coord k (Width mask j),
            scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w', b'', zz))))
        (a₂ := (a, (w', b'', zz)))
      exact congrArg Prod.snd (hinj (Classical.choose_spec (⟨⟨w', b'', zz⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (w', b'', zz))))
    rw [hch]
  obtain ⟨t, ht⟩ : ∃ t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j),
      roleAddr mask j t = z := ⟨(roleAddr mask j).symm z, by simp⟩
  subst ht
  have hmidAt : m (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
      ((freeMiddleRows d.1 d.2 (freeSourceRows d.1 uR) v b' (roleAddr mask j t) : ℚ) : ℂ) +
        Complex.I * ((freeMiddleRows d.1 d.2 (freeSourceRows d.1 uI) v b' (roleAddr mask j t) : ℚ) : ℂ) := by
    have hsum : m (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
        ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t))).sum := rfl
    rw [hsum]
    have hterm : ∀ e : ScheduledMiddleEntry d.1,
        scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
          scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sR.ofLp x)
              (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) +
            Complex.I * scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sI.ofLp x)
              (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) := by
      intro e
      have hcongr : scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
          scheduledMiddleComplex mask j hs d.1 d.2 e
            (fun x => sR.ofLp x + Complex.I * sI.ofLp x)
            (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) :=
        scheduledMiddleComplex_congr_slice mask j hs d.1 d.2 e (fun x => s.ofLp x)
          (fun x => sR.ofLp x + Complex.I * sI.ofLp x) a v b' t
          (fun w' b'' zz => hsrcsplit w' b'' zz)
      rw [hcongr, scheduledMiddleComplex_add mask j hs d.1 d.2 e (fun x => sR.ofLp x)
        (fun x => Complex.I * sI.ofLp x),
        scheduledMiddleComplex_smul mask j hs d.1 d.2 e (fun x => sI.ofLp x) Complex.I]
    rw [List.map_congr_left (fun e _ => hterm e)]
    have hsplitSum : ∀ (f g : ScheduledMiddleEntry d.1 → ℂ),
        ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e => f e + Complex.I * g e).sum =
          ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map f).sum +
            Complex.I * ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map g).sum := by
      intro f g
      induction (Finset.univ.toList : List (ScheduledMiddleEntry d.1)) with
      | nil => simp
      | cons e rest ih => simp [ih, add_assoc, add_comm, add_left_comm, mul_add]
    rw [hsplitSum, hcompMid uR sR hsR v b' t, hcompMid uI sI hsI v b' t]
  -- target split on the slice, then component readbacks
  set mR : Vector (N mask j) := WithLp.toLp 2 fun n =>
    ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
      scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sR.ofLp x) n).sum with hmR_def
  set mI : Vector (N mask j) := WithLp.toLp 2 fun n =>
    ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
      scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sI.ofLp x) n).sum with hmI_def
  have hmR : readRows (scheduledFreeSlot mask j hs a) mR
      (freeMiddleRows d.1 d.2 (freeSourceRows d.1 uR)) := by
    intro r
    obtain ⟨v₀, b₀, zz⟩ := r
    obtain ⟨t₀, ht₀⟩ : ∃ t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j),
        roleAddr mask j t = zz := ⟨(roleAddr mask j).symm zz, by simp⟩
    subst ht₀
    have h := hcompMid uR sR hsR v₀ b₀ t₀
    exact h
  have hmI : readRows (scheduledFreeSlot mask j hs a) mI
      (freeMiddleRows d.1 d.2 (freeSourceRows d.1 uI)) := by
    intro r
    obtain ⟨v₀, b₀, zz⟩ := r
    obtain ⟨t₀, ht₀⟩ : ∃ t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j),
        roleAddr mask j t = zz := ⟨(roleAddr mask j).symm zz, by simp⟩
    subst ht₀
    have h := hcompMid uI sI hsI v₀ b₀ t₀
    exact h
  obtain ⟨_, htR⟩ := scheduledFreeDescriptor_readback mask j hs d.1 d.2 src src a i
    (sliceCastVector mask j hs a uR) mR uR (fun r => hR r.1 r.2.1 r.2.2) hmR
  obtain ⟨_, htI⟩ := scheduledFreeDescriptor_readback mask j hs d.1 d.2 src src a i
    (sliceCastVector mask j hs a uI) mI uI (fun r => hI r.1 r.2.1 r.2.2) hmI
  have htarget : (emitScheduledFreeTargets mask j hs d.1 src).action i m
        (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
      ((delivery (.inr d.1, d.2) uR v b' (roleAddr mask j t) : ℚ) : ℂ) +
        Complex.I * ((delivery (.inr d.1, d.2) uI v b' (roleAddr mask j t) : ℚ) : ℂ) := by
    have hsplit : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
        (tt : Addr (A k) (Width mask j)),
        m (scheduledFreeSlot mask j hs a (w, b, tt)) =
          mR (scheduledFreeSlot mask j hs a (w, b, tt)) +
            Complex.I * mI (scheduledFreeSlot mask j hs a (w, b, tt)) := by
      intro w b tt
      obtain ⟨t₂, ht₂⟩ : ∃ t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j),
          roleAddr mask j t = tt := ⟨(roleAddr mask j).symm tt, by simp⟩
      subst ht₂
      have hsumM : m (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) =
          ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
            scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂))).sum := rfl
      have hsumR : mR (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) =
          ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
            scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sR.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂))).sum := rfl
      have hsumI : mI (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) =
          ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
            scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sI.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂))).sum := rfl
      have hterm : ∀ e : ScheduledMiddleEntry d.1,
          scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) =
            scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sR.ofLp x)
                (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) +
              Complex.I * scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => sI.ofLp x)
                (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) := by
        intro e
        have hcongr : scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) =
            scheduledMiddleComplex mask j hs d.1 d.2 e
              (fun x => sR.ofLp x + Complex.I * sI.ofLp x)
              (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t₂)) :=
          scheduledMiddleComplex_congr_slice mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (fun x => sR.ofLp x + Complex.I * sI.ofLp x) a w b t₂
            (fun w' b'' zz => hsrcsplit w' b'' zz)
        rw [hcongr, scheduledMiddleComplex_add mask j hs d.1 d.2 e (fun x => sR.ofLp x)
          (fun x => Complex.I * sI.ofLp x),
          scheduledMiddleComplex_smul mask j hs d.1 d.2 e (fun x => sI.ofLp x) Complex.I]
      rw [hsumM, hsumR, hsumI, List.map_congr_left (fun e _ => hterm e)]
      have hsplitSum : ∀ (f g : ScheduledMiddleEntry d.1 → ℂ),
          ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e => f e + Complex.I * g e).sum =
            ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map f).sum +
              Complex.I * ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map g).sum := by
        intro f g
        induction (Finset.univ.toList : List (ScheduledMiddleEntry d.1)) with
        | nil => simp
        | cons e rest ih => simp [ih, add_assoc, add_comm, add_left_comm, mul_add]
      rw [hsplitSum]
    have h := endFold_split_slice mask j hs true d.1 src i a m mR mI hsplit v b'
      (roleAddr mask j t)
    have hRtarget := htR (v, b', roleAddr mask j t)
    have hItarget := htI (v, b', roleAddr mask j t)
    rw [show (emitScheduledFreeTargets mask j hs d.1 src) =
        endFold mask j hs true d.1 (scheduledFreeRoles k) src from rfl, h]
    unfold emitScheduledFreeTargets at hRtarget hItarget
    rw [hRtarget, hItarget]
    rfl
  have hslot : freeWordExact mask j hs src i acc d
        (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) =
      acc (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) +
        (emitScheduledFreeTargets mask j hs d.1 src).action i m
          (scheduledFreeSlot mask j hs a (v, b', roleAddr mask j t)) := rfl
  rw [hslot, htarget]






/-- Folding the complex charged words over a list on slice `a`: the
result is the accumulator plus the cast of the rational
charged-prefix delivery fold, on both components. -/
private theorem chargedFold_slice (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I) (aSlice : Slice mask j)
    (uR uI : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src i (scheduledFreeSlot mask j hs aSlice (w, b, z))) =
        ((uR w b z : ℚ) : ℂ) + Complex.I * ((uI w b z : ℚ) : ℂ)) :
    ∀ (ds : List (ChargedWord k)) (v : WalshFilmLabel k)
      (b' : Fin (walshShiftCount k)) (z : Addr (A k) (Width mask j))
      (acc₀ : Fin (N mask j) → ℂ) (a₀ x₀ : RationalRows k (Width mask j)),
      (∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
        (t : Addr (A k) (Width mask j)),
        acc₀ (scheduledFreeSlot mask j hs aSlice (w, b, t)) =
          ((a₀ w b t : ℚ) : ℂ) + Complex.I * ((x₀ w b t : ℚ) : ℂ)) →
      ds.foldl (chargedWordExact mask j hs (src i)) acc₀
          (scheduledFreeSlot mask j hs aSlice (v, b', z)) =
        acc₀ (scheduledFreeSlot mask j hs aSlice (v, b', z)) +
          (((ds.foldl (fun ac d => ac + delivery (chargedWordDescriptor d) uR) a₀) v b' z : ℚ) : ℂ) +
            Complex.I * (((ds.foldl (fun ac d => ac + delivery (chargedWordDescriptor d) uI) x₀) v b' z : ℚ) : ℂ) -
          (((a₀ v b' z : ℚ) : ℂ) + Complex.I * ((x₀ v b' z : ℚ) : ℂ)) := by
  intro ds v b' z acc₀ a₀ x₀ hacc
  induction ds generalizing acc₀ a₀ x₀ with
  | nil => simp [hacc v b' z]
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have hacc' : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
        (t : Addr (A k) (Width mask j)),
        chargedWordExact mask j hs (src i) acc₀ d
            (scheduledFreeSlot mask j hs aSlice (w, b, t)) =
          (((a₀ + delivery (chargedWordDescriptor d) uR) w b t : ℚ) : ℂ) +
            Complex.I * (((x₀ + delivery (chargedWordDescriptor d) uI) w b t : ℚ) : ℂ) := by
      intro w b t
      rw [chargedWord_complex mask j hs d.1 d.2 (src i) acc₀ aSlice uR uI
        (fun w' b'' t' => hu w' b'' t') w b t, hacc w b t]
      simp only [Pi.add_apply, chargedWordDescriptor]
      push_cast
      ring
    have ih' := ih
      (acc₀ := chargedWordExact mask j hs (src i) acc₀ d)
      (a₀ := a₀ + delivery (chargedWordDescriptor d) uR)
      (x₀ := x₀ + delivery (chargedWordDescriptor d) uI) hacc'
    rw [ih', hacc' v b' z, hacc v b' z]
    simp only [Pi.add_apply]
    push_cast
    ring

/-- Folding the complex free words over a list on slice `a`, starting
from a complex accumulator reading the rational rows `a₀`/`x₀`. -/
private theorem freeFold_slice (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I) (aSlice : Slice mask j)
    (uR uI : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src i (scheduledFreeSlot mask j hs aSlice (w, b, z))) =
        ((uR w b z : ℚ) : ℂ) + Complex.I * ((uI w b z : ℚ) : ℂ)) :
    ∀ (ds : List (FreeWord k)) (v : WalshFilmLabel k)
      (b' : Fin (walshShiftCount k)) (z : Addr (A k) (Width mask j))
      (acc₀ : Fin (N mask j) → ℂ) (a₀ x₀ : RationalRows k (Width mask j)),
      (∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
        (t : Addr (A k) (Width mask j)),
        acc₀ (scheduledFreeSlot mask j hs aSlice (w, b, t)) =
          ((a₀ w b t : ℚ) : ℂ) + Complex.I * ((x₀ w b t : ℚ) : ℂ)) →
      ds.foldl (freeWordExact mask j hs src i) acc₀
          (scheduledFreeSlot mask j hs aSlice (v, b', z)) =
        acc₀ (scheduledFreeSlot mask j hs aSlice (v, b', z)) +
          (((ds.foldl (fun ac d => ac + delivery (freeWordDescriptor d) uR) a₀) v b' z : ℚ) : ℂ) +
            Complex.I * (((ds.foldl (fun ac d => ac + delivery (freeWordDescriptor d) uI) x₀) v b' z : ℚ) : ℂ) -
          (((a₀ v b' z : ℚ) : ℂ) + Complex.I * ((x₀ v b' z : ℚ) : ℂ)) := by
  intro ds v b' z acc₀ a₀ x₀ hacc
  induction ds generalizing acc₀ a₀ x₀ with
  | nil => simp [hacc v b' z]
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have hacc' : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
        (t : Addr (A k) (Width mask j)),
        freeWordExact mask j hs src i acc₀ d
            (scheduledFreeSlot mask j hs aSlice (w, b, t)) =
          (((a₀ + delivery (freeWordDescriptor d) uR) w b t : ℚ) : ℂ) +
            Complex.I * (((x₀ + delivery (freeWordDescriptor d) uI) w b t : ℚ) : ℂ) := by
      intro w b t
      rw [freeWord_complex mask j hs src i acc₀ d aSlice uR uI
        (fun w' b'' t' => hu w' b'' t') w b t, hacc w b t]
      simp only [Pi.add_apply, freeWordDescriptor]
      push_cast
      ring
    have ih' := ih
      (acc₀ := freeWordExact mask j hs src i acc₀ d)
      (a₀ := a₀ + delivery (freeWordDescriptor d) uR)
      (x₀ := x₀ + delivery (freeWordDescriptor d) uI) hacc'
    rw [ih', hacc' v b' z, hacc v b' z]
    simp only [Pi.add_apply]
    push_cast
    ring

/-- The mixed slice fold, at the half-count accumulator: on slice `a`
the exact mixed film agrees with the complex cast of the full
delivery fold over the generated film applied to the component rows
of the source. -/
private theorem mixedFold_slice (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I)
    (aSlice : Slice mask j) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      mixedReachedExact mask j hs src i
          (fun n => (halfCount k : ℂ) * value k (src i n))
          (scheduledFreeSlot mask j hs aSlice (v, b', z)) =
        ((((walshRectangleDescriptorFilm k).foldl (fun ac d => ac + delivery d
            (bankRows mask j hs aSlice false (src i)))
            (fun w b t => halfCount k *
              bankRows mask j hs aSlice false (src i) w b t)) v b' z : ℚ) : ℂ) +
          Complex.I * ((((walshRectangleDescriptorFilm k).foldl (fun ac d => ac + delivery d
              (bankRows mask j hs aSlice true (src i)))
              (fun w b t => halfCount k *
                bankRows mask j hs aSlice true (src i) w b t)) v b' z : ℚ) : ℂ) := by
  intro v b' z
  have hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      value k (src i (scheduledFreeSlot mask j hs aSlice (w, b, t))) =
        ((bankRows mask j hs aSlice false (src i) w b t : ℚ) : ℂ) +
          Complex.I * ((bankRows mask j hs aSlice true (src i) w b t : ℚ) : ℂ) :=
    fun w b t => value_reads_source mask j hs aSlice (src i) w b t
  have hacc : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      (fun n => (halfCount k : ℂ) * value k (src i n))
          (scheduledFreeSlot mask j hs aSlice (w, b, t)) =
        (((fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t) w b t : ℚ) : ℂ) +
          Complex.I * (((fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t) w b t : ℚ) : ℂ) := by
    intro w b t
    simp only []
    rw [hu w b t, halfCount]
    push_cast
    ring
  have hcharged := chargedFold_slice mask j hs src i aSlice
    (bankRows mask j hs aSlice false (src i)) (bankRows mask j hs aSlice true (src i))
    hu (generatedChargedWords k) v b' z
    (fun n => (halfCount k : ℂ) * value k (src i n))
    (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)
    (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t) hacc
  have hfree := freeFold_slice mask j hs src i aSlice
    (bankRows mask j hs aSlice false (src i)) (bankRows mask j hs aSlice true (src i))
    hu (generatedFreeWords k) v b' z
    ((generatedChargedWords k).foldl (chargedWordExact mask j hs (src i))
      (fun n => (halfCount k : ℂ) * value k (src i n)))
    (((generatedChargedWords k).map chargedWordDescriptor).foldl
      (fun ac d => ac + delivery d (bankRows mask j hs aSlice false (src i)))
      (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t))
    (((generatedChargedWords k).map chargedWordDescriptor).foldl
      (fun ac d => ac + delivery d (bankRows mask j hs aSlice true (src i)))
      (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t)) ?_
  · unfold mixedReachedExact
    rw [hfree]
    have hmapC : (generatedChargedWords k).map chargedWordDescriptor =
        (generatedChargedWords k).map chargedWordDescriptor := rfl
    rw [generatedDescriptor_split]
    simp only [List.foldl_append]
    have e1 : (((generatedChargedWords k).map chargedWordDescriptor).foldl
        (fun ac d => ac + delivery d (bankRows mask j hs aSlice false (src i)))
        (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)) =
        ((generatedChargedWords k).foldl (fun ac d => ac + delivery (chargedWordDescriptor d)
          (bankRows mask j hs aSlice false (src i)))
          (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)) := by
      rw [List.foldl_map]
    have e2 : (((generatedChargedWords k).map chargedWordDescriptor).foldl
        (fun ac d => ac + delivery d (bankRows mask j hs aSlice true (src i)))
        (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t)) =
        ((generatedChargedWords k).foldl (fun ac d => ac + delivery (chargedWordDescriptor d)
          (bankRows mask j hs aSlice true (src i)))
          (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t)) := by
      rw [List.foldl_map]
    rw [hcharged, e1, e2]
    have haccv := hacc v b' z
    simp only [] at haccv
    rw [haccv]
    have e3 : ∀ (u : RationalRows k (Width mask j)) (a0 : RationalRows k (Width mask j)),
        ((generatedFreeWords k).foldl (fun ac d => ac + delivery (freeWordDescriptor d) u) a0) =
          (((generatedFreeWords k).map freeWordDescriptor).foldl (fun ac d => ac + delivery d u) a0) := by
      intro u a0
      rw [List.foldl_map]
    rw [e3, e3]
    ring_nf
  · intro w b t
    have h := chargedFold_slice mask j hs src i aSlice
      (bankRows mask j hs aSlice false (src i)) (bankRows mask j hs aSlice true (src i))
      hu (generatedChargedWords k) w b t
      (fun n => (halfCount k : ℂ) * value k (src i n))
      (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)
      (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t) hacc
    rw [h]
    have haccw := hacc w b t
    simp only [] at haccw
    rw [haccw]
    have e1 : (((generatedChargedWords k).map chargedWordDescriptor).foldl
        (fun ac d => ac + delivery d (bankRows mask j hs aSlice false (src i)))
        (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)) =
        ((generatedChargedWords k).foldl (fun ac d => ac + delivery (chargedWordDescriptor d)
          (bankRows mask j hs aSlice false (src i)))
          (fun w b t => halfCount k * bankRows mask j hs aSlice false (src i) w b t)) := by
      rw [List.foldl_map]
    have e2 : (((generatedChargedWords k).map chargedWordDescriptor).foldl
        (fun ac d => ac + delivery d (bankRows mask j hs aSlice true (src i)))
        (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t)) =
        ((generatedChargedWords k).foldl (fun ac d => ac + delivery (chargedWordDescriptor d)
          (bankRows mask j hs aSlice true (src i)))
          (fun w b t => halfCount k * bankRows mask j hs aSlice true (src i) w b t)) := by
      rw [List.foldl_map]
    rw [e1, e2]
    push_cast
    ring
/-- Diagonal identification, rational form: the Walsh–diagonal–Walsh
transform of a shift row over `ℚ` is `walshSharedShiftedCount` on
that row, by `walshSharedShiftedCount_frequency` and involutivity of
the check sample.  Here `x` is a full bank (all shift rows) and `w`
is its label. -/
private theorem walshSharedShiftedCount_eq_walshDiag (hs : (sh mask j).level = 1)
    (x : WalshFilmLabel k → WalshGeneratedBank k (Width mask j))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    walshSharedShiftedCount x w b =
      (Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j)) *ᵥ
        (fun s => ((shiftedCount (walshGeneratedNodeSign s) (beta k b) : ℚ)) *
          (((Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j)) *ᵥ (x w b)) s)) := by
  have hfreq : ∀ (a : Addr (WalshGeneratedAxes k) (Width mask j)),
      walshCheckSample (walshSharedShiftedCount x w) b a =
        ((shiftedCount (walshGeneratedNodeSign a) (beta k b) : ℚ)) *
          walshCheckSample (x w) b a :=
    fun a => walshSharedShiftedCount_frequency x w b a
  have hfun : walshCheckSample (walshSharedShiftedCount x w) =
      (fun (b' : Fin (walshShiftCount k)) (a : Addr (WalshGeneratedAxes k) (Width mask j)) =>
        walshCheckSample (walshSharedShiftedCount x w) b' a) := rfl
  have hinv := walshCheckSample_involutive (X := walshSharedShiftedCount x w)
  funext t
  have ht : walshSharedShiftedCount x w b t =
      walshCheckSample (walshCheckSample (walshSharedShiftedCount x w)) b t := by
    rw [hinv]
  rw [ht, walshCheckSample_eq_sum]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s _
  rw [hfreq s, walshCheckSample_eq_sum]

/-- The diagonal identification on one shift row (complex form):
`hornerRowLin` applied to the cast of a rational row is the cast of
`walshSharedShiftedCount` on that row. -/
private theorem hornerRowLin_cast (hs : (sh mask j).level = 1)
    (x : WalshFilmLabel k → WalshGeneratedBank k (Width mask j))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (Width mask j)) :
    (hornerRowLin mask j b
        (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ)))).ofLp z =
      (((walshSharedShiftedCount x) w b z : ℚ) : ℂ) := by
  rw [walshSharedShiftedCount_eq_walshDiag mask j hs x w b]
  -- abbreviations
  set Wq : Matrix (Addr (WalshGeneratedAxes k) (Width mask j))
      (Addr (WalshGeneratedAxes k) (Width mask j)) ℚ :=
    Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j) with hWq
  set Wc : Matrix (Addr (WalshGeneratedAxes k) (Width mask j))
      (Addr (WalshGeneratedAxes k) (Width mask j)) ℂ :=
    Wq.map (algebraMap ℚ ℂ) with hWc
  set d : Addr (WalshGeneratedAxes k) (Width mask j) → ℚ :=
    fun s => ((shiftedCount (walshGeneratedNodeSign s) (beta k b) : ℚ)) with hd
  have hcast1 : ∀ (u : Addr (WalshGeneratedAxes k) (Width mask j) → ℚ),
      (Matrix.toEuclideanLin (𝕜 := ℂ) Wc (WithLp.toLp 2 (fun t => ((u t : ℚ) : ℂ)))).ofLp =
        (fun t => (((Wq *ᵥ u) t : ℚ) : ℂ)) := by
    intro u
    have h := walshCast_mulVec (k := k) (Width mask j) u
    have hof : (Matrix.toEuclideanLin (𝕜 := ℂ) Wc (WithLp.toLp 2 (fun t => ((u t : ℚ) : ℂ)))).ofLp =
        Wc *ᵥ (fun t => ((u t : ℚ) : ℂ)) := by
      funext t
      simp only [Matrix.toEuclideanLin]
      rw [Matrix.ofLp_toLpLin]
      simp [Matrix.toLin'_apply]
    rw [hof, h]
  have hdiag : ∀ (v : Addr (WalshGeneratedAxes k) (Width mask j) → ℂ) (s : Addr (WalshGeneratedAxes k) (Width mask j)),
      (Matrix.toEuclideanLin (𝕜 := ℂ) (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ)))
          (WithLp.toLp 2 v)).ofLp s =
        ((d s : ℚ) : ℂ) * v s := by
    intro v s
    have : (Matrix.toEuclideanLin (𝕜 := ℂ) (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ)))
          (WithLp.toLp 2 v)).ofLp =
        (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ))) *ᵥ v := by
      funext t
      simp only [Matrix.toEuclideanLin]
      rw [Matrix.ofLp_toLpLin]
      simp [Matrix.toLin'_apply]
    rw [this]
    simp [Matrix.mulVec_diagonal]
  unfold hornerRowLin hornerDiag
  simp only [LinearMap.comp_apply]
  have step1 : ((Matrix.toEuclideanLin (𝕜 := ℂ) Wc
        (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ)))).ofLp) =
      (fun t => (((Wq *ᵥ (x w b)) t : ℚ) : ℂ)) := hcast1 (x w b)
  have step2 : ∀ (s : Addr (WalshGeneratedAxes k) (Width mask j)),
      (Matrix.toEuclideanLin (𝕜 := ℂ)
          (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ)))
          (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
            (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ))))).ofLp s =
        (((d s * ((Wq *ᵥ (x w b)) s) : ℚ)) : ℂ) := by
    intro s
    have hof2 : (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
          (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ)))) =
        WithLp.toLp 2 (fun t => (((Wq *ᵥ (x w b)) t : ℚ) : ℂ)) := by
      apply WithLp.ofLp_injective (p := 2)
      exact step1
    rw [hof2, hdiag]
    push_cast
    ring
  have step3 : (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
        (Matrix.toEuclideanLin (𝕜 := ℂ) (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ)))
          (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
            (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ)))))).ofLp z =
      ((((Wq *ᵥ (fun s => d s * ((Wq *ᵥ (x w b)) s))) z : ℚ)) : ℂ) := by
    have hvec : (Matrix.toEuclideanLin (𝕜 := ℂ) (Matrix.diagonal (fun a => ((d a : ℚ) : ℂ)))
          (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
            (WithLp.toLp 2 (fun t => (((x w b) t : ℚ) : ℂ))))) =
        WithLp.toLp 2 (fun s => (((d s * ((Wq *ᵥ (x w b)) s) : ℚ)) : ℂ)) := by
      apply WithLp.ofLp_injective (p := 2)
      funext s
      exact step2 s
    rw [hvec]
    have hof3 : (Matrix.toEuclideanLin (𝕜 := ℂ) Wc
          (WithLp.toLp 2 (fun s => (((d s * ((Wq *ᵥ (x w b)) s) : ℚ)) : ℂ)))).ofLp =
        (fun t => ((((Wq *ᵥ (fun s => d s * ((Wq *ᵥ (x w b)) s))) t : ℚ)) : ℂ)) :=
      hcast1 _
    rw [hof3]
  exact step3

/-- Public bridge, local coordinate form: at
`scheduledFreeSlot mask j hs a (w, b, z)` the exact mixed film agrees
with `hornerFilmLin` applied to `hornerRead` of the source bank.  Both
components match: the real part is the cast of the real delivery fold
and the imaginary part is `I` times the cast of the imaginary delivery
fold, and each equals the corresponding `walshSharedShiftedCount` row
through `hornerRowLin_cast`. -/
theorem mixedReachedExact_eq_hornerFilmLin (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I) (a : Slice mask j)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (WalshGeneratedPhysical.A k) (Width mask j)) :
    mixedReachedExact mask j hs src i
        (fun n => (halfCount k : ℂ) * value k (src i n))
        (scheduledFreeSlot mask j hs a (w, b, z)) =
      (hornerFilmLin mask j hs (hornerRead mask j i src)).ofLp
        (scheduledFreeSlot mask j hs a (w, b, z)) := by
  rw [mixedFold_slice mask j hs src i a w b z]
  rw [hornerFilmLin_coord mask j hs (hornerRead mask j i src) a w b z]
  have hread : ∀ t : Addr (WalshGeneratedPhysical.A k) (Width mask j),
      (hornerRead mask j i src).ofLp (scheduledFreeSlot mask j hs a (w, b, t)) =
        ((bankRows mask j hs a false (src i) w b t : ℚ) : ℂ) +
          Complex.I * ((bankRows mask j hs a true (src i) w b t : ℚ) : ℂ) :=
    fun t => value_reads_source mask j hs a (src i) w b t
  have hrowR : (WithLp.toLp 2
        (fun t => (hornerRead mask j i src).ofLp (scheduledFreeSlot mask j hs a (w, b, t)))) =
      (WithLp.toLp 2 (fun t => (((bankRows mask j hs a false (src i) w b t : ℚ) : ℂ) +
        Complex.I * ((bankRows mask j hs a true (src i) w b t : ℚ) : ℂ)))) := by
    congr 1
    funext t
    exact hread t
  have hsplit : (WithLp.toLp 2
        (fun t => (((bankRows mask j hs a false (src i) w b t : ℚ) : ℂ) +
          Complex.I * ((bankRows mask j hs a true (src i) w b t : ℚ) : ℂ)))) =
      (WithLp.toLp 2 (fun t => ((bankRows mask j hs a false (src i) w b t : ℚ) : ℂ))) +
        Complex.I • (WithLp.toLp 2 (fun t => ((bankRows mask j hs a true (src i) w b t : ℚ) : ℂ))) := by
    apply WithLp.ofLp_injective (p := 2)
    funext t
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hfoldR := scheduledDescriptorFilm_delivery (k := k)
    (bankRows mask j hs a false (src i))
  have hfoldI := scheduledDescriptorFilm_delivery (k := k)
    (bankRows mask j hs a true (src i))
  have eR : ((walshRectangleDescriptorFilm k).foldl (fun ac d => ac + delivery d
        (bankRows mask j hs a false (src i)))
        (fun w' b' t => halfCount k * bankRows mask j hs a false (src i) w' b' t)) =
      walshSharedShiftedCount (bankRows mask j hs a false (src i)) := by
    have hinit : (fun w' b' t => halfCount k * bankRows mask j hs a false (src i) w' b' t) =
        (fun w' b' t => ((walshQueryCount k : ℚ) / 2) * bankRows mask j hs a false (src i) w' b' t) := by
      funext w' b' t
      simp [halfCount]
    rw [hinit]
    exact hfoldR
  have eI : ((walshRectangleDescriptorFilm k).foldl (fun ac d => ac + delivery d
        (bankRows mask j hs a true (src i)))
        (fun w' b' t => halfCount k * bankRows mask j hs a true (src i) w' b' t)) =
      walshSharedShiftedCount (bankRows mask j hs a true (src i)) := by
    have hinit : (fun w' b' t => halfCount k * bankRows mask j hs a true (src i) w' b' t) =
        (fun w' b' t => ((walshQueryCount k : ℚ) / 2) * bankRows mask j hs a true (src i) w' b' t) := by
      funext w' b' t
      simp [halfCount]
    rw [hinit]
    exact hfoldI
  rw [eR, eI, hrowR, hsplit, map_add, map_smul]
  have h1 := hornerRowLin_cast mask j hs (bankRows mask j hs a false (src i)) w b z
  have h2 := hornerRowLin_cast mask j hs (bankRows mask j hs a true (src i)) w b z
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  rw [h1, h2]

/-- Public bridge, global coordinate form required by
`scheduledRoundedPredictor_propagation`: for every bank `a` and every
slot `z`, the exact mixed film seeded at the half-count accumulator
equals `hornerFilmLin` applied to `hornerRead` of `a`, at `z`.  The
slot `z` is written through `free_slot_surj` as
`scheduledFreeSlot mask j hs a (w, b, t)`, where the local bridge
applies. -/
theorem mixedReachedExact_eq_hornerFilmLin_all (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I)
    (a : Bank (I := I) mask j) (z : Fin (N mask j)) :
    mixedReachedExact mask j hs a i
        (fun n => (halfCount k : ℂ) * value k (a i n)) z =
      (hornerFilmLin mask j hs (hornerRead mask j i a)) z := by
  obtain ⟨aS, w, b, t, rfl⟩ := free_slot_surj mask j hs z
  exact mixedReachedExact_eq_hornerFilmLin mask j hs a i aS w b t

#print axioms mixedReachedExact_eq_hornerFilmLin
#print axioms mixedReachedExact_eq_hornerFilmLin_all
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
