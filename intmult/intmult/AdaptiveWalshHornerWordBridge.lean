/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRoundedHornerPrecision
import AdaptiveWalshFreeRectangleExecution
import AdaptiveWalshScheduledNumeratorBound
import AdaptiveWalshPredictorScale
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshWidthBudget
import Mathlib.Analysis.CStarAlgebra.Matrix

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

/-! ## Bridge: exact mixed film agrees with the Horner film operator

The rational delivery lemmas (`scheduledDescriptorFilm_delivery`,
`scheduledIdealFilm_eq`) are stated over `ℚ`.  A complex record value is
recovered from its two dyadic components (`scheduledComponent_value` in
`AdaptiveWalshScheduledNumeratorBound`), and both the exact charged/free
word actions and `hornerRowLin` are `ℚ`-linear before casting, so the
bridge is proved componentwise and reassembled. -/

/-- The complex value of a record is the cast of its real component plus
`i` times the cast of its imaginary component. -/
theorem value_eq_components {k : ℕ} (x : Record k) :
    value k x = ((component false x : ℚ) : ℂ) +
      Complex.I * ((component true x : ℚ) : ℂ) := by
  have h := scheduledComponent_value (k := k) false x
  have h' := scheduledComponent_value (k := k) true x
  have hre : (value k x).re = ((component false x : ℚ) : ℝ) := by
    simp only [Bool.false_eq_true, if_false] at h
    exact h.symm
  have him : (value k x).im = ((component true x : ℚ) : ℝ) := by
    simp only [if_true] at h'
    exact h'.symm
  rw [← Complex.re_add_im (value k x), hre, him]
  apply Complex.ext <;> simp

/-- Casting a rational row to `ℂ` is compatible with the Walsh matrix:
`(W *ᵥ (q ↦ (q:ℂ))) = ((W *ᵥ q : ℚ) ↦ (·:ℂ))`. -/
theorem walshCast_mulVec (h : ℕ) (u : Addr (WalshGeneratedAxes k) h → ℚ) :
    ((Plan.walshMatrix (WalshGeneratedAxes k) h).map (algebraMap ℚ ℂ)) *ᵥ
        (fun t => (u t : ℂ)) =
      fun t => (((Plan.walshMatrix (WalshGeneratedAxes k) h) *ᵥ u) t : ℂ) := by
  funext t
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply]



/-- The value vector of a bank slice reads the source rows on both
components simultaneously, reassembled by `value_eq_components`. -/
theorem value_reads_source (hs : (sh mask j).level = 1)
    (a : Slice mask j) (x : Fin (N mask j) → Record k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (Width mask j)) :
    value k (x (scheduledFreeSlot mask j hs a (w, b, z))) =
      ((bankRows mask j hs a false x w b z : ℚ) : ℂ) +
        Complex.I * ((bankRows mask j hs a true x w b z : ℚ) : ℂ) := by
  rw [value_eq_components]
  rfl

/-- One charged visit in the exact form produced by `chargedExactStep`.

`visitCommon` is `emitChargedCommon` precomposed with `Prod.fst` on the
pair state, so its action at `(src, 0)` is the action of `emitChargedCommon`
with the constant-in-`I` bank `fun _ => src` at any index; apply
`scheduledChargedVisit_readback` for the matching shift and
`scheduledChargedVisit_otherShift` otherwise.  The source hypothesis is
that the complex values read the rational rows `u` on this slice. -/
theorem chargedStep_apply (hs : (sh mask j).level = 1)
    (r : ChargedAt k) (q : HermiteFraction) (src : Fin (N mask j) → Record k)
    (acc : Fin (N mask j) → ℂ) (e : Fin (p k + 1) × Fin (walshShiftCount k))
    (u : RationalRows k (Width mask j)) (a : Slice mask j)
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((u w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      chargedExactStep mask j hs r (scratchLabel k) q src acc e
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          if e.2 = b' then ((chargedQuery r q u e.1 v b' z : ℚ) : ℂ) else 0 := by
  intro v b' z
  have hread : readRows (scheduledFreeSlot mask j hs a)
      (WithLp.toLp 2 (value k ∘ src)) u := by
    intro r'
    exact hu r'.1 r'.2.1 r'.2.2
  by_cases hb : e.2 = b'
  · subst hb
    rw [if_pos rfl]
    have h := scheduledChargedVisit_readback mask j hs r e.1 (scratchLabel k) e.2 q
      Prod.fst Prod.snd (src, fun _ => 0) (WithLp.toLp 2 (value k ∘ src))
      (WithLp.toLp 2 acc) a u hread v z
    exact h
  · rw [if_neg hb, add_zero]
    have h := scheduledChargedVisit_otherShift mask j hs r e.1 (scratchLabel k) v e.2 b' hb q
      ((visitCommon mask j hs r (scratchLabel k) e).action ((src, fun _ => 0) : (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k))
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 (scratchLabel k) e.2)
          (value k ∘ src) 0))) acc a z
    exact h

/-- Shifting the initial accumulator of a rational charged fold shifts
the result by the same amount. -/
theorem rationalFold_shift (es : List (Fin (p k + 1) × Fin (walshShiftCount k)))
    (b' : Fin (walshShiftCount k)) (r : ChargedAt k) (q : HermiteFraction)
    (u : RationalRows k (Width mask j)) (v : WalshFilmLabel k)
    (z : Addr (A k) (Width mask j)) (x : ℚ) :
    es.foldl (fun a' e => a' + if e.2 = b' then chargedQuery r q u e.1 v b' z else 0) x =
      x + es.foldl (fun a' e => a' + if e.2 = b' then chargedQuery r q u e.1 v b' z else 0) 0 := by
  induction es generalizing x with
  | nil => simp
  | cons e es ih =>
    by_cases hb : e.2 = b'
    · simp only [List.foldl_cons, hb, if_true, zero_add]
      rw [ih (x + chargedQuery r q u e.1 v b' z), ih (chargedQuery r q u e.1 v b' z)]
      ring
    · simp only [List.foldl_cons, hb, if_false, add_zero, zero_add]
      exact ih x

/-- One charged word: fold the visit formula over the entry list and
recognize the rational charged fold (`scheduledChargedDescriptor_readback`). -/
theorem chargedWord_apply (hs : (sh mask j).level = 1)
    (r : ChargedAt k) (q : HermiteFraction) (src : Fin (N mask j) → Record k)
    (acc : Fin (N mask j) → ℂ) (a : Slice mask j)
    (u : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((u w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      chargedWordExact mask j hs src acc (r, q)
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          ((delivery (.inl r, q) u v b' z : ℚ) : ℂ) := by
  intro v b' z
  have hfold : ∀ (es : List (Fin (p k + 1) × Fin (walshShiftCount k)))
      (ca : Fin (N mask j) → ℂ) (a₀ : ℚ),
      es.foldl (chargedExactStep mask j hs r (scratchLabel k) q src) ca
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        ca (scheduledFreeSlot mask j hs a (v, b', z)) +
          (((es.foldl (fun a' e => a' + if e.2 = b' then chargedQuery r q u e.1 v b' z else 0) a₀ : ℚ)) : ℂ) -
          ((a₀ : ℚ) : ℂ) := by
    intro es ca a₀
    induction es generalizing ca a₀ with
    | nil => simp only [List.foldl_nil]; push_cast; ring
    | cons e es ih =>
      simp only [List.foldl_cons]
      by_cases hb : e.2 = b'
      · rw [if_pos hb]
        have hi := ih (chargedExactStep mask j hs r (scratchLabel k) q src ca e)
          (a₀ + chargedQuery r q u e.1 v b' z)
        rw [hi, chargedStep_apply mask j hs r q src ca e u a hu v b' z, if_pos hb]
        have e1 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := u) (v := v) (z := z) (x := a₀ + chargedQuery r q u e.1 v b' z)
        rw [e1]
        push_cast
        ring
      · rw [if_neg hb]
        have hi := ih (chargedExactStep mask j hs r (scratchLabel k) q src ca e) (a₀ + 0)
        rw [hi, chargedStep_apply mask j hs r q src ca e u a hu v b' z, if_neg hb]
        have e1 := rationalFold_shift mask j (es := es) (b' := b') (r := r) (q := q)
          (u := u) (v := v) (z := z) (x := a₀ + 0)
        rw [e1]
        push_cast
        ring
  have h := hfold (scheduledChargedEntries k) acc 0
  rw [chargedWordExact, h, scheduledChargedDescriptor_readback r q u 0 v b' z]
  simp

/-- Complex version of `scheduledMiddleTerm_slot`: under the row hypothesis
`hu`, a complex middle term at a slot of slice `a` is the cast of the
rational middle term of the rational rows `u`. -/
theorem scheduledMiddleComplex_slot (hs : (sh mask j).level = 1)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (q : HermiteFraction) (e : ScheduledMiddleEntry f)
    (s : Fin (N mask j) → ℂ) (a : Slice mask j)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j))
    (u : RationalRows k (Width mask j))
    (hu : ∀ r : Coord k (Width mask j),
      s (scheduledFreeSlot mask j hs a r) = ((u r.1 r.2.1 r.2.2 : ℚ) : ℂ)) :
    scheduledMiddleComplex mask j hs f q e s
        (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) =
      ((scheduledMiddleTerm mask j hs f q e
        (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
          then u (Classical.choose hn).1 (Classical.choose hn).2.1
            (Classical.choose hn).2.2 else 0)
        (scheduledFreeSlot mask j hs a (w, b, roleAddr mask j t)) : ℚ) : ℂ) := by
  by_cases hr : (e.2.2.1.val, e.2.2.2) = (w, b)
  · -- matched role
    have hrat := scheduledMiddleTerm_slot mask j hs f q e
      (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
        then u (Classical.choose hn).1 (Classical.choose hn).2.1
          (Classical.choose hn).2.2 else 0) a w b t
    rw [hr, if_pos rfl] at hrat
    obtain ⟨hr1, hr2⟩ := Prod.mk.injEq .. |>.mp hr
    -- the complex term sees the same slot: unfold with the chart witness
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
    -- unfold the complex term at this slot
    unfold scheduledMiddleComplex
    rw [dite_eq_left he]
    dsimp only
    rw [hchart]
    -- now massage: rewrite each `s (slot ...)` via hu, and the rational
    -- reconstructed input at those same slots via its choose characterization
    have hrec : ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
        (z : Addr (A k) (Width mask j)),
        (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
          then u (Classical.choose hn).1 (Classical.choose hn).2.1
            (Classical.choose hn).2.2 else 0)
          (scheduledFreeSlot mask j hs a (v, b', z)) = u v b' z := by
      intro v b' z
      have hex : ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (v, b', z) :=
        ⟨⟨v, b', z⟩, rfl⟩
      show (if hn : ∃ r : Coord k (Width mask j),
            scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (v, b', z)
          then u (Classical.choose hn).1 (Classical.choose hn).2.1
            (Classical.choose hn).2.2 else 0) = u v b' z
      rw [dite_eq_left hex]
      have hch : Classical.choose hex = (v, b', z) := by
        have hinj := scheduledFreeSlot_injective mask j hs
          (a₁ := (a, Classical.choose hex)) (a₂ := (a, (v, b', z)))
        exact congrArg Prod.snd (hinj (Classical.choose_spec hex))
      rw [hch]
    -- final assembly in the matched case: RHS is a cast of the rational
    -- slot row; LHS is the complex sum.  `hr ▸` aligns the row indices in
    -- the unfolded complex term with those in `hrat`.
    rw [hrat]
    rw [hr1, hr2]
    simp only [hu, hrec, Matrix.mulVec, dotProduct, Rat.cast_mul, Rat.cast_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    push_cast
    ring
  · -- unmatched role: rational term vanishes by the slot lemma
    have hrat := scheduledMiddleTerm_slot mask j hs f q e
      (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
        then u (Classical.choose hn).1 (Classical.choose hn).2.1
          (Classical.choose hn).2.2 else 0) a w b t
    rw [if_neg hr] at hrat
    rw [hrat]
    simp only [Rat.cast_zero]
    -- complex term: no role-embedding point maps to this slot
    unfold scheduledMiddleComplex
    have hnone : ¬ ∃ x, scheduledRoleIndex mask j hs (e.2.2.1.val, e.2.2.2) x =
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
      have h := scheduledFreeSlot_injective mask j hs
        (a₁ := ((chart x).1, (e.2.2.1.val, e.2.2.2, roleAddr mask j (chart x).2)))
        (a₂ := (a, (w, b, roleAddr mask j t))) (hh.symm.trans hx)
      have h2 : (↑e.2.2.1, e.2.2.2) = (w, b) :=
        congrArg (fun y => (y.2.1, y.2.2.1)) h
      exact hr h2
    rw [dite_eq_right hnone]

/-- One free word on a slice: the exact free action adds the cast of the
free delivery row.  The source and target sweeps are read through
`scheduledFreeDescriptor_readback` / `emitScheduledFreeSources_rows`; the
middle sum is identified by `scheduledMiddleSum_rows` after the
complex-to-rational cast lemma `scheduledMiddleComplex_slot`. -/
theorem freeWord_apply (hs : (sh mask j).level = 1)
    {I : Type} (src : Bank (I := I) mask j) (i : I)
    (acc : Fin (N mask j) → ℂ) (d : FreeWord k) (a : Slice mask j)
    (u : RationalRows k (Width mask j))
    (hu : ∀ (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      value k (src i (scheduledFreeSlot mask j hs a (w, b, z))) =
        ((u w b z : ℚ) : ℂ)) :
    ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      freeWordExact mask j hs src i acc d
          (scheduledFreeSlot mask j hs a (v, b', z)) =
        acc (scheduledFreeSlot mask j hs a (v, b', z)) +
          ((delivery (.inr d.1, d.2) u v b' z : ℚ) : ℂ) := by
  intro v b' z
  have hx : readRows (scheduledFreeSlot mask j hs a)
      (WithLp.toLp 2 (value k ∘ src i)) u := by
    intro r
    exact hu r.1 r.2.1 r.2.2
  set s : Vector (N mask j) :=
    (emitScheduledFreeSources mask j hs d.1 src).action i (freeVector (src i)) with hs_def
  set m : Vector (N mask j) := WithLp.toLp 2 fun n =>
    ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
      scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x) n).sum with hm_def
  have hs1 : readRows (scheduledFreeSlot mask j hs a) s (freeSourceRows d.1 u) :=
    emitScheduledFreeSources_rows mask j hs d.1 a src i _ u hx
  have hm : readRows (scheduledFreeSlot mask j hs a) m
      (freeMiddleRows d.1 d.2 (freeSourceRows d.1 u)) := by
    intro r
    obtain ⟨v₀, b₀, zz⟩ := r
    obtain ⟨t, ht⟩ : ∃ t : FlatWalshNode.NodeAddress (predAxes k) (sh mask j),
        roleAddr mask j t = zz := ⟨(roleAddr mask j).symm zz, by simp⟩
    subst ht
    have hsum : m (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t)) =
        ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t))).sum := rfl
    rw [hsum]
    have hcast : ∀ e : ScheduledMiddleEntry d.1,
        scheduledMiddleComplex mask j hs d.1 d.2 e (fun x => s.ofLp x)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t)) =
          ((scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t)) : ℚ) : ℂ) := by
      intro e
      exact scheduledMiddleComplex_slot mask j hs d.1 d.2 e (fun x => s.ofLp x) a v₀ b₀ t
        (freeSourceRows d.1 u) (fun r => hs1 r)
    rw [List.map_congr_left (fun e _ => hcast e)]
    have hcastsum : ∀ l : List ℚ, (l.map fun x => ((x : ℚ) : ℂ)).sum = ((l.sum : ℚ) : ℂ) := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        push_cast
        ring
    have hsumcast := hcastsum ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t)))
    have hmap : ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          ((scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t)) : ℚ) : ℂ)) =
        ((Finset.univ.toList : List (ScheduledMiddleEntry d.1)).map fun e =>
          scheduledMiddleTerm mask j hs d.1 d.2 e
            (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
              then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
                (Classical.choose hn).2.2 else 0)
            (scheduledFreeSlot mask j hs a (v₀, b₀, roleAddr mask j t))).map fun x => ((x : ℚ) : ℂ) := by
      rw [List.map_map]
      rfl
    rw [hmap, hsumcast]
    congr 1
    have hrows := scheduledMiddleSum_rows mask j hs d.1 d.2
      (fun n => if hn : ∃ r : Coord k (Width mask j), scheduledFreeSlot mask j hs a r = n
        then (freeSourceRows d.1 u) (Classical.choose hn).1 (Classical.choose hn).2.1
          (Classical.choose hn).2.2 else 0) a v₀ b₀ t
    rw [hrows]
    congr 1
    funext v b z
    rw [dite_eq_left ⟨⟨v, b, z⟩, rfl⟩]
    have hch : Classical.choose (⟨⟨v, b, z⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (v, b, z)) =
        (v, b, z) := by
      have hinj := scheduledFreeSlot_injective mask j hs
        (a₁ := (a, Classical.choose (⟨⟨v, b, z⟩, rfl⟩ :
          ∃ r : Coord k (Width mask j),
            scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (v, b, z))))
        (a₂ := (a, (v, b, z)))
      exact congrArg Prod.snd (hinj (Classical.choose_spec (⟨⟨v, b, z⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (v, b, z))))
    rw [hch]
  obtain ⟨_, ht1⟩ := scheduledFreeDescriptor_readback mask j hs d.1 d.2 src src a i
    (WithLp.toLp 2 (value k ∘ src i)) m u hx hm
  have htarget := ht1 (v, b', z)
  -- Unfold `freeWordExact` at the slot.  Its internal `let`s are exactly
  -- the `set` definitions above, with the targets applied at bank `src`:
  -- after `rw [freeWordExact]` the goal is
  -- `acc slot + targets(src).action i m slot = acc slot + ↑(delivery ..)`
  -- where `m` here is definitionally the `set` variable `m` (the middle
  -- function uses `fun x => s.ofLp x` for `s` in `freeWordExact`), and the
  -- readback `htarget` is stated at the same bank `src` and the same `m`.
  have hslot : freeWordExact mask j hs src i acc d
        (scheduledFreeSlot mask j hs a (v, b', z)) =
      acc (scheduledFreeSlot mask j hs a (v, b', z)) +
        (emitScheduledFreeTargets mask j hs d.1 src).action i m
          (scheduledFreeSlot mask j hs a (v, b', z)) := rfl
  rw [hslot, htarget]
  rfl

#print axioms freeWord_apply
#print axioms scheduledMiddleComplex_slot

/-! ## ℂ-linearity decompositions for the exact word actions

The rational word lemmas above require a purely rational source.  For a
general reached source the complex values split into real and imaginary
rational components (`bankRows`).  The exact actions are ℂ-linear in the
source vector (after the fixed initial accumulator is separated), so each
word action on the full complex source is the sum of its real-component
action and `I` times its imaginary-component action.  This section proves
those linearity facts directly from the `mulVec` formulas, then folds. -/

/-- A `Pass.action` is a ℂ-linear map of the input vector: it is a
composition of `walshArrayOperator`s, each of which is ℂ-linear
(`eval` uses only copies and complex scalar multiply-adds).  Hence it
commutes with `ℂ`-scalar multiplication and addition. -/
theorem walshArrayOperator_smul {ι : Type*} [Fintype ι]
    (entries : ι → WalshArrayEntry ι) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    walshArrayOperator entries (c • v) = c • walshArrayOperator entries v := by
  apply PiLp.ext
  intro r
  rw [walshArrayOperator_apply entries (c • v) r]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [walshArrayOperator_apply entries v r]
  cases entries r with
  | copy s => rfl
  | mulAdd q s a =>
    simp only [WalshArrayEntry.eval, PiLp.smul_apply, smul_eq_mul]
    ring

theorem walshArrayOperator_add {ι : Type*} [Fintype ι]
    (entries : ι → WalshArrayEntry ι) (u v : EuclideanSpace ℂ ι) :
    walshArrayOperator entries (u + v) =
      walshArrayOperator entries u + walshArrayOperator entries v := by
  apply PiLp.ext
  intro r
  rw [walshArrayOperator_apply entries (u + v) r]
  simp only [PiLp.add_apply]
  rw [walshArrayOperator_apply entries u r, walshArrayOperator_apply entries v r]
  cases entries r with
  | copy s =>
    simp only [WalshArrayEntry.eval, PiLp.add_apply]
  | mulAdd q s a =>
    simp only [WalshArrayEntry.eval, PiLp.add_apply]
    ring

/-- `Pass.action` commutes with `ℂ` scalars, by induction on the exact
interval. -/
theorem exactInterval_smul {ι : Type*} [Fintype ι]
    (plan : ℕ → ι → WalshArrayEntry ι) (c : ℂ) :
    ∀ (len : ℕ) (v : EuclideanSpace ℂ ι),
      exactInterval (fun t => walshArrayOperator (plan t)) 0 len (c • v) =
        c • exactInterval (fun t => walshArrayOperator (plan t)) 0 len v := by
  intro len
  induction len with
  | zero => intro v; simp [exactInterval]
  | succ m ih =>
    intro v
    show walshArrayOperator (plan (0 + m))
        (exactInterval (fun t => walshArrayOperator (plan t)) 0 m (c • v)) =
      c • walshArrayOperator (plan (0 + m))
        (exactInterval (fun t => walshArrayOperator (plan t)) 0 m v)
    rw [ih, walshArrayOperator_smul]

theorem exactInterval_add {ι : Type*} [Fintype ι]
    (plan : ℕ → ι → WalshArrayEntry ι) :
    ∀ (len : ℕ) (u v : EuclideanSpace ℂ ι),
      exactInterval (fun t => walshArrayOperator (plan t)) 0 len (u + v) =
        exactInterval (fun t => walshArrayOperator (plan t)) 0 len u +
          exactInterval (fun t => walshArrayOperator (plan t)) 0 len v := by
  intro len
  induction len with
  | zero => intro u v; simp [exactInterval]
  | succ m ih =>
    intro u v
    show walshArrayOperator (plan (0 + m))
        (exactInterval (fun t => walshArrayOperator (plan t)) 0 m (u + v)) =
      walshArrayOperator (plan (0 + m))
          (exactInterval (fun t => walshArrayOperator (plan t)) 0 m u) +
        walshArrayOperator (plan (0 + m))
          (exactInterval (fun t => walshArrayOperator (plan t)) 0 m v)
    rw [ih, walshArrayOperator_add]

theorem passAction_smul {I : Type} {n l : ℕ}
    (a : Pass l (x := fun _ : I => (fun _ : Fin n => (0 : Record k))))
    (i : I) (c : ℂ) (v : Vector n) :
    a.action i (c • v) = c • (a.action i v) := by
  unfold Pass.action
  exact exactInterval_smul (a.code.segment i).2 c _ v

/-- `Pass.action` is additive, by induction on the exact interval. -/
theorem passAction_add {I : Type} {n l : ℕ}
    (a : Pass l (x := fun _ : I => (fun _ : Fin n => (0 : Record k))))
    (i : I) (u v : Vector n) :
    a.action i (u + v) = a.action i u + a.action i v := by
  unfold Pass.action
  exact exactInterval_add (a.code.segment i).2 _ u v

#print axioms passAction_smul
#print axioms passAction_add

/-- `exactFold` is ℂ-linear in its source argument (with zero initial
accumulator): the row formula is a sum of scalar multiples of source
coordinates.  Hence it splits over the real/imaginary decomposition. -/
theorem exactFold_smul {n : ℕ}
    (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (c : ℂ) (x : Fin n → ℂ) (z : Fin n) :
    exactFold es (fun u => c * x u) (fun _ => 0) z =
      c * exactFold es x (fun _ => 0) z := by
  rw [exactFold_row, exactFold_row]
  simp only [zero_add]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  cases e.1 z with
  | none => simp
  | some u => simp only [Option.map_some, Option.getD_some]; ring

theorem exactFold_add {n : ℕ}
    (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (x y : Fin n → ℂ) (z : Fin n) :
    exactFold es (fun u => x u + y u) (fun _ => 0) z =
      exactFold es x (fun _ => 0) z + exactFold es y (fun _ => 0) z := by
  rw [exactFold_row, exactFold_row, exactFold_row]
  simp only [zero_add]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro e _
  cases e.1 z with
  | none => simp
  | some u => simp [mul_add]

/-- The complex middle term is ℂ-linear in its source: it is a finite sum
of rational-coefficient multiples of source coordinates. -/
theorem scheduledMiddleComplex_smul (hs : (sh mask j).level = 1)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (q : HermiteFraction) (e : ScheduledMiddleEntry f)
    (s : Fin (N mask j) → ℂ) (c : ℂ) (n : Fin (N mask j)) :
    scheduledMiddleComplex mask j hs f q e (fun u => c * s u) n =
      c * scheduledMiddleComplex mask j hs f q e s n := by
  unfold scheduledMiddleComplex
  split_ifs with hn
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · simp

theorem scheduledMiddleComplex_add (hs : (sh mask j).level = 1)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (q : HermiteFraction) (e : ScheduledMiddleEntry f)
    (s t : Fin (N mask j) → ℂ) (n : Fin (N mask j)) :
    scheduledMiddleComplex mask j hs f q e (fun u => s u + t u) n =
      scheduledMiddleComplex mask j hs f q e s n +
        scheduledMiddleComplex mask j hs f q e t n := by
  unfold scheduledMiddleComplex
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · simp

#print axioms exactFold_smul
#print axioms exactFold_add
#print axioms scheduledMiddleComplex_smul
#print axioms scheduledMiddleComplex_add

/-- Charged visit with a general complex source vector: ℂ-linearity in the
source splits the visit over the real/imaginary rational rows, each
identified by `scheduledChargedVisit_readback`.  The cast vectors agree
with `x`'s real/imaginary parts on slice `a` (the only slots the visit
reads, via `slot`), defined off-slice by the symmetric-difference
reconstruction `fun n => if ∃ r, slot a r = n then ... else 0` style below
using `slotEquiv` coordinates. -/
theorem chargedVisit_complex (hs : (sh mask j).level = 1)
    (r : ChargedAt k) (q : HermiteFraction) (d : Fin (p k + 1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Vector (N mask j)) (acc : Vector (N mask j))
    (a : Slice mask j)
    (uR uI : RationalRows k (Width mask j))
    (hR : ∀ (v : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (z : Addr (A k) (Width mask j)),
      x (scheduledFreeSlot mask j hs a (v, b', z)) =
        ((uR v b' z : ℚ) : ℂ) + Complex.I * ((uI v b' z : ℚ) : ℂ))
    (v : WalshFilmLabel k) (z : Addr (A k) (Width mask j)) :
    let common := emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)
    let mid : Fin (N mask j) → ℂ :=
      fun n => (common.action x (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) x 0))) n
    exactFold (scatterEntries mask j hs r d w b q) mid acc (slot mask j hs v b (a, z)) =
      acc (slot mask j hs v b (a, z)) +
        (((chargedQuery r q uR d v b z : ℚ) : ℂ) +
          Complex.I * ((chargedQuery r q uI d v b z : ℚ) : ℂ)) := by
  intro common mid
  -- Cast vectors: on slice-a slots they read uR/uI; off-slice arbitrary (0).
  let castVec (u : RationalRows k (Width mask j)) : Vector (N mask j) :=
    WithLp.toLp 2 fun n =>
      if hn : ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r = n then
        ((u (Classical.choose hn).1 (Classical.choose hn).2.1
          (Classical.choose hn).2.2 : ℚ) : ℂ)
      else 0
  have hcast : ∀ (u : RationalRows k (Width mask j)) (s : WalshFilmLabel k)
      (b' : Fin (walshShiftCount k)) (t : Addr (A k) (Width mask j)),
      (castVec u).ofLp (scheduledFreeSlot mask j hs a (s, b', t)) =
        ((u s b' t : ℚ) : ℂ) := by
    intro u s b' t
    show (if hn : ∃ r : Coord k (Width mask j),
        scheduledFreeSlot mask j hs a r = scheduledFreeSlot mask j hs a (s, b', t) then
      ((u (Classical.choose hn).1 (Classical.choose hn).2.1
        (Classical.choose hn).2.2 : ℚ) : ℂ) else 0) = _
    rw [dite_eq_left ⟨⟨s, b', t⟩, rfl⟩]
    have hch : Classical.choose (⟨⟨s, b', t⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r =
            scheduledFreeSlot mask j hs a (s, b', t)) = (s, b', t) := by
      have hinj := scheduledFreeSlot_injective mask j hs
        (a₁ := (a, Classical.choose (⟨⟨s, b', t⟩, rfl⟩ :
          ∃ r : Coord k (Width mask j),
            scheduledFreeSlot mask j hs a r =
              scheduledFreeSlot mask j hs a (s, b', t))))
        (a₂ := (a, (s, b', t)))
      exact congrArg Prod.snd (hinj (Classical.choose_spec (⟨⟨s, b', t⟩, rfl⟩ :
        ∃ r : Coord k (Width mask j),
          scheduledFreeSlot mask j hs a r =
            scheduledFreeSlot mask j hs a (s, b', t))))
    rw [hch]
  have hsplit : ∀ (s : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
      (t : Addr (A k) (Width mask j)),
      x (scheduledFreeSlot mask j hs a (s, b', t)) =
        (castVec uR).ofLp (scheduledFreeSlot mask j hs a (s, b', t)) +
          Complex.I * (castVec uI).ofLp (scheduledFreeSlot mask j hs a (s, b', t)) := by
    intro s b' t
    rw [hcast, hcast]
    exact hR s b' t
  -- Gather linearity on slice-a slots: exactFold reads only slots of the
  -- form slot s b (a, t); split x there.
  -- The gather at slice-a slots only reads slice-a source rows
  -- (`chargedGather_exact`), where x splits; hence it splits there.
  have hgather : ∀ (t : Addr (A k) (Width mask j)),
      (exactFold (gatherEntries mask j hs r d w b) x 0)
          (slot mask j hs w b (a, t)) =
        (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)
            (slot mask j hs w b (a, t)) +
          Complex.I * (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)
            (slot mask j hs w b (a, t)) := by
    intro t
    rw [chargedGather_exact mask j hs r d w b x a t,
      chargedGather_exact mask j hs r d w b (castVec uR) a t,
      chargedGather_exact mask j hs r d w b (castVec uI) a t]
    have hsum : ∀ (f g : WalshFilmLabel k → ℂ),
        ((endpoints r).map fun s => f s + g s).sum =
          ((endpoints r).map f).sum + ((endpoints r).map g).sum := by
      intro f g
      induction endpoints r with
      | nil => simp
      | cons s rest ih => simp [ih, add_assoc, add_comm, add_left_comm]
    have hmulsum : ∀ (c : ℂ) (f : WalshFilmLabel k → ℂ),
        ((endpoints r).map fun s => c * f s).sum =
          c * ((endpoints r).map f).sum := by
      intro c f
      induction endpoints r with
      | nil => simp
      | cons s rest ih => simp [ih, mul_add]
    rw [← hmulsum, ← hsum]
    congr 1
    apply List.map_congr_left
    intro s _
    have hfun : (fun u => x.ofLp (slot mask j hs s b (a, u))) =
        (fun u => (castVec uR).ofLp (slot mask j hs s b (a, u)) +
          Complex.I * (castVec uI).ofLp (slot mask j hs s b (a, u))) := by
      funext u
      exact hsplit s b u
    rw [hfun]
    have hpifun : (fun u => (castVec uR).ofLp (slot mask j hs s b (a, u)) +
        Complex.I * (castVec uI).ofLp (slot mask j hs s b (a, u))) =
        (fun u => (castVec uR).ofLp (slot mask j hs s b (a, u))) +
          Complex.I • (fun u => (castVec uI).ofLp (slot mask j hs s b (a, u))) := by
      funext u
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpifun, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Common action splits on the w-row via the projected matrix formula.
  have hmid : ∀ t : Addr (A k) (Width mask j),
      ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action x (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) x 0)))
          (slot mask j hs w b (a, t)) =
        ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uR)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)))
          (slot mask j hs w b (a, t)) +
          Complex.I * ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uI)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)))
          (slot mask j hs w b (a, t)) := by
    intro t
    have hproj : ∀ (y : Vector (N mask j)),
        ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action y (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) y 0)))
          (slot mask j hs w b (a, t)) =
          ((complexPlan (Width mask j)
              (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
                ((walshChargedKernelFactors (p k) r).common d)) *ᵥ
            (fun u => (exactFold (gatherEntries mask j hs r d w b) y 0)
              (slot mask j hs w b (a, u)))) t) := by
      intro y
      exact emitChargedCommon_projected mask j hs r d w b _ y _ a t
    rw [hproj, hproj, hproj]
    have hfun : (fun u => (exactFold (gatherEntries mask j hs r d w b) x 0)
        (slot mask j hs w b (a, u))) =
        (fun u => (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)
            (slot mask j hs w b (a, u))) +
          Complex.I • (fun u => (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)
            (slot mask j hs w b (a, u))) := by
      funext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hgather u
    rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Scatter: exactFold linear in its source argument, splitting over the
  -- mid decomposition on the w-row (the only row the scatter reads at
  -- slot (a,z) for the matching shift b).
  have hscatter : exactFold (scatterEntries mask j hs r d w b q) mid acc
        (slot mask j hs v b (a, z)) =
      acc (slot mask j hs v b (a, z)) +
        (((chargedQuery r q uR d v b z : ℚ) : ℂ) +
          Complex.I * ((chargedQuery r q uI d v b z : ℚ) : ℂ)) := by
    -- Both sides via chargedScatter_exact: the scatter reads only the
    -- w-row of its source, where mid splits by hmid.
    have hsc : ∀ y : Fin (N mask j) → ℂ,
        exactFold (scatterEntries mask j hs r d w b q) y acc (slot mask j hs v b (a, z)) =
          acc (slot mask j hs v b (a, z)) +
            if v ∈ chargedEndpoint r then
              ((queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q : ℚ) : ℂ) *
                ((complexPlan (Width mask j)
                    (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
                      ((walshChargedKernelFactors (p k) r).output d v)) *ᵥ
                  (fun t => y (slot mask j hs w b (a, t)))) z)
            else 0 := by
      intro y
      exact chargedScatter_exact mask j hs r d w v b q y acc a z
    rw [hsc]
    have hmidfun : (fun t => mid (slot mask j hs w b (a, t))) =
        (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uR)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)))
          (slot mask j hs w b (a, t))) +
          Complex.I • (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uI)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)))
          (slot mask j hs w b (a, t))) := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hmid t
    rw [hmidfun, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    -- Identify each component with the readback value.
    have hRread : readRows (scheduledFreeSlot mask j hs a) (castVec uR) uR := by
      intro rr
      exact hcast uR rr.1 rr.2.1 rr.2.2
    have hIread : readRows (scheduledFreeSlot mask j hs a) (castVec uI) uI := by
      intro rr
      exact hcast uI rr.1 rr.2.1 rr.2.2
    have hcompR := scheduledChargedVisit_readback mask j hs r d w b q
      (fun _ _ => 0) (fun _ _ => 0) (castVec uR) (castVec uR) acc a uR hRread v z
    have hcompI := scheduledChargedVisit_readback mask j hs r d w b q
      (fun _ _ => 0) (fun _ _ => 0) (castVec uI) (castVec uI) acc a uI hIread v z
    -- The readback's common pass is built on the gathered zero bank, while
    -- `common` above is built on the raw zero bank.  Their actions agree on
    -- the w-row (the only row the scatter reads) by
    -- `emitChargedCommon_projected`, which is independent of the bank.
    have hmidEq : ∀ (y : Vector (N mask j))
        (x₁ x₂ : Bank (I := Vector (N mask j)) mask j)
        (t : Addr (A k) (Width mask j)),
        ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b x₁).action y
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) y 0)))
            (slot mask j hs w b (a, t)) =
          ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b x₂).action y
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) y 0)))
            (slot mask j hs w b (a, t)) := by
      intro y x₁ x₂ t
      have h1 := emitChargedCommon_projected mask j (I := Vector (N mask j)) hs r d w b x₁ y
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) y 0)) a t
      have h2 := emitChargedCommon_projected mask j (I := Vector (N mask j)) hs r d w b x₂ y
        (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) y 0)) a t
      dsimp only [] at h1 h2
      exact h1.trans h2.symm
    have hcompR' : exactFold (scatterEntries mask j hs r d w b q)
          ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uR)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0))) acc
          (slot mask j hs v b (a, z)) =
        acc (slot mask j hs v b (a, z)) + ((chargedQuery r q uR d v b z : ℚ) : ℂ) := by
      have h := hcompR
      dsimp only [] at h
      rw [hsc] at h ⊢
      have hfun : (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b
            (chargedGather mask j hs r d w b ∘ (fun _ _ => 0))).action (castVec uR)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)))
            (slot mask j hs w b (a, t))) =
          (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uR)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)))
            (slot mask j hs w b (a, t))) := by
        funext t
        exact hmidEq (castVec uR) _ _ t
      rw [hfun] at h
      exact h
    have hcompI' : exactFold (scatterEntries mask j hs r d w b q)
          ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uI)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0))) acc
          (slot mask j hs v b (a, z)) =
        acc (slot mask j hs v b (a, z)) + ((chargedQuery r q uI d v b z : ℚ) : ℂ) := by
      have h := hcompI
      dsimp only [] at h
      rw [hsc] at h ⊢
      have hfun : (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b
            (chargedGather mask j hs r d w b ∘ (fun _ _ => 0))).action (castVec uI)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)))
            (slot mask j hs w b (a, t))) =
          (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uI)
            (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)))
            (slot mask j hs w b (a, t))) := by
        funext t
        exact hmidEq (castVec uI) _ _ t
      rw [hfun] at h
      exact h
    rw [hsc] at hcompR' hcompI'
    by_cases hv : v ∈ chargedEndpoint r
    · rw [if_pos hv] at hcompR' hcompI' ⊢
      have eR : ((queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q : ℚ) : ℂ) *
          ((complexPlan (Width mask j)
              (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
                ((walshChargedKernelFactors (p k) r).output d v)) *ᵥ
            (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uR)
              (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uR) 0)))
                (slot mask j hs w b (a, t)))) z) =
          ((chargedQuery r q uR d v b z : ℚ) : ℂ) := by
        have := congrArg (fun s => s - acc (slot mask j hs v b (a, z))) hcompR'
        simpa using this
      have eI : ((queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q : ℚ) : ℂ) *
          ((complexPlan (Width mask j)
              (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
                ((walshChargedKernelFactors (p k) r).output d v)) *ᵥ
            (fun t => ((emitChargedCommon mask j (I := Vector (N mask j)) hs w b (fun _ _ => 0)).action (castVec uI)
              (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) (castVec uI) 0)))
                (slot mask j hs w b (a, t)))) z) =
          ((chargedQuery r q uI d v b z : ℚ) : ℂ) := by
        have := congrArg (fun s => s - acc (slot mask j hs v b (a, z))) hcompI'
        simpa using this
      rw [mul_add, eR]
      linear_combination Complex.I * eI
    · rw [if_neg hv] at hcompR' hcompI' ⊢
      have eR : ((chargedQuery r q uR d v b z : ℚ) : ℂ) = 0 := by
        have := congrArg (fun s => s - acc (slot mask j hs v b (a, z))) hcompR'
        simpa using this.symm
      have eI : ((chargedQuery r q uI d v b z : ℚ) : ℂ) = 0 := by
        have := congrArg (fun s => s - acc (slot mask j hs v b (a, z))) hcompI'
        simpa using this.symm
      rw [eR, eI]
      simp
  exact hscatter

#print axioms chargedVisit_complex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
