/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledForwardError
import AdaptiveWalshSpectralConvert
import AdaptiveWalshSpectralOrdinal
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeChild

/-! # The ordinal identity of one ideal axis at an arbitrary positive shape

`AdaptiveWalshSpectralOrdinal` closed the ordinal/frequency seam only at the
smallest packet shape `shapeOne` (level one, one lane, no spectators).  This
file proves the same kind of identity for an **arbitrary** shape, one axis at a
time, so that the axis chain can be composed rather than re-analysed at each
leaf.

## What is proved

Every physical nonterminal node reads its lane at the ordinals `rowPos a s g z t`
(prefix group `g`, trailing spectator `t`, active address `z`); the pinned
layouter decodes exactly those ordinals back to `z` (`walshAxis_decode`, the
upstream `coord_rowPos`).  For an actual child axis `b : Fin (a+1)` of a shape
`s` we prove, with the **spectators parked** (`g` and `t` fixed and literally
unchanged on both sides):

* `idealRow_axis`: the ideal row of the descended child
  `idealRow (a+1) (descend (a+1) W b s) v` at the parent's ordinal is the finite
  sum over the parent's active address space `NodeAddress a s` of an explicit
  rational coefficient times `v` at the *same* spectator offsets.
* `walshAxisCoeff`, with its four faces:
  - `walshAxisCoeff_eq_flatWalsh`: the coefficient is the pinned flat kernel
    `BoxFin.flatWalsh (laneBits a h b)` in `rank` coordinates (upstream
    `FlatWalshKernel.packed_child_entry`, i.e. `packed_entry` restricted to the
    axis's lane of `slots`);
  - `walshAxisCoeff_of_agree`: when the two addresses agree off the axis, it is
    exactly the paired factor `∏ t, pairEntry (z t b) (u t b)` of the axis'
    letters — this is the "explicit coefficient" of the axis;
  - `walshAxisCoeff_eq_zero`: it vanishes as soon as any other letter differs,
    so the axis changes *only* its own paired letters and leaves every other
    address coordinate fixed;
  - `walshAxisCoeff_self` / `_self_norm` / `_comm`: the diagonal is the axis'
    own sign product of magnitude exactly `2 ^ (-h)`, and the coefficient is
    symmetric in its two addresses.
* `idealChain_axis_step`: the composition step for the lane's own
  `AdaptiveWalshScaledForwardError.idealChain` — one axis of a nonempty axis
  list is exactly the above sum with `idealChain` of the rest inside.  Because
  the statement holds for an arbitrary row `v`, substituting
  `v := idealChain s rest v` composes; `idealChain_two_axis` records two steps
  explicitly.
* `walshAxisChain` / `idealChain_axis_matrix`: **the tensor identity of a whole
  axis list at one shape.**  Every axis of a chain is a sibling of the others at
  the same parent shape, so the chain is the ordered product of the per-axis
  coefficients in the parent's address space.  `walshAxisChain` is that product
  entry (`[]` is the identity, `b :: rest` sums the intermediate address), and
  `idealChain_axis_matrix` states `idealChain s axs v` at a parent ordinal as
  `∑ w, walshAxisChain axs z w * v (rowPos a s g w t)` for *any* axis list.
  `walshAxisChain_one` shows the one-axis base case of that product is the
  packet's own frequency matrix (`walshAxisMatrix`-free: `walshAxisChain 0 h [0]
  = walshMatrix 1 h`).
* `idealChain_axis_chart`: the same at an **arbitrary stored lane ordinal**
  via the pinned `chart` decomposition (hypotheses `0 < s.level` and
  `W ^ s.level ∣ s.pref` are exactly `chart`'s).
* `idealChain_oneAxis_ordinal`: for a single axis (`a = 0`) the coefficient is
  the packet's own frequency matrix `walshMatrix 1 h z u`, at **any** shape of
  positive level and any `W`.  This generalises
  `AdaptiveWalshSpectralOrdinal.idealChain_ordinal` from `shapeOne` to arbitrary
  level, with no hypotheses at all.
* Extents and spectators: `rowPos_group_block` (the prefix group is unchanged),
  `rowPos_suffix_fixed` (the trailing spectator is unchanged),
  `rowPos_lt_count` (the ordinals stay inside the parent's count),
  `axisExtent` (the child covers exactly one parent lane, upstream
  `child_count`), `descend_width`/`descend_level` (the record width is
  preserved; the level strictly drops).

## Exact hypotheses (reported, not assumed away)

* `idealRow_axis`, `idealChain_axis_step`, `idealChain_two_axis`,
  `idealChain_axis_matrix`, `walshAxisChain_one`, `walshAxisCoeff_one`,
  `idealChain_oneAxis_ordinal`, `walshAxis_decode`, `rowPos_group_block`,
  `rowPos_suffix_fixed`, `descend_width`, `descend_level`: **no hypotheses** on
  `W`, the level or divisibility.  `descend`, `idealRow` and `rowPos` are total;
  the identity is geometric, not arithmetic.
* `idealChain_axis_chart` needs `0 < s.level` and `W ^ s.level ∣ s.pref`, which
  are exactly the hypotheses of the pinned `chart` (its `Fin (count _ _)`
  indexing collapses the lanes only under divisibility).
* `rowPos_lt_count` needs `0 < s.level` (to identify `inner` with the axis
  block, upstream `inner_eq`) and `g < groups W s`.
* `axisExtent` needs `0 < s.level` (upstream `child_count`).

## What is not claimed

* The tensor identity is flattened over the *axis list* at one fixed shape
  (`idealChain_axis_matrix`: the whole chain is the ordered product of the
  per-axis coefficients in the parent's address space, `walshAxisChain`), but
  **not** over the *level* recursion: the `run` recursion inside one axis
  descends to child shapes whose address width `h` drops by one per level, and
  flattening those needs the `pack`/`window` matrix algebra at every level.
* No physical error, no phone/TA envelope, no readiness, no repair accuracy, no
  margin.  This is an identity about the *ideal* row and the pinned layout.
* No spectral bank is assumed: `walshAxisCoeff` is a product of the pinned
  `KernelPass.childEntry` factors, and every identification is proved against
  `packed_child_entry`.  There is no positional shift-bank read here.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open scoped BigOperators

variable {a W : ℕ}

/-! ## 1. The explicit coefficient of one axis -/

/-- **The explicit rational coefficient of one ideal child axis.**  A child
changes the letter `b` of every paired column, so its coefficient between two
active addresses is the product of the pinned `childEntry` factors of those
letters. -/
def walshAxisCoeff (a h : ℕ) (b : Fin (a+1)) (z u : Addr (a+1) h) : ℚ :=
  ∏ t : Fin h, childEntry b (z t) (u t)

/-- The coefficient is the pinned flat kernel on the axis' lane of the packed
ordinal (`packed_entry` seen through the `slots` of one lane). -/
theorem walshAxisCoeff_eq_flatWalsh (a h : ℕ) (b : Fin (a+1)) (z u : Addr (a+1) h) :
    ((walshAxisCoeff a h b z u : ℚ) : ℂ) =
      BoxFin.flatWalsh (FlatWalshKernel.laneBits a h b)
        (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) := by
  rw [walshAxisCoeff, Rat.cast_prod]
  exact FlatWalshKernel.packed_child_entry b z u

/-- **Off the axis the coefficient vanishes.**  If the two addresses differ in
any letter other than the axis', the child reads nothing: the axis leaves every
other address coordinate fixed. -/
theorem walshAxisCoeff_eq_zero {a h : ℕ} {b : Fin (a+1)} {z u : Addr (a+1) h}
    (t : Fin h) (l : Fin (a+1)) (hl : l ≠ b) (hne : u t l ≠ z t l) :
    walshAxisCoeff a h b z u = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [childEntry, ite_eq_right]
  intro hc
  exact hne (hc l hl)

/-- **On the axis the coefficient is the paired factor of the axis' letters.**
If the two addresses agree off the axis, the child coefficient is exactly the
two-bit factor of the letter the axis transforms, in every column. -/
theorem walshAxisCoeff_of_agree {a h : ℕ} (b : Fin (a+1)) {z u : Addr (a+1) h}
    (hag : ∀ t l, l ≠ b → u t l = z t l) :
    walshAxisCoeff a h b z u = ∏ t, pairEntry (z t b) (u t b) := by
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [childEntry, ite_eq_left (fun l hl => hag t l hl)]

/-- The diagonal coefficient is the axis' own sign product. -/
theorem walshAxisCoeff_self (a h : ℕ) (b : Fin (a+1)) (z : Addr (a+1) h) :
    walshAxisCoeff a h b z z = ∏ t, pairEntry (z t b) (z t b) :=
  walshAxisCoeff_of_agree b fun _ _ _ => rfl

/-- The diagonal coefficient has magnitude exactly `2 ^ (-h)`: the axis
normalization is the `h`-fold product of the pinned `1/2` factor. -/
theorem walshAxisCoeff_self_norm (a h : ℕ) (b : Fin (a+1)) (z : Addr (a+1) h) :
    ‖((walshAxisCoeff a h b z z : ℚ) : ℂ)‖ = (1 / 2 : ℝ) ^ h := by
  have hpair : ∀ x y : Fin 2 → ZMod 2, ‖((pairEntry x y : ℚ) : ℂ)‖ = 1 / 2 := by
    intro x y
    unfold KernelPass.pairEntry
    split <;> norm_num
  rw [walshAxisCoeff_self, Rat.cast_prod, norm_prod]
  simp only [hpair]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The axis coefficient is symmetric in its two addresses. -/
theorem walshAxisCoeff_comm (a h : ℕ) (b : Fin (a+1)) (z u : Addr (a+1) h) :
    walshAxisCoeff a h b z u = walshAxisCoeff a h b u z := by
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [childEntry, childEntry]
  by_cases hc : ∀ l ≠ b, u t l = z t l
  · rw [ite_eq_left hc, ite_eq_left (fun l hl => (hc l hl).symm), pairEntry_comm]
  · rw [ite_eq_right hc, ite_eq_right (fun hh => hc fun l hl => (hh l hl).symm)]

/-! ## 2. The one-axis ordinal identity, spectators parked -/

/-- **One ideal child axis at a stored ordinal.**  At the parent's ordinal
`rowPos a s g z t` the descended child's ideal row is the explicit-coefficient
sum over the parent's whole active address space, at the *same* prefix group `g`
and the *same* trailing spectator `t`.  No hypothesis on `W`, the level, or the
shape's divisibility. -/
theorem idealRow_axis (s : Shape) (b : Fin (a+1)) (g : ℕ) (t : Fin s.suff)
    (z : NodeAddress a s) (v : IdealRow) :
    FlatWalshNode.idealRow (a+1) (PhysicalWalshNode.descend (a+1) W b s) v
        (rowPos a s g z t) =
      ∑ u : NodeAddress a s,
        ((walshAxisCoeff a ((a+1)^(s.level-1)) b z u : ℚ) : ℂ) * v (rowPos a s g u t) := by
  rw [FlatWalshNode.idealRow_descend]
  exact Finset.sum_congr rfl fun u _ => by rw [walshAxisCoeff_eq_flatWalsh]

/-- **The composition step of the ideal axis chain.**  One axis of a nonempty
axis list acts by the explicit coefficient and leaves the rest of the chain
evaluated at the permuted, spectator-preserving ordinals.  Because `v` is
arbitrary, substituting `v := idealChain s rest v` iterates the step. -/
theorem idealChain_axis_step (s : Shape) (b : Fin (a+1)) (rest : List (Fin (a+1)))
    (v : IdealRow) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (b :: rest) v (rowPos a s g z t) =
      ∑ u : NodeAddress a s,
        ((walshAxisCoeff a ((a+1)^(s.level-1)) b z u : ℚ) : ℂ) *
          idealChain (a := a) (W := W) s rest v (rowPos a s g u t) := by
  rw [idealChain_cons]
  exact idealRow_axis s b g t z (idealChain (a := a) (W := W) s rest v)

/-- Two composed axes, recorded explicitly: the intermediate address `u` is
summed with the same parked spectators. -/
theorem idealChain_two_axis (s : Shape) (b c : Fin (a+1)) (v : IdealRow) (g : ℕ)
    (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s [b, c] v (rowPos a s g z t) =
      ∑ u : NodeAddress a s,
        ((walshAxisCoeff a ((a+1)^(s.level-1)) b z u : ℚ) : ℂ) *
          ∑ w : NodeAddress a s,
            ((walshAxisCoeff a ((a+1)^(s.level-1)) c u w : ℚ) : ℂ) *
              v (rowPos a s g w t) := by
  rw [idealChain_axis_step]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [idealChain_axis_step]
  simp only [idealChain_nil]

/-- The same identity at an arbitrary stored lane ordinal, through the pinned
`chart` decomposition of the lane.  The hypotheses are exactly `chart`'s: the
level is positive and the prefix is divisible by `W ^ level`. -/
theorem idealChain_axis_chart (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (b : Fin (a+1)) (rest : List (Fin (a+1))) (v : IdealRow)
    (g : Fin (PhysicalWalshNode.groups W s)) (lane : Fin W) (t : Fin s.suff)
    (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (b :: rest) v
        ((chart a W s hl hd).symm ((g, lane, t), z)) =
      ∑ u : NodeAddress a s,
        ((walshAxisCoeff a ((a+1)^(s.level-1)) b z u : ℚ) : ℂ) *
          idealChain (a := a) (W := W) s rest v
            ((chart a W s hl hd).symm ((g, lane, t), u)) := by
  have hsub : ∀ w : NodeAddress a s,
      (((chart a W s hl hd).symm ((g, lane, t), w) : Fin (PhysicalWalshNode.count (a+1) s)) : ℕ)
        = rowPos a s (g.val*W + lane.val) w t :=
    fun w => chart_symm_val a W s hl hd g lane t w
  simp only [hsub]
  exact idealChain_axis_step s b rest v (g.val*W + lane.val) t z

/-! ## 2b. The whole axis list as one coefficient in the parent's address space -/

/-- **The chain coefficient of a whole axis list at one shape.**  Entry `z u` of
the ordered product of the per-axis coefficient matrices: axis by axis, sum over
the intermediate address.  (`walshAxisChain [b] = walshAxisCoeff b`,
`walshAxisChain (b :: rest) z u = ∑ m, walshAxisCoeff b z m * walshAxisChain rest m u`.) -/
noncomputable def walshAxisChain (a h : ℕ) :
    List (Fin (a+1)) → Addr (a+1) h → Addr (a+1) h → ℚ
  | [], z, u => if z = u then 1 else 0
  | b :: rest, z, u => ∑ m, walshAxisCoeff a h b z m * walshAxisChain a h rest m u

/-- The chain coefficient is the identity matrix on the empty axis list. -/
theorem walshAxisChain_nil (a h : ℕ) (z u : Addr (a+1) h) :
    walshAxisChain a h [] z u = if z = u then 1 else 0 := rfl

/-- One axis multiplies its own coefficient on the left. -/
theorem walshAxisChain_cons (a h : ℕ) (b : Fin (a+1)) (rest : List (Fin (a+1)))
    (z u : Addr (a+1) h) :
    walshAxisChain a h (b :: rest) z u =
      ∑ m, walshAxisCoeff a h b z m * walshAxisChain a h rest m u := rfl

/-- For a single axis the axis coefficient is an entry of the packet's own
frequency matrix: `walshAxisCoeff 0 h 0 = walshMatrix 1 h`. -/
theorem walshAxisCoeff_one (h : ℕ) (z u : Addr 1 h) :
    walshAxisCoeff 0 h (0 : Fin 1) z u = walshMatrix 1 h z u := by
  rw [walshMatrix_eq_prod, walshAxisCoeff]
  simp only [Fin.prod_univ_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [childEntry, ite_eq_left]
  intro l hl
  exact absurd (Fin.ext (by have := l.isLt; omega)) hl

/-- For a single axis the chain coefficient is an entry of the packet's own
frequency matrix: `walshAxisChain 0 h [0] = walshMatrix 1 h`. -/
theorem walshAxisChain_one (h : ℕ) (z u : Addr 1 h) :
    walshAxisChain 0 h [0] z u = walshMatrix 1 h z u := by
  have hsingle : walshAxisChain 0 h [0] z u = walshAxisCoeff 0 h 0 z u := by
    rw [walshAxisChain_cons]
    trans walshAxisCoeff 0 h 0 z u * walshAxisChain 0 h [] u u
    · refine Finset.sum_eq_single (s := (Finset.univ : Finset (Addr 1 h)))
        (f := fun m : Addr 1 h => walshAxisCoeff 0 h 0 z m * walshAxisChain 0 h [] m u) u ?_ ?_
      · intro m _ hm
        rw [walshAxisChain_nil, ite_eq_right hm, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ u) hmem
    · rw [walshAxisChain_nil, ite_eq_left rfl, mul_one]
  rw [hsingle, walshAxisCoeff_one]

/-- Collapsing one axis into the rest of the chain: the nested sums are the
matrix product in the parent's address space. -/
private theorem axisSum_collapse {ι : Type*} [Fintype ι]
    (B M : ι → ι → ℚ) (c : ι → ℂ) (z : ι) :
    (∑ u, ((B z u : ℚ) : ℂ) * ∑ w, ((M u w : ℚ) : ℂ) * c w) =
      ∑ w, ((∑ u, B z u * M u w : ℚ) : ℂ) * c w := by
  have lhs : (∑ u, ((B z u : ℚ) : ℂ) * ∑ w, ((M u w : ℚ) : ℂ) * c w)
      = ∑ u, ∑ w, ((B z u * M u w : ℚ) : ℂ) * c w := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Rat.cast_mul]
    ring
  rw [lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Rat.cast_sum, Finset.sum_mul]

/-- **The tensor identity of the full axis chain at one shape.**  The ideal chain
over *any* axis list, read at a stored ordinal of the parent, is the chain
coefficient `walshAxisChain` applied to the row: one explicit coefficient per
axis, spectators parked, and all other address coordinates summed as the axis
product dictates. -/
theorem idealChain_axis_matrix (s : Shape) (axs : List (Fin (a+1))) (v : IdealRow) (g : ℕ)
    (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s axs v (rowPos a s g z t) =
      ∑ w : NodeAddress a s,
        ((walshAxisChain a ((a+1)^(s.level-1)) axs z w : ℚ) : ℂ) * v (rowPos a s g w t) := by
  induction axs generalizing v g t z with
  | nil =>
    rw [idealChain_nil]
    symm
    refine (Finset.sum_eq_single (s := (Finset.univ : Finset (NodeAddress a s)))
      (f := fun w : NodeAddress a s =>
        ((walshAxisChain a ((a+1)^(s.level-1)) [] z w : ℚ) : ℂ) * v (rowPos a s g w t)) z ?_ ?_).trans ?_
    · intro w _ hw
      rw [walshAxisChain_nil, ite_eq_right (Ne.symm hw), Rat.cast_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ z) hmem
    · rw [walshAxisChain_nil, ite_eq_left rfl, Rat.cast_one, one_mul]
  | cons b rest ih =>
    rw [idealChain_axis_step]
    trans ∑ u : NodeAddress a s,
        ((walshAxisCoeff a ((a+1)^(s.level-1)) b z u : ℚ) : ℂ) *
          ∑ w : NodeAddress a s,
            ((walshAxisChain a ((a+1)^(s.level-1)) rest u w : ℚ) : ℂ) * v (rowPos a s g w t)
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      exact ih v g t u
    · exact axisSum_collapse (fun z u => walshAxisCoeff a ((a+1)^(s.level-1)) b z u)
        (fun u w => walshAxisChain a ((a+1)^(s.level-1)) rest u w)
        (fun w => v (rowPos a s g w t)) z

/-! ## 3. The decoded frequency and the parked spectators -/

/-- **The decoded frequency of a stored ordinal.**  The pinned layouter's own
decode of the ordinal `rowPos a s g u t` is the active address `u`: the axis
transform is frequency-local, indexed by the address, not by a position. -/
theorem walshAxis_decode (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    (PhysicalWalshNode.coords a W).coord s (rowPos a s g u t) = u :=
  coord_rowPos a W s g u t

/-- The trailing spectator of a stored ordinal is unchanged by the axis. -/
theorem rowPos_suffix_fixed (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t % s.suff = t.val :=
  (rowPos_suffix a s g u t).1

/-- The prefix group of a stored ordinal is unchanged by the axis: dividing the
ordinal by one full axis block `axisSize * suff` returns `g`. -/
theorem rowPos_group_block (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t / (axisSize a s * s.suff) = g := by
  have hA : 0 < axisSize a s := by unfold axisSize; exact pow_pos (by norm_num) _
  have hs : 0 < s.suff := s.suff_pos
  have hr : (KernelScaleLayout.rank u).val < axisSize a s := (KernelScaleLayout.rank u).isLt
  have ht : t.val < s.suff := t.isLt
  have hrest : (KernelScaleLayout.rank u).val*s.suff + t.val < axisSize a s*s.suff := by
    calc (KernelScaleLayout.rank u).val*s.suff + t.val
        < (KernelScaleLayout.rank u).val*s.suff + s.suff := by omega
      _ = ((KernelScaleLayout.rank u).val + 1)*s.suff := by ring
      _ ≤ axisSize a s*s.suff := Nat.mul_le_mul_right _ hr
  show ((g*axisSize a s + (KernelScaleLayout.rank u).val)*s.suff + t.val) /
      (axisSize a s * s.suff) = g
  rw [show (g*axisSize a s + (KernelScaleLayout.rank u).val)*s.suff + t.val
      = g*(axisSize a s*s.suff) + ((KernelScaleLayout.rank u).val*s.suff + t.val) by ring,
    Nat.mul_comm g (axisSize a s * s.suff),
    Nat.mul_add_div (Nat.mul_pos hA hs), Nat.div_eq_of_lt hrest, Nat.add_zero]

/-- The ordinals a lane actually reads stay inside the parent's record count. -/
theorem rowPos_lt_count (s : Shape) (hl : 0 < s.level) (g : ℕ) (u : NodeAddress a s)
    (t : Fin s.suff) (hg : g < PhysicalWalshNode.groups W s) :
    rowPos a s g u t < PhysicalWalshNode.count (a+1) s := by
  have hstep : rowPos a s g u t < (g+1) * PhysicalWalshNode.inner (a+1) s := by
    have hloc := rowPos_local_lt a s hl u t
    rw [rowPos_block a s hl g, Nat.add_mul, Nat.one_mul]
    omega
  have hpref : PhysicalWalshNode.groups W s ≤ s.pref := by
    rw [PhysicalWalshNode.groups]
    exact Nat.max_le.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp s.pref_pos), Nat.div_le_self _ _⟩
  refine lt_of_lt_of_le hstep ?_
  rw [PhysicalWalshNode.count]
  exact Nat.mul_le_mul (by omega) le_rfl

/-- **The child of one axis covers exactly one parent lane.**  Its record count
is the parent's lane count (upstream `child_count`), so an axis step neither
loses nor invents records. -/
theorem axisExtent (s : Shape) (hl : 0 < s.level) (b : Fin (a+1)) :
    PhysicalWalshNode.count (a+1) (PhysicalWalshNode.descend (a+1) W b s) =
      laneCount a W s :=
  PhysicalWalshNode.child_count s b hl

/-- The child keeps the parent's record width: the packet ABI is unchanged by a
descend. -/
theorem descend_width (s : Shape) (b : Fin (a+1)) :
    (PhysicalWalshNode.descend (a+1) W b s).w = s.w := rfl

/-- The child's level is exactly one below the parent's. -/
theorem descend_level (s : Shape) (b : Fin (a+1)) :
    (PhysicalWalshNode.descend (a+1) W b s).level = s.level - 1 := rfl

/-! ## 4. The single-axis frequency matrix at any positive level -/


/-- **The one-axis ordinal identity at arbitrary level.**  With a single axis
(`a = 0`, so the layout's active field is `Addr 1 (1 ^ (level - 1))`) the ideal
chain acts by the packet's own frequency matrix `walshMatrix` between the two
addresses, at the same parked prefix group and trailing spectator.  This
generalises the `shapeOne` identity of `AdaptiveWalshSpectralOrdinal` to any
shape of positive level and any `W`. -/
theorem idealChain_oneAxis_ordinal (s : Shape) (v : IdealRow) (g : ℕ) (t : Fin s.suff)
    (z : NodeAddress 0 s) :
    idealChain (a := 0) (W := W) s [0] v (rowPos 0 s g z t) =
      ∑ u : NodeAddress 0 s,
        ((walshMatrix 1 ((0+1)^(s.level-1)) z u : ℚ) : ℂ) * v (rowPos 0 s g u t) := by
  rw [idealChain_axis_step]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [walshAxisCoeff_one, idealChain_nil]

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshAxisCoeff_eq_flatWalsh
#print axioms AdaptiveTape.walshAxisCoeff_eq_zero
#print axioms AdaptiveTape.walshAxisCoeff_of_agree
#print axioms AdaptiveTape.walshAxisCoeff_self
#print axioms AdaptiveTape.walshAxisCoeff_self_norm
#print axioms AdaptiveTape.walshAxisCoeff_comm
#print axioms AdaptiveTape.idealRow_axis
#print axioms AdaptiveTape.idealChain_axis_step
#print axioms AdaptiveTape.idealChain_two_axis
#print axioms AdaptiveTape.idealChain_axis_chart
#print axioms AdaptiveTape.walshAxisChain_one
#print axioms AdaptiveTape.idealChain_axis_matrix
#print axioms AdaptiveTape.walshAxis_decode
#print axioms AdaptiveTape.rowPos_suffix_fixed
#print axioms AdaptiveTape.rowPos_group_block
#print axioms AdaptiveTape.rowPos_lt_count
#print axioms AdaptiveTape.axisExtent
#print axioms AdaptiveTape.descend_width
#print axioms AdaptiveTape.descend_level
#print axioms AdaptiveTape.walshAxisCoeff_one
#print axioms AdaptiveTape.idealChain_oneAxis_ordinal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
