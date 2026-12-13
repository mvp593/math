/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSpeed
import AdaptiveNativeAstraFourierPlan
import AdaptiveNativeAstraChartSweep
import AdaptiveNativeMakeRun
import AdaptiveNativeStrokeBlocks

/-! Stroke allowance for the actual physical plan of a `Ready` clock,
uniformly in cutoff, growth parameter, packet and data (chapters 03–04).

For packet `i` of `H : Ready cutoff parameter` write
`j = Jb H i = H.clock.radices.job i` (the actual Wing job), `m = m j`,
`R = (physicalPlan H i).B.R = rows m`.

1. `mintWidth_dom`: `Dom R (fun i => 2 * mintWidth (m (Jb H i)) + 1)`,
   degree 1 constant 11, since `mintWidth m ≤ clog 2 m + 4 ≤ R + 4`
   and `R ≥ 2`.

2. `pt_cost`: `Cost R (destBits H.clock).length (fun i => P * T)` for the
   actual Wing `P = pre * J`, `T = tail * w` of
   `AdaptiveNativeAstraChart.Slab.Wing` (`Wing.P`, `Wing.T`).
   `Wing.Group.Slice.spanPT` gives `P * T = M = cells * w`, and
   `cells = pre * (J * tail) ≤ cols * (pre * (J * tail)) = live`
   (as `1 ≤ cols`), so
   `P * T ≤ live * w = (bits (strideLabels j)).length
        = (destBits H.clock i).length`
   where the last equality is `bits_retarget_length` through
   `changed = retarget ∘ job` and `Layout.length`.  `Cost.vol` finishes.

3. Generic `converts`: if `Dom R₁ R₀` and `N₀ ≤ N₁` pointwise, any
   `Fast R₀ N₀ x y` is a `Fast R₁ N₁ x y` (`BoundedTask.bound`).
   Specialisations `toFast_width`, `toFast_pt`, `toFast_both` convert
   at the two granularities to `Fast R (destBits H.clock).length`.

No parameter is fixed; the batch structure `B` is never unfolded. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeAllowance
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier
open NativeAstraChart NativeAstraChart.Layout NativeGood InterchangeFrameExec
open NativeAstraChart.Slab.Wing NativeLabelWire NativeLiveFragment NativeLabelControls NativeStrideGather
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

/-! ## Generic conversion of `Fast` between two granularities -/

variable {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y}
  {R₀ R₁ N₀ N₁ : I → ℕ}

theorem converts (hR : Dom R₁ R₀) (hN : ∀ i, N₀ i ≤ N₁ i) :
    Fast R₀ N₀ x y → Fast R₁ N₁ x y := by
  intro h
  obtain ⟨e₀, hb⟩ := h
  obtain ⟨kR, CR, hCR⟩ := hR
  have key : ∀ i, bill R₀ N₀ e₀ i ≤ (CR + 1) ^ e₀ * bill R₁ N₁ (kR * e₀) i := by
    intro i
    have hX : 1 ≤ (R₁ i + 1) ^ kR := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hR1 : R₀ i + 1 ≤ (CR + 1) * (R₁ i + 1) ^ kR := by
      calc R₀ i + 1 ≤ CR * (R₁ i + 1) ^ kR + 1 := Nat.add_le_add_right (hCR i) 1
      _ ≤ CR * (R₁ i + 1) ^ kR + (R₁ i + 1) ^ kR := Nat.add_le_add_left hX _
      _ = (CR + 1) * (R₁ i + 1) ^ kR := by ring
    have hpow : (R₀ i + 1) ^ e₀ ≤ (CR + 1) ^ e₀ * (R₁ i + 1) ^ (kR * e₀) := by
      calc (R₀ i + 1) ^ e₀ ≤ ((CR + 1) * (R₁ i + 1) ^ kR) ^ e₀ :=
            Nat.pow_le_pow_left hR1 e₀
      _ = (CR + 1) ^ e₀ * ((R₁ i + 1) ^ kR) ^ e₀ := mul_pow _ _ _
      _ = (CR + 1) ^ e₀ * (R₁ i + 1) ^ (kR * e₀) := by rw [← pow_mul]
    unfold bill
    calc (N₀ i + 1) * (R₀ i + 1) ^ e₀
        ≤ (N₁ i + 1) * ((CR + 1) ^ e₀ * (R₁ i + 1) ^ (kR * e₀)) :=
          Nat.mul_le_mul (Nat.succ_le_succ (hN i)) hpow
    _ = (CR + 1) ^ e₀ * ((N₁ i + 1) * (R₁ i + 1) ^ (kR * e₀)) := by ring
  refine ⟨kR * e₀, hb.bound ((CR + 1) ^ e₀ + 1) ((CR + 1) ^ e₀ + 1) ?_ ?_⟩ <;>
    · intro i
      have := key i
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega

/-! ## The actual physical allowance -/

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

/-- The physical job of packet `i`. -/
abbrev Jb (i : WidePacket cutoff) := H.clock.radices.job i

/-- Its record scale `R = (physicalPlan H i).B.R`, definitionally `rows m`
(`Batch.R`); used only through `rows_ge_two`/`clog_le`, never unfolded
into the batch. -/
abbrev RR (i : WidePacket cutoff) := (physicalPlan H i).B.R

/-- Its label volume: the plan size identity target. -/
abbrev NN (i : WidePacket cutoff) := (destBits H.clock i).length

/-- Actual Wing `P` at the job: `pre * J`. -/
abbrev PP (i : WidePacket cutoff) := Slab.Wing.P (Jb H i)

/-- Actual Wing `T` at the job: `tail * w`. -/
abbrev TT (i : WidePacket cutoff) := Slab.Wing.T (Jb H i)

theorem jobArity (i : WidePacket cutoff) : 2 ≤ m (Jb H i) := physicalArity H i

theorem RR_eq_rows (i : WidePacket cutoff) : RR H i = rows (m (Jb H i)) := rfl

theorem two_le_RR (i : WidePacket cutoff) : 2 ≤ RR H i := by
  rw [RR_eq_rows]
  exact NativeGood.rows_ge_two (jobArity H i)

theorem one_le_RR (i : WidePacket cutoff) : 1 ≤ RR H i := by
  have h := two_le_RR H i; omega

/-- `mintWidth m ≤ clog 2 m + 4` for `m ≥ 2`, since `m + 2 ≤ 2 ^ (clog 2 m + 2)`. -/
theorem mintWidth_le (i : WidePacket cutoff) :
    mintWidth (m (Jb H i)) ≤ Nat.clog 2 (m (Jb H i)) + 4 := by
  have hm := jobArity H i
  have hd : 1 ≤ Nat.clog 2 (m (Jb H i)) := Nat.clog_pos (by decide) (by omega)
  have h1 : m (Jb H i) ≤ 2 ^ Nat.clog 2 (m (Jb H i)) := Nat.le_pow_clog (by decide) _
  have h3 : (2:ℕ) * 2 ^ Nat.clog 2 (m (Jb H i)) ≤ 2 ^ (Nat.clog 2 (m (Jb H i)) + 2) := by
    rw [pow_add]
    calc 2 * 2 ^ Nat.clog 2 (m (Jb H i))
        = 2 ^ Nat.clog 2 (m (Jb H i)) * 2 := by ring
    _ ≤ 2 ^ Nat.clog 2 (m (Jb H i)) * 2 ^ 2 := Nat.mul_le_mul_left _ (by norm_num)
  have hle : m (Jb H i) + 2 ≤ 2 ^ (Nat.clog 2 (m (Jb H i)) + 2) := by omega
  have hc : Nat.clog 2 (m (Jb H i) + 2) ≤ Nat.clog 2 (m (Jb H i)) + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
  unfold mintWidth; omega

/-- `clog 2 m ≤ rows m` for `m ≥ 2`, since `d ≤ d * (6d) ≤ 2^(d * 6d)`. -/
theorem clog_le_RR (i : WidePacket cutoff) :
    Nat.clog 2 (m (Jb H i)) ≤ RR H i := by
  have hd : 1 ≤ Nat.clog 2 (m (Jb H i)) :=
    Nat.clog_pos (by decide) (by have := jobArity H i; omega)
  rw [RR_eq_rows]
  show Nat.clog 2 (m (Jb H i)) ≤ 2 ^ (Nat.clog 2 (m (Jb H i)) * (6 * Nat.clog 2 (m (Jb H i))))
  refine (Nat.le_mul_of_pos_right _ (by omega : 0 < 6 * Nat.clog 2 (m (Jb H i)))).trans ?_
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- The stroke width allowance, uniformly in `H` and packet:
`Dom` (degree 1, constant 11) in the physical record scale
`R = (physicalPlan H i).B.R`. -/
theorem mintWidth_dom :
    Dom (RR H) (fun i => 2 * mintWidth (m (Jb H i)) + 1) := by
  refine ⟨1, 11, fun i => ?_⟩
  have h1 := mintWidth_le H i
  have h2 := clog_le_RR H i
  have h3 := one_le_RR H i
  have h4 := two_le_RR H i
  simp only [pow_one]
  omega

/-- `cells ≤ live`: `live = cols * cells` with `1 ≤ cols`
   (from `live_bounds`, since the source row count is positive). -/
theorem cells_le_live (i : WidePacket cutoff) :
    Slab.cells (Jb H i) ≤ Layout.live (Jb H i) := by
  have hcols : 0 < Layout.cols (Jb H i) := by
    have h1 : (Layout.src (Jb H i)).rows.count ≤ Layout.live (Jb H i) :=
      (Layout.live_bounds (Jb H i)).1
    have hpos : 0 < (Layout.src (Jb H i)).rows.count := by
      rw [stock_count_factor _ _ (Jb H i).1.fragmentFits]
      exact Nat.mul_pos (NativeGatherVolumeClosure.prefixCount_pos _)
        (Nat.mul_pos (Nat.two_pow_pos _) (tailCount_pos _ _))
    have h2 : 0 < Layout.live (Jb H i) := hpos.trans_le h1
    exact Nat.pos_of_mul_pos_right h2
  show Slab.cells (Jb H i) ≤ Layout.cols (Jb H i) * Slab.cells (Jb H i)
  exact Nat.le_mul_of_pos_left _ hcols

/-- `M = cells * w ≤ live * w = (bits (strideLabels j)).length`. -/
theorem M_le_bits (i : WidePacket cutoff) :
    Slab.Wing.M (Jb H i) ≤ (bits (strideLabels (Jb H i))).length := by
  rw [Layout.length]
  show Slab.cells (Jb H i) * (Layout.src (Jb H i)).w ≤
    Layout.live (Jb H i) * (Layout.src (Jb H i)).w
  exact Nat.mul_le_mul_right _ (cells_le_live H i)

/-- `(bits (strideLabels j)).length = (destBits H.clock i).length`
through `changed = retarget ∘ job` and retarget length invariance. -/
theorem bits_eq_dest (i : WidePacket cutoff) :
    (bits (strideLabels (Jb H i))).length = NN H i := by
  have h1 : (bits (strideLabels (H.clock.radices.job i))).length =
      (bits (strideLabels (H.clock.radices.changed i))).length := by
    rw [Radices.changed, bits_retarget_length]
  exact h1

/-- Actual Wing `P * T = M ≤ destBits.length`, pointwise. -/
theorem PT_le_NN (i : WidePacket cutoff) : PP H i * TT H i ≤ NN H i := by
  have h1 : PP H i * TT H i = Slab.Wing.M (Jb H i) :=
    Slab.Wing.Group.Slice.spanPT (Jb H i)
  rw [h1]
  exact (M_le_bits H i).trans_eq (bits_eq_dest H i)

/-- `Cost` of the actual `P * T` allowance at the physical scale and volume. -/
theorem pt_cost : Cost (RR H) (NN H) (fun i => PP H i * TT H i) :=
  (Cost.vol (RR H) (NN H)).mono fun i => PT_le_NN H i

/-- Width allowance as a `Cost` at the physical scale and volume. -/
theorem width_cost :
    Cost (RR H) (NN H) (fun i => 2 * mintWidth (m (Jb H i)) + 1) :=
  Cost.small (NN H) (mintWidth_dom H)

/-! ## Conversion at the two granularities -/

variable {x : WidePacket cutoff → X} {y : WidePacket cutoff → Y}

/-- Any command fast at the width record scale (and physical volume)
is fast at `R` and `destBits.length`. -/
theorem toFast_width
    (h : Fast (fun i => 2 * mintWidth (m (Jb H i)) + 1) (NN H) x y) :
    Fast (RR H) (NN H) x y :=
  converts (mintWidth_dom H) (fun _ => le_rfl) h

/-- Any command fast at the physical record scale and the actual
Wing `P * T` volume is fast at `destBits.length`. -/
theorem toFast_pt
    (h : Fast (RR H) (fun i => PP H i * TT H i) x y) :
    Fast (RR H) (NN H) x y :=
  converts (Dom.base _) (PT_le_NN H) h

/-- Any command fast at the width record scale and actual Wing `P * T`
volume is fast at `R` and `destBits.length`. -/
theorem toFast_both
    (h : Fast (fun i => 2 * mintWidth (m (Jb H i)) + 1)
      (fun i => PP H i * TT H i) x y) :
    Fast (RR H) (NN H) x y :=
  converts (mintWidth_dom H) (PT_le_NN H) h

#print axioms converts
#print axioms mintWidth_dom
#print axioms pt_cost
#print axioms width_cost
#print axioms toFast_width
#print axioms toFast_pt
#print axioms toFast_both
end
end AdaptiveTape.NativeSite.AstraMint.StrokeAllowance
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
