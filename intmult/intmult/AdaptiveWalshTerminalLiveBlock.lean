/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTerminalMultiAxis
import AdaptiveWalshPlainInputSlab
import AdaptiveWalshWeightedInputSlab

/-! # Original-input slabs through terminal conversion -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket
open private markSlice marked_size from AdaptiveWalshMomentFold
open private packedBank from AdaptiveWalshMomentSweep

/-- The actual axis list includes axis zero, whose quartet is the entire
active field. The only possible saving is against the outer group count. -/
theorem walshTerminalActualSpan {a W : ℕ} (s : Shape) (hone : s.level = 1) :
    let N := walshTerminalCommonSpan (W := W) s (List.finRange (a+1))
    N = PhysicalWalshNode.inner (a+1) s ∧ laneCount a W s = groups W s * N := by
  intro N
  have h : N = 4*(descend (a+1) W (0 : Fin (a+1)) s).suff :=
    walshTerminalCommonSpan_eq_of_first s _ 0 (by simp) (fun _ _ => Fin.zero_le _)
  have he : N = PhysicalWalshNode.inner (a+1) s := by
    rw [h, PhysicalWalshNode.inner]
    simp only [descend, hone, Nat.sub_self, pow_zero, grow, Nat.mul_one, Fin.val_zero,
      Nat.sub_zero, Nat.add_sub_cancel, pow_one]
    rw [show 2*(a+1) = a*2+2 by omega, pow_add]
    ring
  exact ⟨he, by rw [he]; rfl⟩

/-- There is no ordinal reduction in the one-group case. -/
theorem walshTerminalActualSpan_eq_lane_iff {a W : ℕ} (s : Shape) (hone : s.level = 1) :
    walshTerminalCommonSpan (W := W) s (List.finRange (a+1)) = laneCount a W s ↔
      groups W s = 1 := by
  let N := walshTerminalCommonSpan (W := W) s (List.finRange (a+1))
  have hp : 0 < N := walshTerminalCommonSpan_pos s _
  change N = laneCount a W s ↔ _
  rw [(walshTerminalActualSpan (a := a) (W := W) s hone).2]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right hp
    simpa using h.symm
  · intro h
    rw [h, one_mul]

/-- The same level-one headroom bound as for the unscaled moment compiler
also suffices for either actual slab row, without requiring the intermediate
axis guards individually. -/
theorem walshTerminalLiveBlock_good_of_headroom {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k) (hvol : count (a+1) s ≤ 2^(2*k))
    (y : Data s) (hM : ∀ n, n < laneCount a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w (y n)‖ ≤ (2:ℝ)^(24*k)) :
    walshTerminalBlockGood hw parent s y (List.finRange (a+1)) := by
  have ha := Reached.axes_le_of_count hone hvol
  have ch := (Reached.chain_transfer (p := FixedPoint.fractionBits k) hw parent hone
    (List.finRange (a+1)) y hM (fun t ht => by
      rw [List.length_finRange] at ht
      rw [width]
      exact momentHeadroom (ht.trans ha))).2
  intro pre ax rest he
  rw [he] at ch
  have g := leafChain_guard_of_split hw parent ax pre rest (fun _ => y) ch
  rwa [Reached.applyPlan_fullConversion] at g

private theorem blockMarks {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (y : Data s) (b N : ℕ) :
    markSlice (fun j : Fin N => asRecord width (y (b+j.val))) = walshTerminalBlockBank y b N := by
  unfold markSlice walshTerminalBlockBank
  congr 1
  funext j
  cases s
  cases width
  rfl

/-- The selected row is a slice of the real converted lane at the requested
absolute ordinal. `Iter.pick` can consume it without reconstituting a packet. -/
theorem walshTerminalLiveBlock_pick {a W : ℕ} {s : Shape} (hone : s.level = 1)
    (y : Data s) (n : ℕ) (hn : n < laneCount a W s) :
    let N := walshTerminalCommonSpan (W := W) s (List.finRange (a+1))
    let b := N * (n / N)
    Iter.pick (([],[]) : Dusk.Pair) (walshTerminalBlockBank y b N,tally (n-b)) =
      Dusk.mark (y n) := by
  intro N b
  obtain ⟨hl,hr,_⟩ := walshTerminalBlock_at (W := W) s hone (List.finRange (a+1)) n hn
  change b ≤ n at hl
  change n < b+N at hr
  let j : Fin N := ⟨n-b, by omega⟩
  unfold walshTerminalBlockBank
  rw [show n-b = j.val from rfl, Iter.entry]
  rw [show b+j.val = n by dsimp [j]; omega]

/-- Attach a charged ordinal read to either compiled branch. The input gains
only the unary offset; the result is the actual converted record. -/
theorem walshTerminalLiveBlock_extract {a W : ℕ} {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (z : ∀ t, Data (s t))
    (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) (input : I → Tree) :
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) (List.finRange (a+1))
    let b (t : I) := N t * (n t / N t)
    ∀ {S P : I → ℕ}, BoundedTask S P input
      (fun t => send (walshTerminalBlockBank (z t) (b t) (N t))) →
    ∃ S' P' : I → ℕ, BoundedTask S' P'
      (fun t => .fork (input t) (send (tally (n t-b t))))
      (fun t => send (Dusk.mark (z t (n t)))) := by
  intro N b S P convert
  let offset (t : I) := tally (n t-b t)
  have pick := BoundedTask.of_time ((Iter.facile (([],[]) : Dusk.Pair)).on
    (fun t => (walshTerminalBlockBank (z t) (b t) (N t),offset t)))
  exact ⟨_,_,(convert.left (fun t => send (offset t))).compose
    (pick.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg send (walshTerminalLiveBlock_pick (hone t) (z t) (n t) (hn t))))⟩

/-- Exact cell count of the all-degree intermediate. The slab producer still
materializes every degree; picking one degree saves only conversion work. -/
theorem walshTerminalLiveBlock_degreeBank_size {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (y : Fin (walshRepairChecks k) → Data s) (b N : ℕ) :
    size (List.ofFn fun l => walshTerminalBlockBank (y l) b N) =
      walshRepairChecks k * (N * (384*k+24)+2)+1 := by
  rw [walshConstantCells _ (N * (384*k+24)+1), List.length_ofFn]
  intro row h
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp h
  rw [← blockMarks width]
  exact marked_size ⟨_,rfl⟩

/-- Read the requested degree from the produced slab bank, then run the
shared terminal compiler. The degree and axis controls are tape inputs. -/
private theorem convertSelected {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I X : Type} [Codec X]
    (src : I → X) (s : I → Shape) (y : ∀ t, Fin (walshRepairChecks k) → Data (s t))
    (hone : ∀ t, (s t).level = 1) (l : I → Fin (walshRepairChecks k))
    (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t))
    (good : ∀ t, walshTerminalBlockGood hw parent (s t) (y t (l t)) (List.finRange (a+1))) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let C (t : I) := walshTerminalBlockControls (W := W) (s t) axes (N t)
    let rows (t : I) := List.ofFn fun d => walshTerminalBlockBank (y t d) (b t) (N t)
    ∀ {scan peak : I → ℕ}, BoundedTask scan peak (fun t => send (src t)) (fun t => send (rows t)) →
    ∃ S P : I → ℕ, BoundedTask S P
      (fun t => send ((src t,tally (l t).val), C t))
      (fun t => send (walshTerminalBlockBank
        (Reached.applyAxes hw parent (s t) axes (y t (l t))) (b t) (N t))) := by
  intro axes N b C rows scan peak produce
  obtain ⟨_,_,convertBlock⟩ := walshTerminalBlock_bounded hw parent axes s (fun t => y t (l t))
    b N hone (fun t => ⟨n t / N t,rfl⟩) (fun _ => dvd_rfl)
    (fun t => (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2) good
  have pick := BoundedTask.of_time ((Iter.facile ([] : WalshTerminalBank)).on
    (fun t => (rows t,tally (l t).val)))
  have go := (produce.left (fun t => send (tally (l t).val))).compose
    (pick.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg send (Iter.entry _ (l t) [])))
  exact ⟨_,_,(go.left (fun t => send (C t))).compose convertBlock⟩

/-- Compile the selected plain degree from the original shift samples in its
canonical aligned block. No intermediate moment cells are on the input. -/
theorem walshPlainTerminalLiveBlock {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = FixedPoint.componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (l : I → Fin (walshRepairChecks k)) (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let y (t : I) (d : Fin (walshRepairChecks k)) := walshForwardPerDegreePacketData (a := a) (W := W) (s t) (width t) (x t) d
    let src (t : I) := ((tally (N t), tally (FixedPoint.componentBits k+1)),
        (tally k, packedBank (walshPlainSlabSamples (width t) (x t) (b t) (N t))))
    (∀ t, walshTerminalBlockGood hw parent (s t) (y t (l t)) axes) →
    ∃ S P : I → ℕ, BoundedTask S P
      (fun t => send ((src t,tally (l t).val), walshTerminalBlockControls (W := W) (s t) axes (N t)))
      (fun t => send (walshTerminalBlockBank
        (Reached.applyAxes hw parent (s t) axes (y t (l t))) (b t) (N t))) := by
  intro axes N b y src good
  have fit (t : I) : b t + N t ≤ walshMomentLaneLength a W (s t) :=
    (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2
  obtain ⟨_,_,_,_,produce⟩ := walshPlainSlab_runs (a := a) (W := W) (fun _ : I => k)
    N b s fit (fun _ => hcrit) width x
  apply convertSelected hw parent src s y hone l n hn good
  refine produce.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro t
  apply congrArg send
  apply congrArg List.ofFn
  funext d
  exact blockMarks (width t) (y t d) (b t) (N t)

/-- Compile the selected weighted degree from the original shift samples in its
canonical aligned block. No intermediate moment cells are on the input. -/
theorem walshWeightedTerminalLiveBlock {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = FixedPoint.componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ t, W^(s t).level ∣ (s t).pref)
    (hsrc : ∀ t i, ‖nodeValues (a+1) (FixedPoint.fractionBits k) (s t) (x t i)‖ ≤ (2:ℝ)^(17*k))
    (l : I → Fin (walshRepairChecks k)) (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let y (t : I) (d : Fin (walshRepairChecks k)) := walshPairedRowField a W (s t) (width t) (x t) sign (walshScaledScale k d.val) d.val
    let src (t : I) := ((walshWeightedSlabColumns (width t) (x t) (b t) (N t),
        walshPreparedGeneratedSchedule k) : WalshSetupBank)
    (∀ t, walshTerminalBlockGood hw parent (s t) (y t (l t)) axes) →
    ∃ S P : I → ℕ, BoundedTask S P
      (fun t => send ((src t,tally (l t).val), walshTerminalBlockControls (W := W) (s t) axes (N t)))
      (fun t => send (walshTerminalBlockBank
        (Reached.applyAxes hw parent (s t) axes (y t (l t))) (b t) (N t))) := by
  intro axes N b y src good
  have fit (t : I) : b t + N t ≤ walshMomentLaneLength a W (s t) :=
    (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2
  obtain ⟨_,_,produce⟩ := walshWeightedSlab_runs (a := a) hw sign hlog
  have produce := produce s (fun t => by rw [hone t]; decide) hd width x hsrc b N fit
  apply convertSelected hw parent src s y hone l n hn good
  refine produce.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro t
  apply congrArg send
  apply congrArg List.ofFn
  funext d
  exact blockMarks (width t) (y t d) (b t) (N t)

#print axioms walshTerminalActualSpan
#print axioms walshTerminalActualSpan_eq_lane_iff
#print axioms walshTerminalLiveBlock_good_of_headroom
#print axioms walshTerminalLiveBlock_pick
#print axioms walshTerminalLiveBlock_extract
#print axioms walshTerminalLiveBlock_degreeBank_size
#print axioms walshPlainTerminalLiveBlock
#print axioms walshWeightedTerminalLiveBlock
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
