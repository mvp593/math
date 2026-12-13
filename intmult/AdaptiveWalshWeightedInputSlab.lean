/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedRun
import AdaptiveWalshTerminalSlabDependency

/-! # Weighted original-input slabs, before physical conversion

Only the original shift columns in the requested interval enter the signed
paired record program. The schedule and both live legs are those of the actual
weighted branch, not a substitute plain moment sweep. These are input slabs;
`walshTerminalSlab_axes_agree` still requires its original-ordinal footprint. -/

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext FixedPoint
open TapeDeck
open OAI.Computability.IntegerMultiplication.Grid
open private asRecord from AdaptiveWalshMomentPacket
open private marked_size from AdaptiveWalshMomentFold
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

/-- Address-major original shift samples; `base` is not interpreted in a new shape. -/
def walshWeightedSlabColumns {s : Shape} {k : ℕ} (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (base len : ℕ) : List WalshMomentSlice :=
  List.ofFn (fun j : Fin len => List.ofFn (fun i => Dusk.mark (asRecord width (x i (base+j.val)))))

theorem walshWeightedSlabColumns_size {s : Shape} {k : ℕ} (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (base len : ℕ) :
    size (walshWeightedSlabColumns width x base len) =
      len * (walshShiftCount k * (384*k+24) + 2) + 1 := by
  rw [walshWeightedSlabColumns, walshConstantCells _ (walshShiftCount k * (384*k+24) + 1)
    (fun col h => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact marked_size ⟨fun i => asRecord width (x i (base+j.val)), rfl⟩), List.length_ofFn]

/-- Exact weighted rounding and mark readback at the original absolute ordinal. -/
theorem walshWeightedSlab_record {a W k : ℕ} {s : Shape} (hw : 0 < W)
    (pos : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ i, ‖nodeValues (a+1) (fractionBits k) s (x i)‖ ≤ (2:ℝ)^(17*k))
    (base len : ℕ) (fit : base+len ≤ walshMomentLaneLength a W s)
    (l : Fin (walshRepairChecks k)) (j : Fin len) :
    walshRowPairOut sign (walshScaledScale k l.val) l.val (walshAddressDenominator k)
      (List.ofFn (fun i => Dusk.mark (asRecord width (x i (base+j.val))))) =
    Dusk.mark (asRecord width (walshPairedRowField a W s width x sign
      (walshScaledScale k l.val) l.val (base+j.val))) := by
  let c : Fin (walshMomentLaneLength a W s) := ⟨base+j.val, by omega⟩
  have g := walshPairCheckGuards_of_reachedNorm hw pos hd width x sign hlog hsrc l c
  exact (walshRowPairOut_addressMarks sign _ _ width x c g.1 g.2.1 g.2.2.1 g.2.2.2).trans
    (walshPairedRowField_mark a W s width x sign _ _ c).symm

set_option maxHeartbeats 750000 in
/-- The same shared runtime schedule and slab columns feed all weighted checks.
There is no header repacking or full weighted check packet. -/
theorem walshWeightedSlab_runs {a W k : ℕ} (hw : 0 < W)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k)) :
    ∃ C e : ℕ,
      let work (p : WalshSetupBank) := walshSetupBankWork p + walshPreparedBankWork k C e sign p
      ∀ {I : Type} (s : I → Shape) (pos : ∀ u, 0 < (s u).level)
        (hd : ∀ u, W^(s u).level ∣ (s u).pref)
        (width : ∀ u, (s u).w = componentBits k)
        (x : ∀ u, Fin (walshShiftCount k) → Data (s u))
        (hsrc : ∀ u i, ‖nodeValues (a+1) (fractionBits k) (s u) (x u i)‖ ≤ (2:ℝ)^(17*k))
        (base len : I → ℕ) (fit : ∀ u, base u + len u ≤ walshMomentLaneLength a W (s u)),
      let prep (u : I) : WalshSetupBank :=
        (walshWeightedSlabColumns (width u) (x u) (base u) (len u), walshPreparedGeneratedSchedule k)
      BoundedTask (fun u => work (prep u)) (fun u => size (prep u) + work (prep u))
        (fun u => send (prep u))
        (fun u => send (List.ofFn (fun l : Fin (walshRepairChecks k) =>
          List.ofFn (fun j : Fin (len u) => Dusk.mark (asRecord (width u)
            (walshPairedRowField a W (s u) (width u) (x u) sign
              (walshScaledScale k l.val) l.val (base u+j.val))))))) := by
  obtain ⟨C, e, run⟩ := walshSetupPreparedBank_bounded k sign
  refine ⟨C, e, ?_⟩
  intro work I s pos hd width x hsrc base len fit prep
  refine (run.on prep).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro u
  apply congrArg send
  simp only [prep, walshPreparedBankOut, walshPreparedGeneratedSchedule_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext l
  have ht : walshScaleAt (tally (walshPackedRowWidth k)) (tally l.val) =
      tally (walshScaledScale k l.val) := by
    apply List.ext_getElem
    · rw [walshPairCheckScale, tally_length]
    · intro n hn₁ hn₂
      exact Subsingleton.elim _ _
  simp only [Function.comp_apply, ht, walshWeightedSlabColumns, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  let d := tally (walshScaledScale k l.val)
  let t := tally l.val
  let col := List.ofFn (fun i : Fin (walshShiftCount k) =>
    Dusk.mark (asRecord (width u) (x u i (base u+j.val))))
  exact (walshPairDynOut_at_tally sign (walshScaledScale k l.val) l.val (walshAddressDenominator k)
    (d, (t, (col, (walshPairDynPark sign (walshAddressDenominator k) (d,t), []))))).trans
    (walshWeightedSlab_record hw (pos u) (hd u) (width u) (x u) sign hlog (hsrc u)
      (base u) (len u) (fit u) l j)

#print axioms walshWeightedSlabColumns_size
#print axioms walshWeightedSlab_record
#print axioms walshWeightedSlab_runs
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
