/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSeeds

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
open NativeLabelWire NativeAstraChart.Layout NativeStrideGather NativeLabelControls NativePaddedRead
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

abbrev clocks (v : Case) := v.batch.C
abbrev depth (v : Case) := Wire.Skinny.D (stage v) (physicalArity v.H v.i)
abbrev rows (v : Case) := Wire.Skinny.cells (stage v) (physicalArity v.H v.i)

theorem control_le (v : Case) : clocks v ≤ v.N ∧ v.batch.thin * clocks v ≤ v.N ∧ depth v ≤ v.N := by
  let j := stage v
  have hs : v.batch.span * v.batch.R ≤ v.N := by
    rw [size_N]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ v.batch.post))
  have hl : v.batch.span ≤ v.N := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hs
  have hc : clocks v ≤ v.batch.span := Nat.le_mul_of_pos_left _ v.batch.pre
  have ht : v.batch.thin ≤ v.batch.R := Nat.div_le_self _ _
  have h : v.batch.P * (v.batch.thin * clocks v) ≤ v.N := by
    rw [Nat.mul_left_comm,Nat.mul_comm]; exact (Nat.mul_le_mul_left _ ht).trans hs
  exact ⟨hc.trans hl,(Nat.le_mul_of_pos_left _ v.batch.pre).trans h,
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (cols j) (NativeGatherVolumeClosure.prefixCount_pos _))).trans h⟩

theorem clock : mk clocks := by
  let r : Regime Case := {
    scale := overhead Case.R Case.N
    header := fun v => send (tally (queries v))
    gauge := by
      have h' := queries_dom.sub (show Dom (overhead Case.R Case.N) Case.R from
        (Dom.base _).mono (fun _ => Nat.le_add_right ..))
      simp only [show ∀ a : Tally, (send a).count = size a from fun a => rfl,size_tally,tally_length]
      exact ((Dom.const _ 2).mul h').add (Dom.const _ 1) }
  have hm : Realizes r queries := Regime.self
  have hr : Dom r.scale (fun i => NativeLarge.largeR (queries i)) :=
    (Dom.base _).mono (fun i => Nat.le_add_right ..)
  have lim : Cost Case.R Case.N clocks := (Cost.vol _ _).mono (fun v => (control_le v).1)
  exact (arity ctx_fits).thenDo (Fast.mint (r := r) rfl (fun _ => rfl)
    (Mint.tally (capacityFigure hm hr)) lim.unary)

theorem columns : mk (fun v => cols (stage v)) := by
  have h := Fast.easy ctx_fits (show Easy (fun z : Radices.Meta => ruler z.2) from Easy.snd.ruler)
  refine h.eq ?_
  intro v
  simp only [ctx,Radices.context,job,stage]
  rw [show ∀ z : Marks, ruler z = tally z.length from fun v => by simp [ruler,List.map_const',tally]]
  rw [marks,List.length_map,strideLabels_length,labelFullControls_eq,tally_length]

theorem depth_task : mk depth :=
  Makes.mul columns (Makes.mul thin clock ((Cost.vol _ _).mono (fun v => (control_le v).2.1)))
    ((Cost.vol _ _).mono (fun v => (control_le v).2.2))

theorem rows_task : mk rows := by
  have c := (Cost.vol Case.R Case.N).mono (b := fun v => v.count*v.batch.thin) (fun v => by
    rw [size_N,Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have h := Makes.mul (length ctx_fits) thin c
  refine (Makes.div h (measure ctx_fits).2).eq ?_
  intro v; apply congrArg tally
  have hv : rows v * word v = v.count * v.batch.thin := by
    refine (Wire.Skinny.volume (stage v) (physicalArity v.H v.i)).trans ?_
    change v.batch.span * v.batch.thin * v.batch.S = v.batch.span * v.batch.S * v.batch.thin
    ac_rfl
  exact (congrArg (· / word v) hv.symm).trans (Nat.mul_div_cancel _ (stage v).1.wordPositive)

#print axioms depth_task
#print axioms rows_task
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
