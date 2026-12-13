/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartReserveMeter
import AdaptiveNativeAstraChartPartial
import AdaptiveNativePolyRange

/-! Mint the physical crossing tickets from the real stage header; the
row input contains no child descriptors, ordinals or intermediate states. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Code Bits Strip.Dims
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeStrideGather Layout NativePoly InterchangePivotHeader
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices InterchangeFrameExec Walk
open private fund from AdaptiveNativeAstraChartPlates
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev Stencil := List Tick
abbrev Base := Compact × Tally
abbrev base : Base := (compact j,tally (a j + m j))
def stencil : Stencil := (List.finRange (a j)).map (tick ∘ select)

def addOffset (z : Base × Tally) : Tick := (z.1.1,z.2,z.1.2 ++ z.2)

def fill := lock addOffset (default : Base) ([] : Tally)

theorem fill_easy : Easy fill := easy_lock _ (by unfold addOffset; fun_prop) _ _

theorem fill_eq : fill (List.replicate (a j) (base j),rangeT (tally (a j))) = stencil j := by
  have h := fair (fun _ : Fin (a j) => base j) (fun i => tally i.val) (List.finRange (a j))
    (default : Base) ([] : Tally)
  simp only [List.map_const',List.length_finRange] at h
  rw [fill,lock,rangeT_tally,List.ofFn_eq_map,h,List.map_map]
  apply List.map_congr_left
  intro i _
  change (compact j,tally i.val,tally (a j + m j) ++ tally i.val) = _
  rw [mergeTally]; rfl

theorem base_size (h : slack j) : size (base j) ≤ 90*rate j := by
  have hb := (compact_paid h).trans (Nat.mul_le_mul_left _ (paid j))
  have hs := (slots_le j).trans ((dim_le j).trans (paid j))
  have hp := (one_le j).trans (paid j)
  unfold slots at hs; change size (compact j) + size (tally (a j + m j)) + 1 ≤ _; rw [size_tally,tally_length]; omega

theorem stamp (h : slack j) (i : Fin (a j)) : size (tick (select i)) ≤ 100*rate j := by
  have hb := (compact_paid h).trans (Nat.mul_le_mul_left _ (paid j))
  have hs := (slots_le j).trans ((dim_le j).trans (paid j))
  have hp := (one_le j).trans (paid j)
  unfold slots at hs; change size (compact j) + (size (tally i.val) + size (tally (a j + m j + i.val)) + 1) + 1 ≤ _; simp only [size_tally,tally_length]; omega

theorem stencil_size (h : slack j) : size (stencil j) ≤ 102*((a j+1)*rate j) := by
  have hh (l : List (Fin (a j))) : size (l.map (tick ∘ select)) ≤ 102*(l.length*rate j)+1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.length_cons,size_cons,Nat.succ_mul l.length,Nat.mul_add,Function.comp_apply]
      have := stamp j h i; have := (one_le j).trans (paid j); omega
  have hc := hh (List.finRange (a j)); rw [List.length_finRange] at hc
  unfold stencil; rw [Nat.succ_mul (a j),Nat.mul_add]; have := (one_le j).trans (paid j); omega

variable (D : Radices cutoff parameter)

theorem funded (i : WidePacket cutoff) :
    (a (D.job i)+1)*rate (D.job i) ≤ 36 * Entry.scale parameter i 100000 :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (positive D i))).trans (fund D i)

theorem ruler : Setup.Makes D (fun i => tally (a (D.job i))) :=
  Pass.easy (Setup.meta_paid D) (fun z => z.1.1.2.2) (by fun_prop)

theorem small_pass : Setup.Makes D (fun i => rangeT (tally (a (D.job i)))) := by
  obtain ⟨C,e,t⟩ := NativeLiveFieldStep.poly_bounded_local rangeT_poly
  obtain ⟨B,hB⟩ := packet_description_pow_le_volume e
  let y := fun i => tally (a (D.job i))
  have hsize (i : WidePacket cutoff) : size (y i) ≤ i.val.description.count := by
    have ha : a (D.job i) ≤ i.val.n := (show a (D.job i) ≤ slots (D.job i) by unfold slots;omega).trans
      ((D.job i).1.slotFits.trans (Nat.sub_le _ _))
    change size (tally (a (D.job i))) ≤ size (packetHeader i)
    simp only [packetHeader,size_prod,size_tally,tally_length]; omega
  have hf : NativeAstraChart.Fits (Setup.scale (parameter := parameter)) (fun i => C*(size (y i)+1)^e) := by
    apply ((Setup.volume (parameter := parameter)).scale (C*B)).mono
    intro i; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (hsize i)) _).trans (hB i.val))
  exact (ruler D).trans (Pass.ofTask (t.on y) hf ((ruler D).counts.2.add hf))

theorem minted : Setup.Makes D (fun i => stencil (D.job i)) := by
  have hm : Setup.Makes D (fun i => tally (m (D.job i))) :=
    Pass.easy (Setup.meta_paid D) (fun z => z.1.2.1) (by fun_prop)
  have hh := (((ruler D).pair hm).post (fun z => z.1 ++ z.2) (by fun_prop)).eq (fun i => mergeTally _ _)
  have hb : Setup.Makes D (fun i => base (D.job i)) := (Setup.compact_pass D).pair hh
  have hf : NativeAstraChart.Fits (Setup.scale (parameter := parameter))
      (fun i => (a (D.job i)+1)*size (base (D.job i))) := by
    refine ⟨90*36,fun i => (Nat.mul_le_mul_left _ (base_size _ (job_slack D i))).trans ?_⟩
    rw [Nat.mul_left_comm,Nat.mul_assoc 90]; exact Nat.mul_le_mul_left _ ((funded D i).trans
      (Nat.mul_le_mul_left 36 (Nat.le_succ _)))
  exact (((duplicate (ruler D) hb hf).pair (small_pass D)).post fill fill_easy).eq (fun i => fill_eq _)

#print axioms fill_eq
#print axioms stencil_size
#print axioms minted
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
