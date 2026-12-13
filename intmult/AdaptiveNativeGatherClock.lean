/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGatherSweep
import AdaptiveNativeGatherInputSize

/-! A generated gather over real packets. Charge label multiplicity but
not the bit width, number of spectators, or number of shifts a second time. -/
namespace AdaptiveTape.NativeGatherClock
open NativeLiveFragment NativeStrideGather NativeLabelControls NativeGatherInputSize
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open NativeStrideHeader (V)
variable {cutoff parameter : ℕ}

def input (j : StrideStage cutoff parameter) :=
  forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)

def offsets (j : StrideStage cutoff parameter) := fragmentOffsets (input j).1 (input j).2.2.1.1

def price (j : StrideStage cutoff parameter) := (V j+1)*((input j).1.length+1)^3

theorem base_price (j : StrideStage cutoff parameter) :
    NativeGatherSweep.fragmentGatherBase (input j).2 ≤ 70*(V j+1) := by
  let p := j.1.packet.1
  have hr : (input j).2.1.2.length = p.rows.count := by
    change (stockChunks p j.1.fragment).flatten.length = _
    rw [stockChunks_flatten p _ j.1.fragmentFits (liveWidthStock_pos p _ ⟨j.2,j.1.fragmentFits⟩),parentBank_length]
  have hz : size (input j).2.2.1.2 + 11 ≤ 12*(p.w+1) := by
    have h : size (input j).2.2.1.2 + 11 = 2*(p.w+1)+10 := zeroPlusEleven_eq j
    omega
  have hmul : (size (input j).2.2.1.2 + 11)*(input j).2.1.2.length ≤ 12*V j := by
    rw [hr]
    refine (Nat.mul_le_mul_right _ hz).trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm (p.w+1)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right (p.rows.count*(p.w+1)) p.description.count)
  have hi : size (input j) ≤ 48*(V j+1) := forwardInput_size_le_volume j
  have hs : size (input j).2.1.2 ≤ 2*(V j+1) := stockRows_size_le j
  unfold NativeGatherSweep.fragmentGatherBase
  simp only [size_prod] at hi ⊢
  omega

theorem offsets_length (j : StrideStage cutoff parameter) : (offsets j).length = (input j).1.length := by
  simpa only [offsets,List.length_map,List.length_range] using congrArg List.length
    (fragmentOffsets_lengths (input j).1 (input j).2.2.1.1)

private theorem size_list (xs : List Tally) (d : ℕ) (h : ∀ x ∈ xs, size x ≤ d) :
    size xs ≤ xs.length*(d+1)+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [size_cons,List.length_cons,Nat.succ_mul]; omega

theorem offsets_size (j : StrideStage cutoff parameter) :
    size (offsets j) ≤ (input j).1.length * (4*V j+2)+1 := by
  have h := forwardInput_conforms _ _ j.1.fragmentFits ⟨j.2,j.1.fragmentFits⟩ _
    (labelFullControls_conform j.1)
  obtain ⟨rs,bank,pos,ne,uni,fit,cover⟩ := h
  have hds := fragmentOffsets_gather_valid (input j).1 (input j).2 rs bank pos ne uni fit cover
  have hv : (input j).2.1.1.2.length ≤ V j := (labelFullControls_lengths_le_volume j).2.2.2.2
  rw [← offsets_length]
  exact size_list _ (4*V j+1) (fun d hd => (hds d hd).2.trans (by omega))

private theorem arithmetic (C v q u w i b o : ℕ) (hu : u ≤ v) (hw : w ≤ v)
    (hi : i ≤ 48*(v+1)) (hb : b ≤ 70*(v+1)) (ho : o ≤ q*(4*v+2)+1) :
    let setup := (q+1)*(2*(q+1)*u+5)
    let cap := b+1+(C+1)*(b+(4*w+1)+2)*q
    i + (setup+1)*(q+1) + (cap+1)*q + o + (i+setup+cap+o) + 1 ≤
      (200*C+500)*((v+1)*(q+1)^3+1) := by
  intro setup cap
  let s := (q+1)*(2*(q+1)*v+5)
  let a := 70*(v+1)+1+(C+1)*(70*(v+1)+(4*v+1)+2)*q
  have hs : setup ≤ s := by unfold setup s; gcongr
  have ha : cap ≤ a := by unfold cap a; gcongr
  refine le_trans (b := 48*(v+1) + (s+1)*(q+1) + (a+1)*q + (q*(4*v+2)+1) +
    (48*(v+1)+s+a+(q*(4*v+2)+1))+1) (by gcongr) ?_
  unfold s a; ring_nf; omega

/-- Clock and arena are linear in total volume at fixed label count. -/
theorem sweep : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
    (fun j => send (input j))
    (fun j => send (runStages gatherFragmentIntervalStage (offsets j) (input j).2)) := by
  obtain ⟨C,h⟩ := NativeGatherSweep.gatherGeneratedFragmentIntervals_bounded (A := Record)
  have a := h.on (fun j : StrideStage cutoff parameter => ⟨input j,
    forwardInput_conforms _ _ j.1.fragmentFits ⟨j.2,j.1.fragmentFits⟩ _ (labelFullControls_conform j.1)⟩)
  refine a.bound (200*C+500) (200*C+500) ?_ ?_ <;> intro j
  all_goals
    have v := labelFullControls_lengths_le_volume j
    have r := arithmetic C (V j) (input j).1.length (input j).2.2.1.1.length
      (input j).2.1.1.2.length (size (input j)) (NativeGatherSweep.fragmentGatherBase (input j).2)
      (size (offsets j)) v.2.1 v.2.2.2.2 (forwardInput_size_le_volume j) (base_price j) (offsets_size j)
    dsimp only [Function.comp_apply]
    have eq : (fragmentOffsets (input j).1 (input j).2.2.1.1).length = (input j).1.length := offsets_length j
    rw [eq,show size (input j).2.2.2 = 1 from rfl]
    apply le_trans _ r
    dsimp only [offsets]
    omega

#print axioms sweep
end AdaptiveTape.NativeGatherClock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
