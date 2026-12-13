/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartSlab

/-! The reduced packet has a changed gap and width. Price the production
`pwGenR_bounded` generator for this header, *not* the original job header.
No original stock count is scanned to generate the short operand. -/
namespace AdaptiveTape.NativeAstraChart.Rulers
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice AdaptivePacketNative
open NativeMergeDims NativeLiveFragment NativeRoomDomain NativeStrideSize NativeGatherVolumeClosure
open NativeLinearMulJoin (linearTallyMul linearTallyMul_tally)
open InterchangeFrameExec InterchangeFrameExec.WideRectBridge NativeStrideAssemblyPrice
noncomputable section
set_option maxHeartbeats 1000000

private theorem shape_estimate (l : Tape) (hl : solid l) : size (shape l) ≤ 6*room l := by
  induction l with
  | nil => simp [shape]
  | cons a l ih =>
    obtain ⟨ha, hs⟩ := (solid_cons a l).mp hl
    have t := ih hs
    have h₁ := Nat.mul_le_mul_right (room l) ha
    have h₂ := Nat.le_mul_of_pos_right a (wide l hs)
    rw [shape_cons,size_cons,size_tally,tally_length,room_cons]; omega

variable (p : Packet) (b : ℕ)

theorem good : solid p.P ∧ solid p.G ∧ solid p.B := by
  refine ⟨fun d hd => ?_,fun d hd => ?_,fun d hd => ?_⟩ <;>
    exact (p.admissible d (by simp [hd])).1

def red := (tally b,headerVal p)

theorem rooms : RoomsR (red p b) :=
  ⟨two_le_length_shapeP _,two_le_length_shapeG _,two_le_length_shapeB _⟩

theorem tail : tailOfR (red p b) = tally (tailCount p b) := by
  unfold tailOfR red headerVal; dsimp only
  rw [tallySub_tally,tallyPow_eq,tallyPow_eq,room_shape,room_shape,
      linearTallyMul_tally,linearTallyMul_tally,linearTallyMul_tally]
  congr 1; unfold tailCount; ac_rfl

theorem pref : pOfR (red p b) = tally (prefixCount p) := by
  unfold pOfR red headerVal; dsimp only; rw [room_shape]; exact congrArg tally (space _).symm

theorem wid : wOfR (red p b) = tally (liveWidthStock p b) := by
  unfold wOfR; rw [tail]; change linearTallyMul (tallyPow (tally b),_) = _
  rw [tallyPow_eq,linearTallyMul_tally,Nat.mul_comm]; rfl

theorem mul_cost {a b V : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a*b ≤ V) : a ≤ V ∧ b ≤ V :=
  ⟨(Nat.le_mul_of_pos_right _ hb).trans hle,(Nat.le_mul_of_pos_left _ ha).trans hle⟩

theorem bounds (hb : b ≤ p.n) :
    1 ≤ p.rows.count ∧ p.n ≤ p.rows.count ∧ room p.P ≤ p.rows.count ∧
    room p.G ≤ p.rows.count ∧ room p.B ≤ p.rows.count ∧
    2^b ≤ p.rows.count ∧ 2^(p.n-b) ≤ p.rows.count ∧ 2^p.n ≤ p.rows.count ∧
    2^p.n * room p.B ≤ p.rows.count ∧ room p.G * (2^p.n * room p.B) ≤ p.rows.count ∧
    tailCount p b ≤ p.rows.count ∧ liveWidthStock p b ≤ p.rows.count := by
  have hp := wide _ (good p).1
  have hg := wide _ (good p).2.1
  have hs := wide _ (good p).2.2
  have ht : tailCount p b = 2^(p.n-b) * (room p.G * (2^p.n * room p.B)) := by
    unfold tailCount; ac_rfl
  have hw : liveWidthStock p b = 2^b * tailCount p b := rfl
  have hc : room p.P * liveWidthStock p b = p.rows.count := by
    rw [stock_count_factor p b hb]; exact congrArg (· * _) (space _).symm
  have hv : 0 < tailCount p b := by rw [ht]; positivity
  have hv' : 0 < liveWidthStock p b := by rw [hw]; positivity
  obtain ⟨h₁,h₂⟩ := mul_cost hp hv' hc.le
  obtain ⟨h₃,h₄⟩ := mul_cost (by positivity : 0 < 2^b) hv (hw.ge.trans h₂ : 2^b * _ ≤ _)
  obtain ⟨h₅,h₆⟩ := mul_cost (by positivity : 0 < 2^(p.n-b)) (by positivity : 0 < room p.G * (2^p.n * room p.B)) (ht.ge.trans h₄ : 2^(p.n-b) * (room p.G * (2^p.n * room p.B)) ≤ _)
  obtain ⟨h₇,h₈⟩ := mul_cost hg (by positivity : 0 < 2^p.n * room p.B) h₆
  obtain ⟨h₉,h₁₀⟩ := mul_cost (by positivity : 0 < 2^p.n) hs h₈
  exact ⟨hp.trans_le h₁,(Nat.lt_two_pow_self).le.trans h₉,h₁,h₇,h₁₀,h₃,h₅,h₉,h₈,h₆,h₄,h₂⟩

theorem header : size (headerVal p) ≤ 28*p.rows.count := by
  obtain ⟨hr,hn,hp,hg,hs,_⟩ := bounds p p.n le_rfl
  have h₁ := (shape_estimate _ (good p).1).trans (Nat.mul_le_mul_left _ hp)
  have h₂ := (shape_estimate _ (good p).2.1).trans (Nat.mul_le_mul_left _ hg)
  have h₃ := (shape_estimate _ (good p).2.2).trans (Nat.mul_le_mul_left _ hs)
  simp only [headerVal,size_prod,size_tally,tally_length]; omega

theorem price (hb : b ≤ p.n) : budgetR (red p b) ≤ 72*p.rows.count := by
  obtain ⟨hr,hn,hp,hg,hs,hb',hnb,hn',hs',hg',ht,hw⟩ := bounds p b hb
  have hx := header p
  have hz : size (red p b) ≤ 32*p.rows.count := by
    unfold red; rw [size_prod]; dsimp only; rw [size_tally,tally_length]; omega
  rw [Nat.mul_comm (2^p.n) (room p.B)] at hs' hg'
  rw [Nat.mul_comm (room p.G)] at hg'
  unfold budgetR; rw [pref,wid,tail]
  simp only [red,headerVal,prefixCount,space,room_shape,tallySub_tally,tallyPow_eq,
    linearTallyMul_tally,size_tally,tally_length] at *
  omega

#print axioms price
#print axioms header
end
end AdaptiveTape.NativeAstraChart.Rulers
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
