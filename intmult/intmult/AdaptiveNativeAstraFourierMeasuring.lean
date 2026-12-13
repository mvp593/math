/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintWidths
import AdaptiveNativeAstraMintSegment
import AdaptiveNativePowPrice

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
set_option maxHeartbeats 750000
variable {I X : Type} [Codec X] {R N a b : I → ℕ} {x : I → X}

abbrev Makes (R N : I → ℕ) (x : I → X) (a : I → ℕ) := Fast R N x (fun i => tally (a i))

namespace Makes

theorem cost (h : Makes R N x a) : Cost R N a :=
  Cost.mono h.finish (fun i => by simp only [size_tally,tally_length]; omega)

theorem mul (ha : Makes R N x a) (hb : Makes R N x b) (hc : Cost R N (fun i => a i*b i)) :
    Makes R N x (fun i => a i*b i) := by
  have h := Fast.lengths ha hb hc
  refine (h.thenDo (Fast.easy h.finish Easy.flatten)).eq ?_
  intro i
  rw [← recover_tally (List.replicate (a i) (tally (b i))).flatten]
  congr 1
  rw [flat_length (w := b i) _,List.length_replicate]
  intro y hy; rw [(List.mem_replicate.mp hy).2,tally_length]

theorem add (ha : Makes R N x a) (hb : Makes R N x b) : Makes R N x (fun i => a i+b i) := by
  have h := ha.pair hb
  refine (h.thenDo (Fast.easy h.finish Easy.append)).eq ?_
  intro i; simp only [tally,List.replicate_add]

theorem sub (ha : Makes R N x a) (hb : Makes R N x b) : Makes R N x (fun i => a i-b i) := by
  have h := hb.pair ha
  refine (h.thenDo (Fast.easy h.finish (easy_cut Easy.identity).sndCompose)).eq ?_
  intro i; simp [cutLists,tally,List.drop_replicate]

theorem pow (h : Makes R N x a) (c : Cost R N (fun i => 2^a i)) :
    Makes R N x (fun i => 2^a i) := by
  open NativePowPrice in
    have hc := ((Cost.add c.unary h.finish).add (Cost.const _ _ 1)).times 24
    have h' : Cost R N (fun i => pow2Time (tally (a i))) := hc.mono (fun i => by
      simpa only [pow2TallyOf_tally] using pow2Time_le (tally (a i)))
    exact (h.thenDo (Fast.task h.finish h' (pow2TallyOf_task.on _))).eq (fun i => pow2TallyOf_tally _)

open Widths in
private theorem divide : Fast (fun _ => 0) volume input (fun z => tally (z.1 / z.2.1)) := by
  have h : data.Has short := Regime.self
  have p : Figure data (fun z => z.1) := ⟨_,fpart h,fun _ => birthValue _⟩
  have n : Figure data (fun z => z.2.1) := ⟨_,fpart (spart h),fun _ => birthValue _⟩
  have hf : Fits (fun _ => 0) volume input := ((Cost.vol _ _).times 2 |>.add (Cost.const _ _ 5)).mono
    (fun z => by simp only [Widths.volume,input,size_prod,size_tally,tally_length]; omega)
  have sh : Easy (fun z : Tally × Tally × Tally => (born z.1.length,born z.2.1.length,born z.2.2.length)) :=
    (Easy.fst.compose easy_chart).pair ((Easy.snd.fstCompose.compose easy_chart).pair
      (Easy.snd.sndCompose.compose easy_chart))
  have init : Fast (fun _ => 0) volume input short := (Fast.easy hf sh).eq
    (fun z => by simp only [Widths.short,input,tally_length])
  exact init.thenDo (Fast.mint (r := data) rfl (fun _ => rfl) (Mint.tally (p.quotients n))
    ((Cost.vol _ _).mono (fun z => (Nat.div_le_self _ _).trans (by unfold Widths.volume; omega))).unary)

theorem div (ha : Makes R N x a) (hb : Makes R N x b) : Makes R N x (fun i => a i/b i) := by
  let z := fun i => (a i,b i,0)
  have h : Fast R N x (fun i => Widths.input (z i)) := ha.pair (hb.pair
    (Fast.easy ha.start (show Easy (fun _ : X => tally 0) by fun_prop)))
  obtain ⟨d,t⟩ := divide
  have c : Cost R N (fun i => bill (fun _ => 0) Widths.volume d (z i)) := by
    simp only [z,bill,Widths.volume,Nat.zero_add,Nat.add_zero,one_pow,Nat.mul_one]
    exact ((cost ha).add (cost hb)).add (Cost.const _ _ _)
  exact h.thenDo (Fast.bounded c c (t.on z))

#print axioms div
#print axioms pow
#print axioms mul
end Makes
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
