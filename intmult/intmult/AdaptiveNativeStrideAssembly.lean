/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideLeaves

/-! Stage A. The command is total, but only admissible room shapes are
charged the geometric fold estimate. No condition on arbitrary input tapes. -/
namespace AdaptiveTape.NativeStrideAssemblyPrice
open AdaptiveTape.NativeStrideGather NativeLinearMul NativeLinearMulJoin
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space

abbrev Input := StrideAssemblyInput

def Rooms (w : Input) : Prop :=
  (∀ t ∈ w.1.2.2.2.2.1, 2 ≤ t.length) ∧ (∀ t ∈ w.1.2.2.2.2.2, 2 ≤ t.length)

private def budget (w : Input) := assemblyMatSize w + 1

private def Fits {Y : Type} [Codec Y] (f : Input → Y) :=
  ∃ C : ℕ, ∃ t r, BoundedTask t r send (fun w => send (f w)) ∧
    ∀ w, Rooms w → t w + r w + size (f w) ≤ C * budget w

namespace Fits
variable {Y Z : Type} [Codec Y] [Codec Z] {f : Input → Y} {g : Input → Z}

private theorem proj (hf : Easy f) (hs : ∀ w, size (f w) ≤ size w) : Fits f := by
  refine ⟨4,_,_,BoundedTask.of_time hf,fun w _ => ?_⟩
  change size w + (size w + size w) + size (f w) ≤ _
  have := hs w
  have := assemblyMatSize_ge_input w
  unfold budget; omega

private theorem pair (hf : Fits f) (hg : Fits g) : Fits (fun w => (f w,g w)) := by
  obtain ⟨C,t,r,a,ha⟩ := hf
  obtain ⟨D,u,s,b,hb⟩ := hg
  refine ⟨20*(C+D+1),_,_,boundedTask_pair_bounded a b,fun w hw => ?_⟩
  have h := ha w hw
  have j := hb w hw
  have k : size w + 1 ≤ budget w := Nat.succ_le_succ (assemblyMatSize_ge_input w)
  rw [size_prod (f w,g w),Nat.mul_assoc 20,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  dsimp only
  omega

private theorem leaf (hf : Fits f) {F : Y → Z} {t r : Y → ℕ}
    (h : BoundedTask t r send (fun y => send (F y)))
    (hr : ∀ w, Rooms w → t (f w) + r (f w) ≤ 1000 * (size (f w) + size (F (f w)) + 1))
    (ho : ∀ w, size (F (f w)) ≤ assemblyMatSize w) : Fits (fun w => F (f w)) := by
  obtain ⟨C,u,s,a,ha⟩ := hf
  refine ⟨1001*(C+1),_,_,a.compose (h.on f),fun w hw => ?_⟩
  have h1 := ha w hw
  have h2 := hr w hw
  have h3 : size (F (f w)) + 1 ≤ budget w := Nat.succ_le_succ (ho w)
  change u w + t (f w) + max (s w) (r (f w)) + size (F (f w)) ≤ _
  rw [Nat.mul_assoc 1001,Nat.add_mul,Nat.one_mul]
  omega

private theorem power {a : Input → Tally} (h : Fits a)
    (ho : ∀ w, size (tallyPow (a w)) ≤ assemblyMatSize w) : Fits (fun w => tallyPow (a w)) := by
  refine h.leaf powLeaf_bounded (fun w _ => ?_) ho
  have := powLeaf_time_le (a w)
  have := powLeaf_space_le (a w)
  omega

private theorem room {a : Input → List Tally} (h : Fits a)
    (hs : ∀ w, Rooms w → ∀ t ∈ a w, 2 ≤ t.length)
    (ho : ∀ w, size (roomTally (a w)) ≤ assemblyMatSize w) : Fits (fun w => roomTally (a w)) := by
  obtain ⟨t,r,task,ht,hr⟩ := roomTally_linear_bounded
  refine h.leaf task (fun w hw => ?_) ho
  exact (Nat.add_le_add (ht _ (hs w hw)) (hr _ (hs w hw))).trans (by omega)

private theorem mul {a b : Input → Tally} (h : Fits a) (j : Fits b)
    (ho : ∀ w, size (linearTallyMul (a w,b w)) ≤ assemblyMatSize w) :
    Fits (fun w => linearTallyMul (a w,b w)) := by
  obtain ⟨t,r,task,ht,hr⟩ := mulLeaf_bounded_ex
  refine (h.pair j).leaf task (fun w _ => ?_) ho
  exact (Nat.add_le_add (ht _) (hr _)).trans (by omega)

private theorem product {a : Input → Tally × Tally} (h : Fits a)
    (ho : ∀ w, size (linearMulTally (a w)) ≤ assemblyMatSize w) :
    Fits (fun w => linearMulTally (a w)) := by
  refine h.leaf linearMulLeaf_bounded (fun w _ => ?_) ho
  have := linearMulLeaf_time_le (a w)
  change _ + (size (a w) + _) ≤ _
  omega
end Fits

private theorem assembly : Fits strideAssemblyValue := by
  have n : Fits (fun w => w.1.2.2.1) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have sub : Fits (fun w => tallySub (w.1.2.2.1,w.1.2.1)) := by
    refine Fits.proj (Easy.compose (by fun_prop) tallySub_easy) ?_
    intro w
    have e := tallySub_tally w.1.2.2.1.length w.1.2.1.length
    rw [recover_tally,recover_tally] at e
    rw [e]; simp only [size_prod,size_tally,tally_length]; omega
  have g : Fits (fun w => w.1.2.2.2.2.1) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have b : Fits (fun w => w.1.2.2.2.2.2) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have gb := g.room (fun _ h => h.1) (by intro w; unfold assemblyMatSize; omega)
  have bb := b.room (fun _ h => h.2) (by intro w; unfold assemblyMatSize; omega)
  have pn := n.power (by intro w; unfold assemblyMatSize; omega)
  have ps := sub.power (by intro w; unfold assemblyMatSize; omega)
  have a1 := pn.mul bb (by intro w; unfold assemblyMatSize; omega)
  have a2 := gb.mul a1 (by intro w; unfold assemblyMatSize; omega)
  have tail : Fits (fun w => tailTallyOf w.1) := ps.mul a2 (by intro w; unfold assemblyMatSize tailTallyOf; omega)
  have q : Fits (fun w => w.1.1.1) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have j : Fits (fun w => w.1.1.2) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have q' := q.product (by intro w; unfold assemblyMatSize; omega)
  have j' := j.product (by intro w; unfold assemblyMatSize; omega)
  have u := (j'.pair tail).product (by intro w; unfold assemblyMatSize; omega)
  have rest : Fits (fun w => (w.1.2.1,w.1.2.2,w.2)) := Fits.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  obtain ⟨C,t,r,task,h⟩ := (q'.pair u).pair rest
  exact ⟨C,t,r,task,h⟩

theorem strideAssemblyValue_priced : ∃ C : ℕ, ∃ t r,
    BoundedTask t r send (fun w => send (strideAssemblyValue w)) ∧
    ∀ w, Rooms w → t w + r w ≤ C * (assemblyMatSize w + 1) := by
  obtain ⟨C,t,r,task,h⟩ := assembly
  exact ⟨C,t,r,task,fun w hw => (Nat.le_add_right ..).trans (h w hw)⟩

#print axioms strideAssemblyValue_priced
end AdaptiveTape.NativeStrideAssemblyPrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
