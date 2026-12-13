/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotShared
import AdaptiveNativeAstraPivotPhysical

/-! Full live packet replay with shared prepared register blocks,
clock matrix arithmetic and installed physical slot actions. -/
namespace AdaptiveTape.AstraPivot.Recipe
open NativeSite NativeFourier AdaptiveNativeDigitOrdinal
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 512
section
variable (a : Slice) {k : ℕ} {D : Swaps a.m a.S} (W : Placement a.p k D) (hp : 2 < a.p)
    {U : Type} (prefixes : (U × Lbl a.p k) ≃ Fin a.layout.pre)

def tick (x : Pencil.Data a) (s : ℕ) : Pencil.Data a := fun z =>
  let d := (idxEquiv.trans (finCongr a.layout.count)).symm z
  let h := prefixes.symm d.1.1
  shared a W hp s (fun v => prefixes (h.1,v)) x h.2 d.2 d.1.2

theorem tick_eq (s : ℕ) (hs : s < a.tree.stageLen) (x : Pencil.Data a) :
    tick a W hp prefixes x s = step a W hp prefixes x s := by
  funext z
  let d := (idxEquiv.trans (finCongr a.layout.count)).symm z
  let h := prefixes.symm d.1.1
  let u := fun v => prefixes (h.1,v)
  exact congrFun ((shared_eq a W hp s hs u x h.2 d.2).trans (execute_eq a W hp s hs u x h.2 d.2).symm) d.1.2

def reel (x : Pencil.Data a) := (List.range a.tree.stageLen).foldl (tick a W hp prefixes) x

theorem reel_eq (x : Pencil.Data a) : reel a W hp prefixes x = roll a W hp prefixes x := by
  have he (n : ℕ) (hn : n ≤ a.tree.stageLen) :
      (List.range n).foldl (tick a W hp prefixes) x = (List.range n).foldl (step a W hp prefixes) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,
        List.foldl_cons,List.foldl_nil,tick_eq _ _ _ _ n hn,ih (by omega)]
  exact he _ le_rfl
end

section
variable {B : Batch} {p k n : ℕ} [Fact p.Prime] (M : Grouping B p k)

def replay (hp : 2 < p) (hn : B.N = n) (x : Fin n → ZMod p) : Fin n → ZMod p :=
  B.push hn (fun r => reel (B.pencil p r) M.W hp (Grouping.extend M.head) (B.pull hn x r))

theorem replay_eq (hp : 2 < p) (hn : B.N = n) (x : Fin n → ZMod p) :
    replay M hp hn x = B.predict hn x := by
  refine Eq.trans ?_ (M.apply_eq hp hn x)
  exact congrArg (B.push hn (K := ZMod p)) (funext fun i => reel_eq (B.pencil p i) M.W hp
    (Grouping.extend M.head) (B.pull hn x i))
end

section
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
local instance prime (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

def predict (x : Fin (destBits H.clock i).length → ZMod (Batch.modulus parameter i)) :=
  replay (Physical.grouping H i) (modulus_spec parameter i).2 (physicalPlan H i).size x

theorem predict_eq (x : Fin (destBits H.clock i).length → ZMod (Batch.modulus parameter i)) : predict H i x =
    (physicalPlan H i).B.predict (p := Batch.modulus parameter i) (physicalPlan H i).size x :=
  replay_eq _ _ _ x
end
end
#print axioms tick_eq
#print axioms replay_eq
#print axioms predict_eq
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
