/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInput
import AdaptiveNativeThinSpatial
import AdaptiveNativeThinForwardRows

namespace AdaptiveTape.NativeFourier.ThinRun.Spatial
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 450000
set_option profiler true
set_option synthInstance.maxSize 512

abbrev Axes := Rulers Case.R Case.N (fun v => v.batch.P) (fun v => v.batch.C*v.batch.S) Mask.ctx
abbrev Family := (v : Case) → Fin (destBits v.H.clock v.i).length → ZMod v.p
local instance pp (v : Case) : Fact v.p.Prime := ⟨(modulus_spec v.parameter v.i).1⟩

def flat (x : Family) (v : Case) := residueBuffer (p := v.p) (x v)
def line (x : Family) (v : Case) (u : Fin v.count) :=
  let w := (finProdFinEquiv (m := v.batch.span) (n := v.batch.S)).symm u
  residueBuffer (p := v.p) (v.batch.spatial (physicalPlan v.H v.i).size (x v) w.1 w.2)
def linesOf (x : Family) (v : Case) := List.ofFn (line x v)
def together (x y : Family) (v : Case) := List.ofFn (fun u => (line x v u,line y v u))

private def atSlot (x : Family) (v : Case) (j : Fin v.batch.N) :=
  [born ((x v (finCongr (physicalPlan v.H v.i).size j) : ZMod v.p).val)]

private theorem renumber {a n : ℕ} (h : a = n) {X : Type} (f : Fin n → X) :
    List.ofFn (fun i => f (finCongr h i)) = List.ofFn f := by subst n; rfl

private theorem flat_eq (x : Family) (v : Case) :
    List.ofFn (atSlot x v) = flat x v :=
  renumber (physicalPlan v.H v.i).size (fun j => [born ((x v j : ZMod v.p).val)])

private theorem bounded (x : Family) (v : Case) (j : Fin v.batch.N) :
    size (atSlot x v j) ≤ 2*v.R+9 := by
  let z : ZMod v.p := x v (finCongr (physicalPlan v.H v.i).size j)
  have hb := Batch.born_length_le_clog v.batch.arity (physical_prime v.H v.i) (ZMod.val_lt z).le
  have hm : Nat.clog 2 v.batch.m ≤ v.R :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (AstraSolve.arity_rows v.batch.arity)))
  change (born z.val).length ≤ Nat.clog 2 v.batch.m + 3 at hb
  change size [born z.val] ≤ _
  simp only [size_cons,size_nil,size_word]
  omega

private theorem twist (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n) (x : Fin n → ZMod p) :
    (List.ofFn fun u : Fin (B.span * B.S) => List.ofFn fun i : Fin B.R =>
      [born (x (finCongr hn (B.addr rfl (i,u)))).val]) =
    List.ofFn (fun u : Fin (B.span * B.S) =>
      let w := (finProdFinEquiv (m := B.span) (n := B.S)).symm u
      residueBuffer (B.spatial hn x w.1 w.2)) := by
  subst n
  apply congrArg List.ofFn
  funext u
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem turn_eq (x : Family) (v : Case) :
    Narrow.outer (fun v i u => atSlot x v (v.batch.addr rfl (i,u))) v = linesOf x v :=
  twist v.batch (physicalPlan v.H v.i).size (x v)

theorem turn (hr : Axes) (x : Family) :
    Fast Case.R Case.N (fun v => (Mask.ctx v,flat x v)) (linesOf x) ∧
    Fast Case.R Case.N (fun v => (Mask.ctx v,linesOf x v)) (flat x) := by
  have h := flat_spatial_both _ hr (atSlot x) (fun v => 2*v.R+9)
    (((Dom.const _ 2).mul (Dom.base _)).add (Dom.const _ 9)) (bounded x)
  simp only [flat_eq,turn_eq] at h
  exact h

#print axioms turn
end
end AdaptiveTape.NativeFourier.ThinRun.Spatial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
