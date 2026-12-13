/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookTick

/-! The canonical Step.collect output at every clock ordinal. The diagonal
includes all positive half contributions, not just the constant term. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open NativeFourier NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} (u : Stroke A)

abbrev col (r : Fin u.B.R) := Fin (u.piece r).layout.pre

def read (r : Fin u.B.R) (a : u.col r) (z : Fin u.B.S) : u.Data →+ AstraPivot.Clock.C (u.piece r) where
  toFun x := AstraPivot.Clock.row (u.piece r) a z (u.B.pull (A.size u.i) x r)
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev callOn (x : u.Data) (q : Fin u.Q) : ShiftCall :=
  ⟨⟨u.B,A.n u.i,A.size u.i,A.p u.i,A.prime u.i,A.small u.i,u.s,q,x⟩,A.odd u.i⟩

def diag (q : Fin u.Q) : u.Data := (u.callOn u.x q).diagonal

def move (j : Fin u.B.m) (x : u.Data) : u.Data := ((u.callOn x j.succ).half true).result

def diagonal : u.Data := ∑ q, u.diag q

variable (r : Fin u.B.R) (a : u.col r) (z : Fin u.B.S)

theorem read_apply (x : u.Data) : u.read r a z x =
    AstraPivot.Clock.row (u.piece r) a z (u.B.pull (A.size u.i) x r) := rfl

theorem constant : u.read r a z (u.diag 0) =
    AstraPivot.Clock.coeff (u.piece r) u.s.val 0 (u.read r a z u.x) := by
  rw [read_apply,read_apply]
  unfold diag ShiftCall.diagonal
  erw [ite_eq_left (show (u.callOn u.x 0).a.q.val = 0 from rfl)]
  exact (u.callOn u.x 0).a.on_clock r a z

theorem positive (j : Fin u.B.m) : u.read r a z (u.diag j.succ) =
    (2 : ZMod (u.piece r).p)⁻¹ •
    AstraPivot.Clock.coeff (u.piece r) u.s.val (j.val+1) (u.read r a z u.x) := by
  rw [read_apply,read_apply]
  unfold diag ShiftCall.diagonal
  erw [ite_eq_right (show (u.callOn u.x j.succ).a.q.val ≠ 0 from Nat.succ_ne_zero _)]

  simpa only [callOn,B,piece,Fin.val_succ] using (u.callOn u.x j.succ).plus_component r a z

theorem diagonal_eq : u.read r a z u.diagonal =
    AstraPivot.Clock.bias (u.piece r) u.s.val (u.read r a z u.x) := by
  unfold diagonal
  rw [map_sum,Fin.sum_univ_succ,u.constant]
  simp only [AstraPivot.Clock.bias,LinearMap.toAddMonoidHom_coe,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,u.positive]
  rfl

theorem move_eq (j : Fin u.B.m) (x : u.Data) : u.read r a z (u.move j x) =
    AstraPivot.Clock.moved (u.piece r) u.s.val j (u.read r a z x) := by
  rw [read_apply,read_apply,move]
  simpa only [callOn,B,piece,Fin.val_succ] using (u.callOn x j.succ).moved j rfl r a z
end
#print axioms constant
#print axioms positive
#print axioms diagonal_eq
#print axioms move_eq
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
