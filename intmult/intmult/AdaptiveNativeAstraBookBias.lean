/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookAcc
import AdaptiveNativeAstraBookSum

/-! Execute the full bias map on a physical input, using just the original
query tickets, no dense matrix or clock-indexed input data. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open OAI.Computability.IntegerMultiplication Code Bits
open NativeFourier NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} (u : Stroke A)

abbrev shifts := u.B.R
abbrev volume := A.n u.i

def key (q : Fin u.Q) := (A.page u.i).ticket u.s.val q.val

def pair (z : u.Data) := (residueBuffer u.x,residueBuffer z)

def gate (q : Fin u.Q) (z : u.Data) : Step := ⟨u.callOn u.x q,z⟩

abbrev Point (A : Score I) := BookSum.Index (@Q I A) (@Data I A)

theorem diag_one (A : Score I) : Fast (fun a : Point A => a.1.shifts) (fun a => a.1.volume)
    (fun a => (a.1.key a.2.1,a.1.pair a.2.2))
    (fun a => a.1.pair (a.2.2 + a.1.diag a.2.1)) :=
  Step.add_bias.on (fun a : Point A => a.1.gate a.2.1 a.2.2)

theorem diagonal_task (A : Score I) : Fast (@shifts I A) volume
    (fun u => (u.tickets,residueBuffer u.x)) (fun u => residueBuffer u.diagonal) := by
  have m : Dom (@shifts I A) Q :=
    ((Dom.base _).mono (fun u => NativePrice.le_largeR u.B.arity)).add (Dom.const _ 1)
  have h := BookSum.fast (n := @Q I A) (fun u => Nat.succ_pos _) (S := @Data I A)
    key pair diag (fun _ => 0) m (diag_one A)
  have input : Fits (@shifts I A) volume (fun u => (u.tickets,residueBuffer u.x)) :=
    (h.start.easy Easy.fst).pair (h.start.easy Easy.snd.fstCompose)
  have init := Fast.easy input (Easy.fst.pair (Easy.snd.compose Step.reset_easy))
  have p := init.eq (y' := fun u => (List.ofFn u.key,u.pair 0)) (fun u =>
    congrArg (Prod.mk u.tickets) (Step.reset_eq u.x))
  have t := p.thenDo h
  refine (t.thenDo (Fast.easy t.finish Easy.snd)).eq ?_
  intro u; exact congrArg residueBuffer (zero_add u.diagonal)
end
#print axioms diag_one
#print axioms diagonal_task
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
