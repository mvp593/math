/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRoll
import AdaptiveNativeAstraMintPulse

/-! Inner loop: initialize a canonical zero collecting register, visit
each query ticket in order, then project the collecting register. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} {E : I → ℕ} {t : Beat A → List Packet}

def inner (A : Score I) (E : I → ℕ) (i : I) := ((A.b i).m+1)*(E i+1)

def series (t : Beat A → List Packet) (u : Stroke A) := u.path.schedule.flatMap t

def runRow (A : Score I) (E : I → ℕ) (t : Beat A → List Packet) :=
  Ribbon (fun u : Stroke A => A.inner E u.i) (fun u => (u.tickets,u.initial)) Stroke.final (series t)

theorem conduct (h : Plays A E t) : runRow A E t := by
  let F := fun u : Stroke A => A.inner E u.i
  have g : Ribbon (C E) (fun v : Beat A => (v.ticket,v.source)) Beat.target t := h
  have paid : NativeAstraChart.Fits F (fun u => Code.size u.path.finish) := by
    obtain ⟨K,k⟩ := g.start
    refine ⟨K,fun u => ?_⟩
    let v := u.tag u.result ⟨0,Nat.succ_pos _⟩
    have le : C E v ≤ F u := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    refine le_trans ?_ ((k v).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))
    change Code.size v.source ≤ Code.size (v.ticket,v.source)
    rw [size_prod (v.ticket,v.source)]; dsimp; omega
  have cost : NativeAstraChart.Fits F (fun u => u.path.schedule.length*(E u.i+1)) := by
    simp_rw [Stroke.length]; exact NativeAstraChart.Fits.budget F
  have r := g.roll (D := fun u : Stroke A => E u.i) Stroke.path
    (fun u v hv => (congrArg E (Stroke.parent u hv)).le) cost paid
  have b : NativeAstraChart.Fits F (fun u => Code.size (u.tickets,u.initial)) := by
    refine r.start.mono ?_
    intro u; rw [Stroke.script]; simp only [size_prod,Stroke.initial]
    change _ ≤ Code.size u.tickets + Code.size (u.store 0) + 1
    simp only [Stroke.store,size_prod]; omega
  let f : List Ticket × SoloState → List Ticket × PairState := fun z => (z.1,z.2.1,Step.reset z.2.2)
  have easy : Easy f := Easy.fst.pair (Easy.snd.fstCompose.pair (Easy.snd.sndCompose.compose Step.reset_easy))
  have start := r.pre f easy b (by
    intro u; simp only [f,Stroke.initial,Step.reset_eq,Stroke.script]; rfl)
  exact start.post (fun z : PairState => (z.1,z.2.2)) (by fun_prop)

#print axioms conduct
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
