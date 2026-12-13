/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSeries
import AdaptiveNativeAstraMintStages

/-! The complete nested program, including schedule production. Only one
exchange is requested per reached query; no invocation is replayed. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} {E : I → ℕ} {t : Beat A → List Packet}

abbrev Family (A : Score I) := (i : I) → A.Data i

def outer (A : Score I) (E : I → ℕ) (i : I) := ((A.b i).stages+1)*(A.inner E i+1)

def trace (A : Score I) (t : Beat A → List Packet) (x : A.Family) (i : I) :=
  (A.motions i (x i)).schedule.flatMap (series t)

def start (A : Score I) (x : A.Family) (i : I) := A.keep i (x i)

def endState (A : Score I) (x : A.Family) (i : I) :=
  A.keep i ((A.b i).sweep (A.size i) (x i))

def Scheduled (A : Score I) (E : I → ℕ) :=
  NativeAstraChart.Pass E A.context (fun i => (A.page i).stages)

theorem le_outer (A : Score I) (E : I → ℕ) (i : I) : E i ≤ A.outer E i :=
  (((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans
    (Nat.le_succ (A.inner E i))).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem perform (h : Plays A E t) (s : Scheduled A E) (x : A.Family)
    (hx : NativeAstraChart.Fits E (fun i => Code.size (A.start x i)))
    (hy : NativeAstraChart.Fits E (fun i => Code.size (A.endState x i))) :
    Ribbon (A.outer E) (A.start x) (A.endState x) (A.trace t x) := by
  let p := fun i => A.motions i (x i)
  let F := A.outer E
  have pay : NativeAstraChart.Fits F (fun i => Code.size (p i).finish) := by
    obtain ⟨K,k⟩ := hy
    exact ⟨K,fun i => (k i).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_outer A E i)))⟩
  have len : NativeAstraChart.Fits F (fun i => (p i).schedule.length*(A.inner E i+1)) := by
    refine (NativeAstraChart.Fits.budget F).mono ?_
    intro i; unfold p; rw [count]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have g : Ribbon (fun u : Stroke A => A.inner E u.i) (fun u => (u.tickets,u.initial)) Stroke.final (series t) :=
    conduct h
  have r := g.roll (D := A.inner E) p (fun i u hu => (congrArg (A.inner E) (A.parent i (x i) hu)).le) len pay
  have a : NativeAstraChart.Pass E (A.start x) (fun i => (A.page i).stages) :=
    (NativeAstraChart.Pass.easy hx Prod.fst Easy.fst).trans s
  have b : NativeAstraChart.Pass E (A.start x) (fun i => ((p i).schedule.map Stroke.tickets,(p i).start)) := by
    refine (a.pair (NativeAstraChart.Pass.easy hx id Easy.identity)).eq ?_
    intro i; unfold p; rw [scripts]; rfl
  exact r.load (BoundedTask.mono b (le_outer A E) (le_outer A E))

#print axioms perform
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
