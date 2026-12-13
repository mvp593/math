/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintLive

/-! Compressed variant: use one reached, metered pivot command per
*pencil stage*, not one full physical exchange for every summand. The
source includes all positive tickets and the constant ticket at index 0. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} {E D F G : I → ℕ} {t : Stroke A → List Packet}

def Rows (A : Score I) (E : I → ℕ) (t : Stroke A → List Packet) :=
  Ribbon (fun u : Stroke A => E u.i) (fun u => (u.tickets,u.initial)) Stroke.final t

def rowTrace (A : Score I) (t : Stroke A → List Packet) (x : A.Family) (i : I) :=
  (A.motions i (x i)).schedule.flatMap t

def AcrossRows (A : Score I) (G : I → ℕ) (t : Stroke A → List Packet) :=
  ∀ x : A.Family, Ribbon G (A.start x) (fun i => (A.endState x i).2) (A.rowTrace t x)

theorem rowLive (h : A.Rows E t) : A.Live E := by
  unfold Rows at h
  obtain ⟨K,k⟩ := h.start
  intro x
  refine ⟨K,fun i => ?_⟩
  let u : Stroke A := ⟨i,⟨0,ReadyMint.stages_pos _⟩,x i⟩
  refine le_trans ?_ (k u)
  change Code.size u.initial ≤ Code.size (u.tickets,u.initial)
  rw [size_prod (u.tickets,u.initial)]; dsimp; omega

theorem compress (rows : A.Rows F t) (s : Scheduled A D)
    (hd : ∀ i, D i ≤ E i) (hf : ∀ i, F i ≤ E i)
    (hp : NativeAstraChart.Fits G (A.outer E)) : A.AcrossRows G t := by
  have h : A.Rows E t := by
    unfold Rows at rows ⊢
    exact rows.reprice ((NativeAstraChart.Fits.budget _).mono (fun u => hf u.i))
  have scheduled : Scheduled A E := BoundedTask.mono s hd hd
  intro x
  let p := fun i => A.motions i (x i)
  let U := A.outer E
  have pay : NativeAstraChart.Fits U (fun i => Code.size (p i).finish) := by
    obtain ⟨K,k⟩ := rowLive h (fun i => (A.b i).sweep (A.size i) (x i))
    exact ⟨K,fun i => (k i).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_outer A E i)))⟩
  have len : NativeAstraChart.Fits U (fun i => (p i).schedule.length*(E i+1)) := by
    refine (NativeAstraChart.Fits.budget U).mono ?_
    intro i; unfold p; rw [count]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have hx := rowLive h x
  unfold Rows at h
  have r := h.roll (D := E) p (fun i u hu => (congrArg E (A.parent i (x i) hu)).le) len pay
  have a : NativeAstraChart.Pass E (A.start x) (fun i => (A.page i).stages) :=
    (NativeAstraChart.Pass.easy hx Prod.fst Easy.fst).trans scheduled
  have b : NativeAstraChart.Pass E (A.start x) (fun i => ((p i).schedule.map Stroke.tickets,(p i).start)) := by
    refine (a.pair (NativeAstraChart.Pass.easy hx id Easy.identity)).eq ?_
    intro i; unfold p; rw [scripts]; rfl
  have run := r.load (x := A.start x) (BoundedTask.mono b (le_outer A E) (le_outer A E))
  exact (run.reprice hp).post Prod.snd Easy.snd

#print axioms compress
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
