/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSpot
import AdaptiveNativeAstraMintConcert

/-! Actual physical launch from the ready clock, with *all* local
polynomial exponents selected before the growth parameter. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeAstraChart.Slab.Setup NativeFourier
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

open NativePairLoop.Path NativeLarge

theorem stages_pos (B : NativeFourier.Batch) : 0 < B.stages := by
  obtain ⟨hv,_,_⟩ := large_predictor_bounds B.arity (fun _ => 0) 0
  unfold NativeFourier.Batch.stages
  rw [Formula.stageLen_eq_grade_of_valid _ hv]
  exact Formula.grade_pos _

theorem live {I : Type} {A : Score I} {E : I → ℕ} {t} (h : A.Replies E t) : A.Live E := by
  unfold Score.Replies at h
  obtain ⟨K,k⟩ := h.start
  intro x
  refine ⟨K,fun i => ?_⟩
  let v : Score.Beat A := ⟨⟨i,⟨0,stages_pos _⟩,x i⟩,⟨0,Nat.succ_pos _⟩,x i⟩
  refine le_trans ?_ (k v)
  change Code.size (A.context i,residueBuffer (x i)) ≤
    Code.size (A.context i,tally 0,residueBuffer (x i))
  simp only [size_prod]; omega

theorem launch : ∃ a, ∀ {k r : ℕ} (L : Ready k r), a ≤ r →
    ∀ t : Score.Beat (score L) → List Packet,
    (score L).Replies (scale (parameter := r)) t → (score L).PlaysAll (Entry.allowance r) t := by
  obtain ⟨b,hb⟩ := update
  obtain ⟨c,hc⟩ := issue
  refine ⟨b+c+11,?_⟩
  intro k r L h t u
  have s : (score L).Scheduled (budget r c) := hc L
  exact Score.launch (hb L) s u (live u) (mono (Nat.le_add_right b c)) (mono (Nat.le_add_left c b))
    (grow (b+c)) (absorbed L h)

#print axioms live
#print axioms launch
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
