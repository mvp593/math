/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] (A : Matrix L L K) [DecidableEq K] (order : List L)

/-- One step from a located pivot preserves soundness, assuming `grow`
preserves soundness at a nonzero residual and `locate` only returns
such pivots. -/
theorem step_sound_of
    (hp : ∀ n (c : MinorROM.Code L K n), Sound A c →
      ∀ x y, residual A c x y ≠ 0 → Sound A (grow A c x y))
    (hn : ∀ n (c : MinorROM.Code L K n) x y,
      locate A c order = some (x, y) → residual A c x y ≠ 0)
    (s : Σ h, MinorROM.Code L K h) (hs : Sound A s.2) :
    Sound A (step A order s).2 := by
  cases hloc : locate A s.2 order with
  | none =>
      have hstep : step A order s = s := by simp [step, hloc]
      rw [hstep]; exact hs
  | some xy =>
      obtain ⟨x, y⟩ := xy
      have hstep : step A order s = ⟨s.1 + 1, grow A s.2 x y⟩ := by
        simp [step, hloc]
      rw [hstep]
      exact hp s.1 s.2 hs x y (hn s.1 s.2 x y hloc)

theorem step_eq_of_locate_none (s : Σ h, MinorROM.Code L K h)
    (h : locate A s.2 order = none) : step A order s = s := by
  simp [step, h]

theorem iterate_eq_of_step_eq (s : Σ h, MinorROM.Code L K h)
    (h : step A order s = s) (t : ℕ) : (step A order)^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      exact h

theorem loop_sound
    (hp : ∀ n (c : MinorROM.Code L K n), Sound A c →
      ∀ x y, residual A c x y ≠ 0 → Sound A (grow A c x y))
    (hn : ∀ n (c : MinorROM.Code L K n) x y,
      locate A c order = some (x, y) → residual A c x y ≠ 0) :
    ∀ t, Sound A (loop A order t).2 := by
  have gen : ∀ (t : ℕ) (s : Σ h, MinorROM.Code L K h), Sound A s.2 →
      Sound A ((step A order)^[t] s).2 := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih =>
        intro s hs
        rw [Function.iterate_succ_apply']
        exact step_sound_of A order hp hn _ (ih s hs)
  intro t
  simpa [loop] using gen t _ (empty_sound A)

theorem progress_gen : ∀ (t : ℕ) (s : Σ h, MinorROM.Code L K h),
    ((step A order)^[t] s).1 = s.1 + t ∨
      locate A ((step A order)^[t] s).2 order = none := by
  intro t
  induction t with
  | zero => intro s; exact Or.inl (by simp)
  | succ t ih =>
      intro s
      rw [Function.iterate_succ_apply']
      rcases ih s with h | h
      · cases hloc : locate A ((step A order)^[t] s).2 order with
        | none =>
            right
            have hstep : step A order ((step A order)^[t] s) = (step A order)^[t] s :=
              step_eq_of_locate_none A order _ hloc
            rw [hstep]; exact hloc
        | some xy =>
            obtain ⟨x, y⟩ := xy
            left
            have hstep1 : (step A order ((step A order)^[t] s)).1 =
                ((step A order)^[t] s).1 + 1 := by simp [step, hloc]
            omega
      · right
        have hstep : step A order ((step A order)^[t] s) = (step A order)^[t] s :=
          step_eq_of_locate_none A order _ h
        rw [hstep]; exact h

theorem loop_progress : ∀ t,
    (loop A order t).1 = t ∨ locate A (loop A order t).2 order = none := by
  intro t
  rcases progress_gen A order t ⟨0, empty L K⟩ with h | h
  · exact Or.inl (by simpa [loop] using h)
  · exact Or.inr (by simpa [loop] using h)

#print axioms step_sound_of
#print axioms loop_sound
#print axioms loop_progress
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
