/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSelectMinor

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] [Fintype L] [DecidableEq L] [DecidableEq K]
  {N : ℕ} (A : Matrix L L K) (e : L ≃ Fin N)

def liftCode {n : ℕ} (c : MinorROM.Code (Fin N) K n) : MinorROM.Code L K n :=
  ⟨e.symm ∘ c.row, e.symm ∘ c.col, c.middle⟩

theorem lift_valid {n : ℕ} (c : MinorROM.Code (Fin N) K n)
    (h : MinorROM.valid (A.submatrix e.symm e.symm) c = true) :
    MinorROM.valid A (liftCode e c) = true := by
  obtain ⟨hr,hc,hi,hf⟩ := (MinorROM.valid_iff _ _).mp h
  refine (MinorROM.valid_iff _ _).mpr
    ⟨e.symm.injective.comp hr, e.symm.injective.comp hc, hi, ?_⟩
  ext x y
  obtain ⟨i,rfl⟩ := e.symm.surjective x
  obtain ⟨j,rfl⟩ := e.symm.surjective y
  exact congrArg (fun B : Matrix (Fin N) (Fin N) K => B i j) hf

def run (B : Matrix (Fin N) (Fin N) K) := loop B (List.finRange N) N

theorem run_valid (B : Matrix (Fin N) (Fin N) K) : MinorROM.valid B (run B).2 = true := by
  have h := valid B (List.finRange N) (by simp)
  have hn : Fintype.card (Fin N) = N := Fintype.card_fin _
  exact (congrArg (fun t => MinorROM.valid B (loop B (List.finRange N) t).2) hn).symm.trans h

def indexed : MinorROM.Code L K A.rank :=
  (MinorROM.rank_of_valid A _ (lift_valid A e _ (run_valid (A.submatrix e.symm e.symm)))) ▸
    liftCode e (run (A.submatrix e.symm e.symm)).2

theorem indexed_valid : MinorROM.valid A (indexed A e) = true := by
  have transport {n m : ℕ} (h : n = m) (c : MinorROM.Code L K n) :
      MinorROM.valid A (h ▸ c : MinorROM.Code L K m) = MinorROM.valid A c := by subst m; rfl
  unfold indexed
  rw [transport]
  exact lift_valid A e _ (run_valid _)

#print axioms lift_valid
#print axioms indexed_valid
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
