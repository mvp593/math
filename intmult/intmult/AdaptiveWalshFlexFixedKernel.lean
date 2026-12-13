/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCutKernel

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
variable {n d m h c : ℕ}

theorem ends_eq {s : ℕ} (a b : FreeEnd n h c s)
    (e : a.base = b.base) (f : a.slots = b.slots) (g : a.refPhase = b.refPhase) :
    a.front = b.front ∧ a.back = b.back ∧ a.fourier = b.fourier := by
  unfold FreeEnd.front FreeEnd.back FreeEnd.fourier FreeEnd.wire
  rw [e,f,g]; exact ⟨rfl,rfl,rfl⟩

theorem fixed_kernel (B : Bilinear d) (e : ∀ x y, B x y = x ⬝ᵥ y)
    (u : Cut d h c) (v : Cut d c h) (dim : h+c = d)
    (dual : ∀ x y, B x y = (u x).1 ⬝ᵥ (v y).2 + (u x).2 ⬝ᵥ (v y).1)
    (U V : Coordinates n d m)
    (T R : FreeEnd n (c+c) (h+h) (m+m)) (S L : FreeEnd n (h+h) (c+c) (m+m))
    (t : T.alt = V.trans (regroupFree m true v)) (s : S.alt = U.trans (regroupFree m false u))
    (tp : T.altPhase = phase V) (sp : S.altPhase = phase U)
    (a : R.base = T.base) (b : R.slots = T.slots) (g : R.refPhase = T.refPhase)
    (i : L.base = S.base) (j : L.slots = S.slots) (k : L.refPhase = S.refPhase) :
    R.back.mat * (R.fourier * ((FreeEnd.bridge T S).mat * L.fourier)) * L.front.mat =
    Charged.transfer B d V U := by
  obtain ⟨_,tb,tf⟩ := ends_eq R T a b g
  obtain ⟨sf,_,sg⟩ := ends_eq L S i j k
  rw [tb,sf,tf,sg]
  exact Matrix.ext (cut_kernel B e u v dim dual U V T S t s tp sp)

#print axioms fixed_kernel
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
