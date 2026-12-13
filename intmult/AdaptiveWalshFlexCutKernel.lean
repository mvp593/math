/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreeIdentity
import AdaptiveWalshFlexRegroup

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization SynchronizedPair
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {n d m h c : ℕ}

theorem cut_kernel (B : Bilinear d) (e : ∀ x y, B x y = x ⬝ᵥ y)
    (u : Cut d h c) (v : Cut d c h) (dim : h+c = d)
    (dual : ∀ x y, B x y = (u x).1 ⬝ᵥ (v y).2 + (u x).2 ⬝ᵥ (v y).1)
    (U V : Coordinates n d m)
    (T : FreeEnd n (c+c) (h+h) (m+m)) (S : FreeEnd n (h+h) (c+c) (m+m))
    (t : T.alt = V.trans (regroupFree m true v)) (s : S.alt = U.trans (regroupFree m false u))
    (tp : T.altPhase = phase V) (sp : S.altPhase = phase U) (y x : Bits n) :
    (T.back.mat * (T.fourier * ((FreeEnd.bridge T S).mat * S.fourier)) * S.front.mat) y x =
    primeCommonKernel binaryRoot B 1 d (V y) (U x) := by
  rw [FreeEnd.exact_kernel,kernel B e,tp,sp]
  have dual' (a b : Bits d) : a ⬝ᵥ b = (v b).2 ⬝ᵥ (u a).1 + (u a).2 ⬝ᵥ (v b).1 := by
    rw [← e,dual,dotProduct_comm (u a).1]
  have p : FreeEnd.pairing T S y x =
      (flatten d m true (V y)).1 ⬝ᵥ (flatten d m false (U x)).1 := by
    rw [FreeEnd.pairing,t,s]
    exact (divide_dot u v dual' (flatten d m false (U x)).1 (flatten d m true (V y)).1).symm
  rw [p,t,s,show c+c+(h+h) = d+d by omega]
  rfl

#print axioms cut_kernel
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
