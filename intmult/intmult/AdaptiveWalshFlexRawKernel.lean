/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFixedKernel

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
variable {n d m h c a : ℕ}

structure Matches (out : Bool) (u : Cut d h c) (V : Coordinates a d m)
    (T R : FreeEnd a (h+h) (c+c) (m+m)) : Prop where
  alt : T.alt = V.trans (regroupFree m out u)
  phase_eq : T.altPhase = phase V
  base : R.base = T.base
  slots : R.slots = T.slots
  ref : R.refPhase = T.refPhase

theorem matches_kernel (B : Bilinear d) (e : ∀ x y, B x y = x ⬝ᵥ y)
    (u : Cut d h c) (v : Cut d c h) (dim : h+c = d)
    (dual : ∀ x y, B x y = (u x).1 ⬝ᵥ (v y).2 + (u x).2 ⬝ᵥ (v y).1)
    (U V : Coordinates n d m)
    (T R : FreeEnd n (c+c) (h+h) (m+m)) (S L : FreeEnd n (h+h) (c+c) (m+m))
    (t : Matches true v V T R) (s : Matches false u U S L) :
    R.back.mat * (R.fourier * ((FreeEnd.bridge T S).mat * L.fourier)) * L.front.mat =
    Charged.transfer B d V U :=
  fixed_kernel B e u v dim dual U V T R S L t.alt s.alt t.phase_eq s.phase_eq
    t.base t.slots t.ref s.base s.slots s.ref

#print axioms matches_kernel
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
