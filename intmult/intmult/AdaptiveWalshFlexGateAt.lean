/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPromise
import AdaptiveWalshFlexSignedAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section
set_option maxHeartbeats 470000
variable {X I : Type} {r : Regime X} {t : Regime I} {n : X → ℕ}

def blank (n : ℕ) : Signed n := ⟨LinearEquiv.refl _ _,fun _ => 0⟩

theorem Access.restrict {j : I → X} (a : Access t r j) (p : X → Prop) :
    Access (restrictTo t (fun i => p (j i))) (restrictTo r p) (fun i => ⟨j i.val,i.property⟩) :=
  ⟨fun i => a.scale i.val,(restrict_access t (fun i => p (j i))).get (f:=fun i => r.header (j i)) a.read⟩

theorem SignedAt.gate {p : X → Prop} [DecidablePred p] (test : r.Has (fun i => decide (p i)))
    (u : (i : X) → Signed (n i))
    (yes : SignedAt (restrictTo r p) (n:=fun i => n i.val) (fun i => u i.val))
    (no : ∀ i, ¬p i → u i = blank (n i)) : SignedAt r u := by
  obtain ⟨q,hq,run⟩ := yes
  let form (i : X) : Bilinear (n i) := if h : p i then q ⟨i,h⟩ else 0
  refine ⟨form,?_,?_⟩
  · intro i x
    unfold form
    split
    · rename_i e; exact hq ⟨i,e⟩ x
    · rename_i e; rw [no i e]; rfl
  intro J s j g x y hx hy
  let a := restrict_access s (fun i => p (j i))
  let b := restrict_access s (fun i => ¬p (j i))
  obtain ⟨lin,quad⟩ := run _ (g.restrict p) _ _ (hx.pull a) (hy.pull a)
  have ok := g.get (f:=fun i => decide (p i)) test
  constructor
  · unfold VectorAt
    apply dispatchHas (p:=fun i => p (j i)) ok
    · exact lin
    · have e (i : {i // ¬p (j i)}) := no (j i.val) i.property
      simp only [e]; exact hx.pull b
  · unfold BitAt
    apply dispatchHas (p:=fun i => p (j i)) ok
    · have e (i : {i // p (j i)}) : form (j i.val) = q ⟨j i.val,i.property⟩ := dif_pos i.property
      simp only [e]; exact quad
    · have e (i : {i // ¬p (j i)}) : form (j i.val) = 0 := dif_neg i.property
      simp only [e]; exact BitAt.const _ 0

#print axioms SignedAt.gate
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
