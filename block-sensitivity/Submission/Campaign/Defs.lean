/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE.
   Coupled target/guard construction and labeling infrastructure adapted from the
   prove2.me SensitivityCampaign (Robin Kothari, yousofy, and collaborators;
   see NOTICE for provenance). -/
import Mathlib

namespace Coupled2144

namespace OAI

noncomputable section
open scoped Classical

namespace Paper320

/-- Flip exactly the coordinates belonging to the specified block. -/
def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- The ordinary number of sensitive individual input coordinates. -/
def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

/-- Maximum ordinary sensitivity over all Boolean inputs. -/
def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

/-- Maximum size of a family of disjoint nonempty sensitive blocks at an input. -/
def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

/-- Maximum block sensitivity over all Boolean inputs. -/
def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

end Paper320

end

end OAI

namespace SensitivityCampaign

/-- The campaign exponent predicate (prove2.me `Def_SensitivityCampaign`). -/
def AchievesExponent (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ S : ℕ, 2 ≤ S →
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      S ≤ OAI.Paper320.sensitivity f ∧
      (OAI.Paper320.sensitivity f : ℝ) ^ (a - ε) ≤
        (OAI.Paper320.blockSensitivity f : ℝ)

end SensitivityCampaign


end Coupled2144
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
