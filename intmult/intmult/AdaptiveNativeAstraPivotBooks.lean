/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotTables
import AdaptiveNativeAstraPivotAccum

/-! A data-independent recipe assignment to every table of the actual
stage. The maximum number of coefficient packets consumed by a single
register invocation is independent of the spectator volume and f. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute StageScript
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {p d m k K : ℕ} [Fact p.Prime] {M A B C : Type}

def Books (K : ℕ) : {A B : Type} → Program M (Vec p d) A B → Type
  | _,_,@Program.table _ _ _ _ _ _ F => Book K p d F
  | _,_,@Program.route _ _ _ _ _ _ _ _ => Unit
  | _,_,.seq s t => Books K s × Books K t

theorem concat {s : Program M (Vec p d) A B} {t : Program M (Vec p d) B C}
    (hs : Nonempty (Books K s)) (ht : Nonempty (Books K t)) : Nonempty (Books K (s.seq t)) := by
  rw [Books]; exact Nonempty.intro (hs.some,ht.some)

theorem route [Fintype A] [Fintype B] (src : B → A) (move : B → M) :
    Nonempty (Books (p := p) (d := d) K (.route src move)) := by rw [Books]; exact ⟨()⟩

theorem table [Fintype A] [Fintype B] {F : (A → Vec p d) → B → Vec p d}
    (h : Can K F) : Nonempty (Books (M := M) K (.table F)) := by rw [Books]; exact h

def width (p k m d : ℕ) [Fact p.Prime] := 1 + Fintype.card (Lbl p k) +
  (Fintype.card (H p k)+1)*(1+incidence p k) + ((m+1)*d)

theorem all (a : Vec p d →+ Vec p d) (b : Fin m → Vec p d →+ Vec p d) :
    Nonempty (Books (width p k m d) (plan p k a b)) := by
  let r := nodeRectangles p k
  let I := (select p k).row
  let K := width p k m d
  have h₁ : 1 ≤ K := by unfold K width; omega
  have h₂ (t) : (r t).sources.card ≤ K := (Finset.card_le_univ _).trans (by change Fintype.card (Lbl p k) ≤ K; unfold K width; omega)
  have hi (w) : Fintype.card (Incident r true w) ≤ incidence p k :=
    hamming_incident_le p k (Fact.out : p.Prime).pos true w
  have h₃ : Fintype.card (RankTerm r true I) ≤ K := by
    refine (card_rankTerm_le r true I hi).trans ?_
    change Fintype.card (H p k) * (1+incidence p k) ≤ K; unfold K width; rw [Nat.succ_mul (Fintype.card (H p k))]; omega
  have h₄ : Fintype.card (H p k) + 1 ≤ K := by
    unfold K width; rw [mul_add (Fintype.card _ + 1),mul_one]; omega
  have h₅ : (Fintype.card (Fin m) + 1) * d ≤ K := by unfold K width; rw [Fintype.card_fin]; omega
  have h₆ (w) : Fintype.card (Incident r true w) + 1 ≤ K := by
    have h := hi w; unfold K width; rw [Nat.succ_mul (Fintype.card (H p k))]; omega
  unfold plan StageRoute.stage partials StageRoute.mix StageRoute.scatter collect
  exact concat
    (concat (concat (concat (concat (route _ _) (route _ _)) (table (bundle r h₁ h₂)))
      (concat (route _ _) (table (Recipe.mix r I _ h₁ h₃))))
      (concat (route _ _) (table (Recipe.scatter r _ h₄))))
    (concat (concat (concat (route _ _) (table (accumulate r a b h₅))) (route _ _))
      (table (finish r h₆)))
end
#print axioms all
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
