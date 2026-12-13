/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRecipe

/-! Sparse recipes for all scalar-preserving stages. The term counts
are genuine incidence counts and minor rank, not dimensions of the
ambient spaces of all possible register functions. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p d K : ℕ} [Fact p.Prime] {L B J H : Type} [DecidableEq L] [Fintype B] [Fintype H]
    (r : B → Rectangle L) (I Y : H → L)

theorem bundle (h₁ : 1 ≤ K) (h : ∀ b, (r b).sources.card ≤ K) :
    Can (p := p) (d := d) K (partialTable (Q := J) r) := by
  apply can
  rintro (v | ⟨j,b⟩) i
  · exact pass (A := L ⊕ J × Endpoint r false) (p := p) (.inl v) i h₁
  · refine line (fun x : (r b).sources => (.inr (j,⟨x.val,b,x.property⟩),i)) (fun _ => 1)
      (by simpa using h b) ?_
    intro X; simp [partialTable,Finset.sum_apply]

theorem mix (M : Matrix H H (ZMod p)) (h₁ : 1 ≤ K) (h : Fintype.card (RankTerm r true I) ≤ K) :
    Can (p := p) (d := d) K (mixTable (Q := J) r I M) := by
  apply can
  rintro (u | ⟨j,t⟩) i
  · exact pass (A := (L ⊕ J × B) ⊕ J × RankTerm r true I) (p := p) (.inl u) i h₁
  · refine line (fun a : RankTerm r true I => (.inr (j,a),i)) (fun a => M t a.1) h ?_
    intro X
    simp only [mixTable,applyRows,Fintype.sum_sigma,Fintype.sum_option,smul_add,Finset.smul_sum,
      Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem scatter (h : Fintype.card H + 1 ≤ K) :
    Can (p := p) (d := d) K (scatterTable (Q := J) r Y) := by
  apply can
  rintro ((v | ⟨j,w⟩) | ⟨j,b⟩) i
  · exact pass (A := (L ⊕ J × B) ⊕ J × RankTerm r false Y) (p := p) (K := K) (.inl (.inl v)) i (by omega)
  · refine line (fun t : H => (.inr (j,⟨t,none⟩),i)) (fun t => if w = Y t then 1 else 0) (by omega) ?_
    intro X
    simp only [scatterTable,Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by by_cases e : w = Y t <;> simp [e]
  · let src : Option H → (L ⊕ J × B) ⊕ J × RankTerm r false Y
      | none => .inl (.inr (j,b))
      | some t => if h : Y t ∈ (r b).sources then .inr (j,⟨t,some ⟨b,h⟩⟩) else .inl (.inr (j,b))
    let c : Option H → ZMod p
      | none => -1
      | some t => if Y t ∈ (r b).sources then 1 else 0
    refine line (fun t => (src t,i)) c (by simpa) ?_
    intro X
    simp only [scatterTable,Pi.sub_apply,Finset.sum_apply,Fintype.sum_option]
    rw [sub_eq_add_neg,add_comm (_ : ZMod p)]
    congr 1
    · apply Finset.sum_congr rfl
      intro t _; by_cases ht : Y t ∈ (r b).sources <;> simp [src,c,ht]
    · simp [src,c]

theorem finish (h : ∀ w, Fintype.card (Incident r true w) + 1 ≤ K) :
    Can (p := p) (d := d) K (finishTable r) := by
  apply can
  intro w i
  refine line (fun t : Option (Incident r true w) => (t.elim (.inl w) (fun a => .inr ⟨w,a⟩),i))
    (fun _ => 1) (by simpa using h w) ?_
  intro X; simp [finishTable,Fintype.sum_option,Finset.sum_apply]
end
#print axioms bundle
#print axioms mix
#print axioms scatter
#print axioms finish
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
