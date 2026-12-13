/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeStageRoute

/-! # Generic `ZMod p`-linear transport of the actual stage tables

The tables are the literal `Interchange.StageRoute` operations
`partialTable`, `mixTable`, `scatterTable`, `sumQueries` and
`finishTable` (see `build/oai-source/lean/.../InterchangeStageRoute.lean`).
For an arbitrary linear map `φ : E →ₗ[ZMod p] F` between the common
register modules, every table commutes with pointwise application of `φ`.
For `sumQueries` the bias/moved families are transported along explicit
intertwining equalities `φ ∘ bias = bias' ∘ φ` and
`φ ∘ moved j = moved' j ∘ φ`.  Evaluation at one shift coordinate
`Fin n → ZMod p` is the special case `φ = evalProj t`.  All types and
parameters vary; nothing is specialised to a particular size. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeStageOps
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute

variable {L B Q H : Type} [DecidableEq L] [Fintype L] [Fintype B] [Fintype Q]
  [Fintype H] {p : ℕ} [Fact p.Prime] {E F : Type} [AddCommGroup E] [AddCommGroup F]
  [Module (ZMod p) E] [Module (ZMod p) F]
variable (r : B → Rectangle L) (φ : E →ₗ[ZMod p] F)

/-- `partialTable` commutes with a `ZMod p`-linear projection. -/
theorem partialTable_map (data : (L ⊕ (Q × Endpoint r false)) → E)
    (u : L ⊕ (Q × B)) :
    φ (partialTable r data u) = partialTable r (fun v => φ (data v)) u := by
  cases u with
  | inl v => rfl
  | inr jb =>
    obtain ⟨j, b⟩ := jb
    show φ (∑ v : (r b).sources, data (.inr (j, ⟨v.1, b, v.2⟩))) = _
    rw [map_sum]
    rfl

/-- `mixTable` commutes with a `ZMod p`-linear projection; the row matrix
entries act by `ZMod p`-scalars, so `map_smul` is the only extra ingredient. -/
theorem mixTable_map (I : H → L) (M : Matrix H H (ZMod p))
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r true I)) → E)
    (u : (L ⊕ (Q × B)) ⊕ (Q × H)) :
    φ (mixTable r I M data u) = mixTable r I M (fun v => φ (data v)) u := by
  cases u with
  | inl u => rfl
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    show φ (applyRows M (fun k => data (.inr (j, ⟨k, none⟩)) +
      ∑ b : Incident r true (I k), data (.inr (j, ⟨k, some b⟩))) i) = _
    simp only [mixTable, applyRows, map_sum, map_smul, map_add]

/-- `scatterTable` commutes with a `ZMod p`-linear projection. -/
theorem scatterTable_map (J : H → L)
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r false J)) → E)
    (u : (L ⊕ (Q × L)) ⊕ (Q × B)) :
    φ (scatterTable r J data u) = scatterTable r J (fun v => φ (data v)) u := by
  rcases u with (w | jb)
  · rcases w with (v | jw)
    · rfl
    · obtain ⟨j, w⟩ := jw
      show φ (∑ i, if w = J i then data (.inr (j, ⟨i, none⟩)) else 0) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
  · obtain ⟨j, b⟩ := jb
    show φ ((∑ i, if hi : J i ∈ (r b).sources then
        data (.inr (j, ⟨i, some ⟨b, hi⟩⟩)) else 0) - data (.inl (.inr (j, b)))) = _
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- `finishTable` commutes with a `ZMod p`-linear projection. -/
theorem finishTable_map (data : (L ⊕ Endpoint r true) → E) (w : L) :
    φ (finishTable r data w) = finishTable r (fun v => φ (data v)) w := by
  show φ (data (.inl w) + ∑ b : Incident r true w, data (.inr ⟨w, b⟩)) = _
  rw [map_add, map_sum]
  rfl

/-- `sumQueries` commutes with `φ` once the bias family (`A₀`) and the
moved families (`A j`) are intertwined with their transported families
`bias'` and `moved'` along `φ`. -/
theorem sumQueries_map (bias : E →+ E) (moved : Q → E →+ E)
    (bias' : F →+ F) (moved' : Q → F →+ F)
    (hbias : ∀ x, φ (bias x) = bias' (φ x))
    (hmoved : ∀ j x, φ (moved j x) = moved' j (φ x))
    (data : ((L ⊕ (Q × L)) ⊕ (Q × Endpoint r true)) → E)
    (d : L ⊕ Endpoint r true) :
    φ (sumQueries r bias moved data d)
      = sumQueries r bias' moved' (fun v => φ (data v)) d := by
  cases d with
  | inl w =>
    show φ (bias (data (.inl (.inl w))) + ∑ j, moved j (data (.inl (.inr (j, w))))) = _
    rw [map_add, hbias, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hmoved j _
  | inr e =>
    show φ (∑ j, moved j (data (.inr (j, e)))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hmoved j _

/-- Evaluation at a single shift coordinate, as a `ZMod p`-linear map
out of the common register module `Fin n → ZMod p`. -/
def evalProj {n : ℕ} (t : Fin n) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  LinearMap.proj t

theorem evalProj_apply {n : ℕ} (t : Fin n) (x : Fin n → ZMod p) :
    evalProj t x = x t := rfl

/-- Transport of `partialTable` at one shift coordinate. -/
theorem partialTable_eval {n : ℕ} (t : Fin n)
    (data : (L ⊕ (Q × Endpoint r false)) → Fin n → ZMod p) (u : L ⊕ (Q × B)) :
    partialTable r data u t = partialTable r (fun v => data v t) u :=
  partialTable_map r (evalProj t) data u

/-- Transport of `mixTable` at one shift coordinate. -/
theorem mixTable_eval {n : ℕ} (t : Fin n) (I : H → L) (M : Matrix H H (ZMod p))
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r true I)) → Fin n → ZMod p)
    (u : (L ⊕ (Q × B)) ⊕ (Q × H)) :
    mixTable r I M data u t = mixTable r I M (fun v => data v t) u :=
  mixTable_map r (evalProj t) I M data u

/-- Transport of `scatterTable` at one shift coordinate. -/
theorem scatterTable_eval {n : ℕ} (t : Fin n) (J : H → L)
    (data : ((L ⊕ (Q × B)) ⊕ (Q × RankTerm r false J)) → Fin n → ZMod p)
    (u : (L ⊕ (Q × L)) ⊕ (Q × B)) :
    scatterTable r J data u t = scatterTable r J (fun v => data v t) u :=
  scatterTable_map r (evalProj t) J data u

/-- Transport of `finishTable` at one shift coordinate. -/
theorem finishTable_eval {n : ℕ} (t : Fin n)
    (data : (L ⊕ Endpoint r true) → Fin n → ZMod p) (w : L) :
    finishTable r data w t = finishTable r (fun v => data v t) w :=
  finishTable_map r (evalProj t) data w

/-- Transport of `sumQueries` at one shift coordinate, with the bias/moved
intertwining stated pointwise at that coordinate. -/
theorem sumQueries_eval {n : ℕ} (t : Fin n)
    (bias : (Fin n → ZMod p) →+ (Fin n → ZMod p))
    (moved : Q → (Fin n → ZMod p) →+ (Fin n → ZMod p))
    (bias' : ZMod p →+ ZMod p) (moved' : Q → ZMod p →+ ZMod p)
    (hbias : ∀ x, (bias x) t = bias' (x t))
    (hmoved : ∀ j x, (moved j x) t = moved' j (x t))
    (data : ((L ⊕ (Q × L)) ⊕ (Q × Endpoint r true)) → Fin n → ZMod p)
    (d : L ⊕ Endpoint r true) :
    sumQueries r bias moved data d t
      = sumQueries r bias' moved' (fun v => data v t) d :=
  sumQueries_map r (evalProj t) bias moved bias' moved' hbias hmoved data d

#print axioms partialTable_map
#print axioms mixTable_map
#print axioms scatterTable_map
#print axioms finishTable_map
#print axioms sumQueries_map
#print axioms partialTable_eval
#print axioms mixTable_eval
#print axioms scatterTable_eval
#print axioms finishTable_eval
#print axioms sumQueries_eval

end AdaptiveTape.NativeSite.AstraMint.StrokeStageOps
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
