/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexForms

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode Space KernelScaleSpectator
open WalshGeneratedPhysical VisitSplice AstraWeighted Expand
open private idx regroup from AdaptiveWalshVisitBank
open private inner_eq from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 480000
variable (P : Parent) (s : Chart P.k)

abbrev points := 2^(A P.k*(2*H P.k P.s))

def signRow (j : Fin (labelWidth P.k)) := List.ofFn fun n =>
  decide ((s ((label P.k).symm j)).sign ((active P.k P.s).symm n) ≠ 1)

def spread (j : Fin (labelWidth P.k)) := expand (walshShiftCount P.k) P.s.suff (signRow P s j)

theorem breadth_eq : breadth P = walshShiftCount P.k * (points P * P.s.suff) :=
  congrArg _ (inner_eq _ _ P.hl)

theorem spread_length (j : Fin (labelWidth P.k)) : (spread P s j).length = breadth P := by
  rw [spread,length_expand,signRow,List.length_ofFn,breadth_eq]

private theorem at_point (g : Fin (blocks P)) (j : Fin (labelWidth P.k))
    (c : Fin (breadth P)) : (spread P s j)[c.val]? =
      some (negative (P:=P) s (idx (shapeFlags P) g (idx rfl j c))) := by
  obtain ⟨⟨b,t⟩,rfl⟩ := (finProdFinEquiv (m:=walshShiftCount P.k) (n:=cells P)).surjective c
  obtain ⟨l,rfl⟩ := (label P.k).surjective j
  obtain ⟨⟨z,u⟩,rfl⟩ := (cell P.k P.s P.hl).surjective t
  have pos : idx (shapeFlags P) g (idx rfl (label P.k l) (finProdFinEquiv (b,cell P.k P.s P.hl (z,u)))) =
      physical P (b,placeRank P ((g,l),z,u)) := by
    apply Fin.ext
    change g.val * (labelWidth P.k * breadth P) + ((label P.k l).val * breadth P +
      ((cell P.k P.s P.hl (z,u)).val + cells P * b.val)) =
      (physical P (b,finProdFinEquiv (finProdFinEquiv (g,label P.k l),cell P.k P.s P.hl (z,u)))).val
    rw [physical_val]
    change _ = (((label P.k l).val + labelWidth P.k * g.val) * walshShiftCount P.k + b.val) * cells P + _
    unfold breadth; ring
  rw [pos]
  simp only [negative,Equiv.symm_apply_apply]
  have get : (signRow P s (label P.k l))[(active P.k P.s z).val]? = some (decide ((s l).sign z ≠ 1)) := by
    rw [List.getElem?_eq_getElem (by rw [signRow,List.length_ofFn]; exact (active P.k P.s z).isLt)]
    simp only [signRow,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
  have val := expand_get b.isLt get u.isLt
  change (spread P s (label P.k l))[(cell P.k P.s P.hl (z,u)).val + cells P*b.val]? = _
  have same : (cell P.k P.s P.hl (z,u)).val + cells P*b.val =
      b.val*((signRow P s (label P.k l)).length*P.s.suff)+(active P.k P.s z).val*P.s.suff+u.val := by
    rw [cell_val,signRow,List.length_ofFn,cells,inner_eq _ _ P.hl]; ring
  rw [same]; exact val

theorem mask_eq : mask P s = ringStrip (blocks P) (List.ofFn (spread P s)).flatten := by
  rw [mask,← regroup (shapeFlags P)]
  have e (g : Fin (blocks P)) : (List.ofFn fun j => negative (P:=P) s (idx (shapeFlags P) g j)) =
      (List.ofFn (spread P s)).flatten := by
    rw [← regroup (show labelWidth P.k * breadth P = labelWidth P.k * breadth P from rfl),← List.ofFn_eq_map]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    apply List.ext_getElem
    · rw [List.length_ofFn,spread_length]
    intro i hi hj
    rw [List.getElem_ofFn]
    have v := at_point P s g j ⟨i,by simpa using hi⟩
    rw [List.getElem?_eq_getElem hj] at v
    exact (Option.some.inj v).symm
  simp only [e,List.map_const',List.length_finRange,ringStrip]

#print axioms mask_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
