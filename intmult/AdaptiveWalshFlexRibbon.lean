/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSpread

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space KernelScaleSpectator
open WalshGeneratedPhysical VisitSplice AstraWeighted Expand
noncomputable section
set_option maxHeartbeats 470000

abbrev Rulers := Tally × Tally

def rulers (P : Parent) : Rulers := (tally (walshShiftCount P.k),tally P.s.suff)
def ribbon (P : Parent) := (tally (blocks P),List.replicate (labelWidth P.k) (rulers P))

theorem volume_dims (P : Parent) :
    0 < blocks P ∧ 0 < labelWidth P.k ∧ 0 < walshShiftCount P.k ∧
    labelWidth P.k * breadth P ≤ extent P ∧ blocks P ≤ extent P ∧ extent P ≤ P.volume := by
  have g : 1 ≤ blocks P := le_max_left ..
  have l : 0 < labelWidth P.k := by unfold labelWidth; positivity
  have w : 0 < walshShiftCount P.k := by unfold walshShiftCount; positivity
  refine ⟨g,l,w,?_,?_,(Nat.le_mul_of_pos_right _ (show 0 < 384*P.k+24 by omega)).trans (Nat.le_succ _)⟩
  · rw [shapeFlags]; exact Nat.le_mul_of_pos_left _ g
  · rw [shapeFlags]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos l (breadth_pos _))

theorem ruler_size (P : Parent) : size (rulers P) ≤ 7*breadth P := by
  have w := (volume_dims P).2.2.1
  have b := P.s.suff_pos
  have n : 0 < points P := Nat.two_pow_pos _
  have t := Nat.le_mul_of_pos_right (walshShiftCount P.k) (Nat.mul_pos n b)
  have u := (Nat.le_mul_of_pos_left P.s.suff n).trans (Nat.le_mul_of_pos_left _ w)
  simp only [rulers,size_prod,size_tally,tally_length,breadth_eq]; omega

theorem ribbon_size (P : Parent) : size (ribbon P) ≤ 14*(P.volume+1) := by
  obtain ⟨_,_,_,l,g,v⟩ := volume_dims P
  have a := Nat.mul_le_mul_left (labelWidth P.k) (show size (rulers P)+1 ≤ 8*breadth P by
    have := ruler_size P; have := breadth_pos P; omega)
  rw [Nat.mul_left_comm] at a
  have := Expand.copies (labelWidth P.k) (rulers P)
  simp only [ribbon,size_prod,size_tally,tally_length]; omega

theorem row_size (P : Parent) (s : Chart P.k) (j : Fin (labelWidth P.k)) :
    walshShiftCount P.k * P.s.suff * size (signRow P s j) ≤ 3*breadth P := by
  have h : size (signRow P s j) ≤ 3*points P := by
    have z : 0 < points P := Nat.two_pow_pos _
    rw [signRow,size_word,List.length_ofFn]; unfold points at *; omega
  rw [breadth_eq]
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem packet_size (P : Parent) (s : Chart P.k) (j : Fin (labelWidth P.k)) :
    size (rulers P,signRow P s j) ≤ 11*breadth P := by
  have pos := Nat.mul_pos (volume_dims P).2.2.1 P.s.suff_pos
  have a := (Nat.le_mul_of_pos_left _ pos).trans (row_size P s j)
  have := ruler_size P
  have := breadth_pos P
  rw [size_prod]; dsimp only; omega

theorem flat_size (P : Parent) (s : Chart P.k) :
    blocks P * size (List.ofFn (spread P s)).flatten ≤ 3*P.volume := by
  have len : (List.ofFn (spread P s)).flatten.length = labelWidth P.k * breadth P := by
    simp only [List.length_flatten,List.ofFn_eq_map,List.map_map,Function.comp_def,spread_length,
      List.map_const',List.sum_replicate_nat,List.length_finRange]
  have one := (volume_dims P).2.2.2.2.1
  have two := (volume_dims P).2.2.2.2.2
  have eq := shapeFlags P
  rw [size_word,len]; ring_nf at eq ⊢; omega

#print axioms flat_size
#print axioms ribbon_size
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
