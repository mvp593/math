/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment
import OAI.Computability.NearSquareRoot.InterchangeSpectralRuns

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000
variable {I A X Y : Type} [Codec A] [Codec X] [Codec Y] {R N L : I → ℕ} {x : I → X}

theorem zip {a : I → List A} {b : I → List Y} (ha : Fast R N x a) (hb : Fast R N x b)
    (e : ∀ i, (a i).length = (b i).length) : Fast R N x (fun i => (a i).zip (b i)) := by
  have h := ha.pair hb
  exact h.thenDo (Fast.task h.finish h.finish (Code.zip_spec.on (fun i => ⟨(a i,b i),e i⟩)))

abbrev Flag := Bool × Bool

def cmp {L : ℕ} (i j : Fin L) : Flag := (decide (i < j),decide (j < i))

def draw (z : Tally × Tally) : List Flag :=
  fill (false,true) z.1 ++ (false,false) :: fill (true,false) z.2

theorem draw_easy : Easy draw := by unfold draw; fun_prop

theorem draw_eq {l : ℕ} (i : Fin l) :
    draw (tally i.val,tally (l-1-i.val)) = List.ofFn (cmp i) := by
  simp only [draw,fill_eq,tally_length]
  apply List.ext_getElem (by simp; omega)
  intro j hj hj'
  rw [List.getElem_ofFn,cmp]
  rcases lt_trichotomy j i.val with h|h|h
  · rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
    simp [Fin.lt_def,h,Nat.not_lt_of_le h.le]
  · subst j
    rw [List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i.val ≠ 0 by omega)
    simp only [hd,List.getElem_cons_succ,List.getElem_replicate]
    simp [Fin.lt_def,h,Nat.not_lt_of_le h.le]

theorem draw_all (l : ℕ) :
    ((Iter.lineup (tally l)).zip (Iter.lineup (tally l)).reverse).map draw =
      List.ofFn (fun i : Fin l => List.ofFn (cmp i)) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_zip,List.getElem_reverse,List.getElem_ofFn,
    Iter.sizeup,tally_length]
  simp only [Iter.lineup,List.getElem_ofFn]
  exact draw_eq ⟨j,by simpa using hj'⟩

theorem square (h : Fast R N x (fun i => tally (L i)))
    (hs : Cost R N (fun i => L i * L i)) :
    Fast R N x (fun i => List.ofFn (fun j : Fin (L i) => List.ofFn (cmp j))) := by
  have ha : Fast R N x (fun i => Iter.lineup (tally (L i))) := by
    refine h.thenDo (Fast.task h.finish ((hs.add h.finish).mono ?_) (SpectralRuns.enumerate_ranks.on _))
    intro i; simp only [size_tally,tally_length]; exact le_of_eq (by ring)
  have hb := zip ha (ha.thenDo (Fast.easy ha.finish Easy.reverse)) (fun i => List.length_reverse.symm)
  exact (hb.thenDo (Fast.easy hb.finish (Easy.mapping draw_easy))).eq (fun i => draw_all _)

#print axioms square
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
