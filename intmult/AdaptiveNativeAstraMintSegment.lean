/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSpeed

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000
variable {I X A : Type} [Codec X] [Codec A]
  {R N n w : I → ℕ} {x : I → X}

namespace Fast

theorem replicate {y : I → A} (hn : Fast R N x (fun i => tally (n i))) (hy : Fast R N x y)
    (hc : Cost R N (fun i => (n i + 1)*size (y i))) :
    Fast R N x (fun i => List.replicate (n i) (y i)) := by
  let u := fun i => (tally (n i),y i)
  have hu : Fast R N x u := hn.pair hy
  have h : Cost R N (fun i => ((u i).1.length+1)*size (u i).2) := by
    simpa only [u,tally_length] using hc
  have h' : Fast R N u (fun i => List.replicate (u i).1.length (u i).2) :=
    task hu.finish h ((Code.generate (X := A)).on u)
  exact (hu.thenDo h').eq (fun i => by simp only [u,tally_length])

theorem lengths (hn : Fast R N x (fun i => tally (n i))) (hw : Fast R N x (fun i => tally (w i)))
    (hp : Cost R N (fun i => n i * w i)) :
    Fast R N x (fun i => List.replicate (n i) (tally (w i))) := by
  refine replicate hn hw ((((hp.times 2).add hn.finish).add hw.finish).mono ?_)
  intro i; simp only [size_tally,tally_length,Nat.succ_mul]; nlinarith

theorem chunks (hn : Fast R N x (fun i => tally (n i))) (hw : Fast R N x (fun i => tally (w i)))
    (hp : Cost R N (fun i => n i * w i)) (l : I → List (List A))
    (size : ∀ i, (l i).length = n i) (width : ∀ i y, y ∈ l i → y.length = w i)
    (hl : Fast R N x (fun i => (l i).flatten)) : Fast R N x l := by
  have h := (lengths hn hw hp).pair hl
  refine (h.thenDo (easy h.finish Piecework.easy.fstCompose)).eq ?_
  intro i
  have hd : (l i).map (tally ∘ List.length) = List.replicate (n i) (tally (w i)) := by
    rw [← size i,← List.map_const']
    apply List.map_congr_left; intro y hy; simp only [Function.comp_apply,width i y hy]
  rw [← hd, Piecework.prescribed]

end Fast

theorem flat_length {l : List (List A)} {w : ℕ} (h : ∀ x ∈ l, x.length = w) :
    l.flatten.length = l.length * w := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatten_cons,List.length_append,h _ List.mem_cons_self,
      ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)),List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Recover an exact two-level partition, uniformly from three tallies. -/
theorem segment {p q t : I → ℕ}
    (hp : Fast R N x (fun i => tally (p i))) (hq : Fast R N x (fun i => tally (q i)))
    (hpq : Fast R N x (fun i => tally (p i*q i))) (ht : Fast R N x (fun i => tally (t i)))
    (hpqt : Cost R N (fun i => p i*q i*t i))
    (l : I → List (List (List A))) (hl : ∀ i, (l i).length = p i)
    (hlq : ∀ i r, r ∈ l i → r.length = q i)
    (hlt : ∀ i r, r ∈ l i → ∀ a ∈ r, a.length = t i)
    (hx : Fast R N x (fun i => (l i).flatten.flatten)) : Fast R N x l := by
  have hs : Cost R N (fun i => p i*q i) := Cost.mono hpq.finish (fun i => by
    rw [size_tally,tally_length]; omega)
  refine Fast.chunks hp hq hs l hl hlq (Fast.chunks hpq ht hpqt (fun i => (l i).flatten) ?_ ?_ hx)
  · intro i; rw [flat_length (hlq i),hl]
  intro i a ha; obtain ⟨r,hr,ha⟩ := List.mem_flatten.mp ha
  exact hlt i r hr a ha

#print axioms segment
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
