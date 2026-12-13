/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTriangle

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000
variable {I A X : Type} [Codec A] [Codec X] {R N W : I → ℕ} {x : I → X}

private theorem cost (w : ℕ) (l : List A) :
    costSum (fun z : Tally × A => (z.1.length+1)*size z.2)
      ((List.replicate l.length (tally w)).zip l) ≤ (w+1)*size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,costSum_cons,size_cons,tally_length]
    simp only; rw [Nat.mul_add,Nat.mul_add]; omega

omit [Codec A] in
private theorem copies (w : ℕ) (l : List A) :
    ((List.replicate l.length (tally w)).zip l).map
      (fun z => List.replicate z.1.length z.2) = l.map (List.replicate w) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.map_cons,List.map_cons,ih,tally_length]

theorem widen {l : I → List A} (hl : Fast R N x l)
    (hw : Fast R N x (fun i => tally (W i)))
    (c : Cost R N (fun i => W i * size (l i))) :
    Fast R N x (fun i => (l i).map (List.replicate (W i))) := by
  have len : Fast R N x (fun i => tally (l i).length) := by
    refine (hl.thenDo (Fast.easy hl.finish Easy.identity.ruler)).eq ?_
    intro i; simp [tally,ruler,List.map_const']
  have m := Fast.lengths len hw (c.mono (fun i => by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (duration _).le))
  have h := zip m hl (fun i => List.length_replicate)
  have c' : Cost R N (fun i => (W i+1)*size (l i)) := by
    simp only [Nat.succ_mul]; exact c.add hl.finish
  have u := h.thenDo (Fast.task h.finish ((Cost.add h.finish c').mono
    (fun i => Nat.add_le_add_left (cost (W i) (l i)) _))
    ((Computes.mapping (Code.generate (X := A))).on (fun i => (List.replicate (l i).length
      (tally (W i))).zip (l i))))
  exact u.eq (fun _ => copies _ _)

theorem flatten {l : I → List (List A)} (hl : Fast R N x l) : Fast R N x (fun i => (l i).flatten) :=
  hl.thenDo (Fast.easy hl.finish Easy.flatten)

omit [Codec A] in
theorem factor {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : 1 + p * (1 + q * (3 + 1) + 1) ≤ 7*(p*q) := by
  have h := Nat.le_mul_of_pos_right p hq; nlinarith

theorem rawSize (l g : ℕ) (hg : 0 < g) (hl : 0 < l) :
    size (((List.ofFn (fun i : Fin l => List.ofFn (cmp i))).map (List.replicate g)).flatten.flatten)
      ≤ 5 * (l * (g * l)) := by
  let r := (List.ofFn (fun i : Fin l => List.ofFn (cmp i))).map (List.replicate g)
  have h : ∀ a ∈ r.flatten, a.length = l := by
    intro a ha; obtain ⟨y,hy,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    rw [(List.mem_replicate.mp ha).2,List.length_ofFn]
  have h' : ∀ a ∈ r, a.length = g := by
    intro a ha; obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; exact List.length_replicate
  refine (sizeList r.flatten.flatten (B := 3) (fun z _ => le_rfl)).trans ?_
  rw [flat_length h,flat_length h',show r.length = l by simp [r],Nat.mul_assoc l g l]
  have := Nat.mul_pos hl (Nat.mul_pos hg hl); omega

#print axioms widen
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
