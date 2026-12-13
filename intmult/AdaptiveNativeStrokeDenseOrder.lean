/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDenseMatrix
import AdaptiveNativeStrokeFunctionOrder

namespace AdaptiveTape.StrokeMinor.LinearRows
open NativeSite.AstraMint NativeLiveFrame.Radices NativeLabelWire FunctionOrder
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

def matrixCode {p : ℕ} {A D : Type} (xs : List A) (ys : List D) (c : D → A → ZMod p) :=
  ys.map fun d => xs.map fun a => (tally p,tally (c d a).val)

theorem denseOrder {I : Type} {R N m p len : I → ℕ} [∀ i, NeZero (p i)] {A D : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (xs : ∀ i, List (A i)) (perm : ∀ i, (xs i).Perm Finset.univ.toList)
    (width : Dom R (fun i => (xs i).length))
    (ys : ∀ i, List (D i)) (height : Dom R (fun i => (ys i).length))
    (coeff : ∀ i, D i → A i → ZMod (p i)) (term : ∀ i, A i → Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => ((xs i).map (fun a => residueBuffer (term i a)),
      matrixCode (xs i) (ys i) (coeff i)))
      (fun i => (ys i).map fun d => residueBuffer (∑ a, coeff i d a • term i a)) := by
  have hn (i : I) : 0 < (xs i).length := by
    rw [(perm i).length_eq,Finset.length_toList,Finset.card_univ]
    exact Fintype.card_pos
  have run := denseMatrix hp hodd hpm hm hlen hn width ys height
    (fun i d j => coeff i d (posEquiv (perm i) j)) (fun i j => term i (posEquiv (perm i) j))
  have convert {X : Type} (i : I) (f : A i → X) :
      (xs i).map f = List.ofFn (fun j => f (posEquiv (perm i) j)) := by
    change _ = List.ofFn (f ∘ (xs i).get)
    rw [← List.map_ofFn,List.ofFn_get]
  unfold matrixCode
  simp only [convert]
  apply run.eq
  intro i
  apply List.map_congr_left
  intro d _
  exact congrArg residueBuffer (Equiv.sum_comp (posEquiv (perm i)) (fun a => coeff i d a • term i a))

#print axioms denseOrder
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
