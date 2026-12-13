/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMap

/-! Binary spectator products. A reached accumulator is written at a
uniform width obtained by flattening the input tallies, without ever
expanding their product in the small work arena. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
set_option maxHeartbeats 800000
variable {I J : Type} {r : Regime I} {s : Regime J} {u : J → I}

theorem Access.fig (a : Access r s u) {f : I → ℕ} (h : Figure r f) :
    Figure s (fun j => f (u j)) := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,a.has h,fun _ => e _⟩

private theorem lenFlat (l : List ℕ) : (l.map tally).flatten.length = l.sum := by
  induction l <;> simp [*]

private theorem taken (l : List ℕ) (n : ℕ) : (l.take n).prod ≤ 2 ^ l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp; exact Nat.one_le_pow _ _ (by decide)
    | succ j =>
      rw [List.take_succ_cons,List.prod_cons,List.sum_cons,pow_add]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (ih j)

private theorem nextTake (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    (l.take (j+1)).prod = (l.take j).prod * l[j] := by
  rw [List.take_add_one,List.getElem?_eq_getElem hj,List.prod_append]; simp

theorem binaryProduct {l : I → List ℕ} (h : r.Has (fun i => (l i).map tally)) :
    Figure r (fun i => (l i).prod) := by
  have n : Realizes r (fun i => (l i).length) := by simpa only [List.length_map] using hlen h
  let w i := (l i).sum + 1
  have hw : Realizes r w := by simpa only [lenFlat] using (hlen (flat h)).plus (Realizes.fix 1)
  let v i j := ((l i).take j).prod
  have hv (i : I) (j : ℕ) : v i j < 2 ^ w i := (taken (l i) j).trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _))
  let x i j := phrase (w i) (v i j)
  have e i j : value (x i j) = v i j := value_phrase (hv i j)
  have all : r.Has (fun i => x i (l i).length) := by
    refine run n x ?_ ?_ ?_
    · exact (show Figure r (fun i => v i 0) from Figure.natural 1).phrase_ hw (fun _ => hv _ _)
    · refine ((((Dom.const _ 2).mul (diameter _ hw)).add (Dom.const _ 1)).map _).mono ?_
      intro k; simp only [x,size_word,phrase_length]; exact le_rfl
    intro J s u a j hj hJ hh
    have curr : Figure s (fun k => v (u k) (j k)) := ⟨_,hh,fun _ => e _ _⟩
    have factor := Figure.of_spoken (toNum (atList (a.has h) hJ hj))
    have nxt : Figure s (fun k => v (u k) (j k+1)) := by
      convert curr.multiplied factor using 1
      funext k; exact nextTake _ _ (hj k)
    exact nxt.phrase_ (a.num hw) (fun _ => hv _ _)
  exact ⟨_,all,fun i => by rw [e]; simp [v]⟩

#print axioms binaryProduct
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
