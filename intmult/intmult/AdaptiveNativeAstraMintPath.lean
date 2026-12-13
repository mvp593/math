/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintJoin

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 900000

variable {I : Type} {r : Regime I} {p q s : I → ℕ} {f : I → Formula}

theorem pathTape (h : r.Has (fun i => view (p i) (q i) 0 (f i))) (hs : Realizes r s) :
    r.Has (fun i => ((f i).paths (s i) (q i)).map (fun x => x.map (op (p i) 0))) := by
  let g (i : I) (x : Clause) := if Clause.active (s i) x then [x.ops.map (op (p i) 0)] else []
  have hm := mapped (l := fun i => (f i).clauses (q i)) (f := fun i => line (p i) 0)
    (spart (spart (spart h))) g (by
      intro J t u a j _ hj
      have lo := (a.num hs).below (toNum (fpart hj))
      have hi := (a.num hs).below (toNum (fpart (spart hj)))
      convert branch lo (Regime.fixed ([] : List (List Op))) (branch hi
        (single (spart (spart hj))) (Regime.fixed [])) using 1
      funext k; simp only [g,Clause.active,decide_eq_true_eq]; split <;> split <;>
        first | rfl | omega | (split <;> first | rfl | omega))
  convert flat hm using 1
  funext i; unfold paths
  induction (f i).clauses (q i) with
  | nil => rfl
  | cons c l ih => cases e : Clause.active (s i) c <;> simp [e,ih,g]

theorem tileTape (h : r.Has (fun i => view (p i) (q i) 0 (f i))) :
    r.Has (fun i => (tiles (f i)).map (tile 0)) := fpart (spart (spart h))

/-- Locate a decomposition by an actual scan. The search counter advances
until the desired address occurs, then holds that first hit. -/
theorem findTile {l a b : I → List (ℕ × ℕ)} {id w : I → ℕ}
    (h : r.Has (fun i => (l i).map (tile 0))) (hid : Realizes r id)
    (split : ∀ i, l i = a i ++ (id i,w i) :: b i) (miss : ∀ i, ∀ t ∈ a i, t.1 ≠ id i) :
    Realizes r (fun i => (a i).length) := by
  have len : Realizes r (fun i => (l i).length) := by simpa only [List.length_map] using hlen h
  have small i : (a i).length < (l i).length := by rw [split i]; simp
  let state (i : I) (j : ℕ) := tally (min j (a i).length)
  have H : r.Has (fun i => state i (l i).length) := by
    refine run len state ?_ ?_ ?_
    · simpa only [state,Nat.min_eq_left (Nat.zero_le _)] using (Regime.fixed (r := r) (tally 0))
    · refine ((((Dom.const _ 2).mul (diameter _ len)).add (Dom.const _ 1)).map _).mono ?_
      intro k; simp only [state,size_tally,tally_length]; have := small k.1; omega
    intro J s u z j hj _ hs
    let n k := min (j k) (a (u k)).length
    have hₙ : Realizes s n := hs
    have hl k : n k < (l (u k)).length := lt_of_le_of_lt (min_le_right ..) (small _)
    have found := atList (z.has h) hₙ hl
    have hd : Realizes s (fun k => ((l (u k))[n k]'(hl k)).1) := by
      apply toNum; simpa only [tile,zero_add] using fpart found
    convert cash (hₙ.select (hₙ.plus (Realizes.fix 1)) (eqNum hd (z.num hid))) using 1
    funext k; unfold state; congr 1
    by_cases e : j k < (a (u k)).length
    · have hne : ((l (u k))[n k]'(hl k)).1 ≠ id (u k) := by
        simp only [split]; rw [List.getElem_append_left (by unfold n; omega)]
        exact miss _ _ (List.getElem_mem _)
      rw [ite_eq_right hne]; unfold n; omega
    · have heq : ((l (u k))[n k]'(hl k)).1 = id (u k) := by
        simp only [n,min_eq_right (Nat.le_of_not_gt e)]
        simp only [split]; rw [List.getElem_append_right le_rfl]; simp
      rw [ite_eq_left heq]; unfold n; omega
  convert toNum H using 1
  funext i; exact (min_eq_right (small i).le).symm

theorem hitTile {l a b : I → List (ℕ × ℕ)} {id w : I → ℕ}
    (h : r.Has (fun i => (l i).map (tile 0))) (hid : Realizes r id)
    (split : ∀ i, l i = a i ++ (id i,w i) :: b i) (miss : ∀ i, ∀ t ∈ a i, t.1 ≠ id i) :
    Realizes r w ∧ r.Has (fun i => (b i).map (tile 0)) := by
  have ix := findTile h hid split miss
  have small i : (a i).length < (l i).length := by rw [split i]; simp
  constructor
  · have found := atList h ix small
    apply toNum; convert spart found using 1
    funext i; simp only [split]; rw [List.getElem_append_right le_rfl]; simp
  · have H := ((cash (ix.plus (Realizes.fix 1))).pair h).ez (easy_cut Easy.identity).sndCompose
    convert H using 1
    funext i; simp only [cutLists,id_eq,tally_length,split,List.map_append,List.map_cons]
    simp [List.drop_append]

#print axioms pathTape
#print axioms hitTile
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
