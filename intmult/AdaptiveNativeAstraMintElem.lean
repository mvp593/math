/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintGrid
import AdaptiveNativeAstraMintTwins

/-! Bottom-up construction of all elementary tapes on contiguous subarrays.
Rows are indexed by start, length, and degree. Only two consecutive depths
are needed. Both occurrences of every child here are actual materialized
tapes, not oracles. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 1300000

abbrev Good (a : List Formula) := ∀ f ∈ a,
  f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1 ∧ f.treeSize ≤ 3

def part (a : List Formula) (l d : ℕ) := (a.drop l).take d

theorem partGood {a : List Formula} (h : Good a) (l d : ℕ) : Good (part a l d) :=
  fun f hf => h f (List.mem_of_mem_drop (List.mem_of_mem_take hf))

theorem Good.grade {a : List Formula} (h : Good a) :
    ∀ f ∈ a, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1 :=
  fun f hf => ⟨(h f hf).1,(h f hf).2.1,(h f hf).2.2.1⟩

def table (p q : ℕ) (c : ℤ) (a : List Formula) (n l d j : ℕ) :=
  twin p q c (elem n (part a l d) j)

theorem tableSize {p n g N : ℕ} (q : ℕ) (c : ℤ) {a : List Formula}
    (hp : 0 < p) (h : Good a) (hn : n ≤ N) (x y j : ℕ) (hj : j ≤ g) :
    size (table p q c a n x y j) ≤
    deckBudget p (4*(8*(g+1))^N) + deckBudget p (4*(8*(g+1))^N) + 1 := by
  have hg := partGood h x y
  have hv := (elem_properties n _ hg.grade j).1
  have hb : (elem n (part a x y) j).treeSize ≤ 4*(8*(g+1))^N :=
    (elem_treeSize_le hj (fun f hf => (hg f hf).2.2.2)).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hn))
  exact Nat.add_le_add (Nat.add_le_add (sizeDeck hp q _ (valid_scale c _ hv)
    ((treeSize_scale c _).trans_le hb)) (sizeDeck hp q _ hv hb)) le_rfl

variable {I : Type} {r : Regime I} {p q g n j : I → ℕ} {c : I → ℤ} {a : I → List Formula}

private theorem nextTable (hp : Realizes r p) (hq : Realizes r q) (hg : Realizes r g)
    (hc : Realizes r (fun i => res (p i) (c i))) (hp' : ∀ i, 0 < p i)
    (ha : Realizes r (fun i => (a i).length)) (hv : ∀ i, Good (a i))
    (h : r.Has (fun i => grid (a i).length (g i) (table (p i) (q i) (c i) (a i) (n i)))) :
    r.Has (fun i => grid (a i).length (g i) (table (p i) (q i) (c i) (a i) (n i+1))) := by
  refine fill ha hg _ ?_
  intro J s u b l d t hl hd ht hL hD hT
  let v k := part (a (u k)) (l k) (d k)
  have hv' : Realizes s (fun k => (v k).length) := by
    have h := (b.num ha).minused hL
    convert hD.select h (hD.below h) using 1
    funext k; simp only [v,part,List.length_take,List.length_drop]; split <;> omega
  let half k := (v k).length / 2
  have hh : Realizes s half := hv'.dividing (Realizes.fix 2)
  have hd' k : half k ≤ d k := by simp only [half,v,part,List.length_take]; omega
  have hl' k : l k + half k ≤ (a (u k)).length := by
    have := hl k; simp only [half,v,part,List.length_take,List.length_drop]; omega
  refine twinNext (n := fun k => n (u k)) (l := v) (b.num hp) (b.num hq) (b.num hc)
    (fun k => hp' _) hT (fun k => (partGood (hv _) _ _).grade) ?_
  intro K t' w z j hj hJ
  have hw := (b.comp z).has h
  have jt k := (hj k).trans (ht (w k))
  have left := look hw (z.num hL) (z.num hh) hJ (fun k => hl _) (fun k => (hd' _).trans (hd _)) jt
  have right := look hw (z.num (hL.plus hh)) (z.num (hD.minused hh)) hJ
    (fun k => hl' _) (fun k => (Nat.sub_le ..).trans (hd _)) jt
  constructor
  · convert left using 1; funext k
    simp only [table,show (v (w k)).length / 2 = half (w k) from rfl]
    change twin _ _ _ (elem _ ((part _ _ _).take (half _)) _) = _
    simp only [part,List.take_take,min_eq_left (hd' _)]
  · convert right using 1; funext k
    simp only [table,show (v (w k)).length / 2 = half (w k) from rfl]
    change twin _ _ _ (elem _ ((part _ _ _).drop (half _)) _) = _
    simp only [part,List.drop_take,List.drop_drop]

/-- The table is filled uniformly up to the supplied depth. The size premise
is charged in the small header regime, not in the data-bank volume. -/
theorem mintElem (hp : Realizes r p) (hq : Realizes r q) (hg : Realizes r g)
    (hn : Realizes r n) (hj : Realizes r j) (hj' : ∀ i, j i ≤ g i)
    (hc : Realizes r (fun i => res (p i) (c i))) (hp' : ∀ i, 0 < p i)
    (hv : ∀ i, Good (a i)) (h : r.Has (fun i => (a i).map (twin (p i) (q i) (c i))))
    (size : Dom r.scale (fun i => 4*(8*(g i+1))^n i)) :
    r.Has (fun i => deck (p i) (q i) (scale (c i) (elem (n i) (a i) (j i)))) := by
  have ha : Realizes r (fun i => (a i).length) := by simpa only [List.length_map] using hlen h
  let state i v := grid (a i).length (g i) (table (p i) (q i) (c i) (a i) v)
  have all : r.Has (fun i => state i (n i)) := by
    refine run hn state ?_ ?_ ?_
    · refine fill ha hg _ ?_
      intro J s u b l d t _ _ _ hL hD hT
      exact twinBase (b.num hp) (b.num hq) (b.num hc) hT (subList (b.has h) hL hD)
    · have D := domDeck (diameter _ hp) size
      refine ((domGrid (diameter _ ha) (diameter _ hg) ((D.add D).add (Dom.const _ 1))).map
        (at_ n)).mono ?_
      intro k
      exact gridBound _ _ _ _ (fun x y j _ _ hj =>
        tableSize _ _ (hp' k.1) (hv k.1) k.2.isLt.le x y j hj)
    intro J s u b v _ _ hstate
    exact nextTable (b.num hp) (b.num hq) (b.num hg) (b.num hc) (fun _ => hp' _)
      (b.num ha) (fun _ => hv _) hstate
  have z := look all (Realizes.fix 0) ha hj (fun _ => Nat.zero_le _) (fun _ => le_rfl) hj'
  simpa only [table,twin,part,List.drop_zero,List.take_length] using fpart z

#print axioms mintElem
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
