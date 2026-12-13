/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDeck

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 800000

variable {I : Type} {r : Regime I} {p q b d : I → ℕ} {f g : I → Formula}

theorem cash {n : I → ℕ} (h : Realizes r n) : r.Has (fun i => tally (n i)) := h

theorem offset {x : I → List Clause} (hd : Realizes r d)
    (hx : r.Has (fun i => (x i).map (line (p i) 0))) :
    r.Has (fun i => ((x i).map (Clause.offset (d i))).map (line (p i) 0)) := by
  simp only [List.map_map,Function.comp_def,line_off]
  refine mapped hx (fun i c => shiftLine (d i) (line (p i) 0 c)) ?_
  intro J s u a j _ hj
  exact (app (cash (a.num hd)) (fpart hj)).pair
    ((app (cash (a.num hd)) (fpart (spart hj))).pair (spart (spart hj)))

theorem mulDeck (hx : r.Has (fun i => deck (p i) (q i) (f i)))
    (hy : r.Has (fun i => deck (p i) (q i) (g i))) :
    r.Has (fun i => deck (p i) (q i) (prod (f i) (g i))) := by
  have hh := place (width hx) hy
  simp only [deck,view,renumber,treeSize,stageLen,tiles,clauses,List.map_append,stageLen_renumber,
    treeSize_renumber,zero_add]
  exact (cash (((Realizes.fix 1).plus (width hx)).plus (width hy))).pair
    ((cash ((stages hx).plus (stages hy))).pair
    ((app (fpart (spart (spart hx))) (fpart (spart (spart hh)))).pair
    (app (spart (spart (spart hx))) (offset (stages hx) (spart (spart (spart hh)))))))

theorem resNat (hp : Realizes r p) {x : I → ℕ} (hx : Realizes r x) :
    Realizes r (fun i => res (p i) (x i : ℤ)) := by
  simp only [res,Int.cast_natCast,ZMod.val_natCast]; exact hx.rem hp

theorem one (hp : Realizes r p) : Realizes r (fun i => res (p i) 1) := by
  simpa only [Nat.cast_one] using resNat hp (Realizes.fix 1)

theorem padDeck (hp : Realizes r p) (hq : Realizes r q) (hd : Realizes r d) (hb : Realizes r b) :
    r.Has (fun i => (pad (d i) (b i) (q i)).map (line (p i) 0)) := by
  have h := single ((cash hd).pair ((cash hb).pair (single ((Regime.fixed (tally 0)).pair
      ((Regime.fixed false).pair ((Regime.fixed (tally 0)).pair
      ((Regime.fixed (tally 0)).pair (cash (one hp)))))))))
  convert branch (eqNum hq (Realizes.fix 0)) (branch (hd.below hb) h (Regime.fixed []))
    (Regime.fixed []) using 1
  funext i; by_cases e : q i = 0 <;> by_cases j : d i < b i <;>
    simp [e,j,pad,line,op]

theorem markDeck {x : I → List Clause} (hp : Realizes r p) (hq : Realizes r q)
    (hd : Realizes r d) (hb : Realizes r b) (right : Bool)
    (hx : r.Has (fun i => (x i).map (line (p i) 0))) :
    r.Has (fun i => ((x i ++ pad (d i) (b i) (q i)).map
      (decorate 0 (b i) right)).map (line (p i) 0)) := by
  simp only [List.map_map,Function.comp_def,line_dec,zero_add]
  have h : r.Has (fun i => (x i ++ pad (d i) (b i) (q i)).map (line (p i) 0)) := by
    simp only [List.map_append]; exact app hx (padDeck hp hq hd hb)
  refine mapped h (fun i c => mark 0 (b i) right (line (p i) 0 c)) ?_
  intro J s u a j _ hj
  exact (Regime.fixed (tally 0)).pair ((cash (a.num hb)).pair
    (cons ((Regime.fixed (tally 1)).pair ((Regime.fixed right).pair ((Regime.fixed (tally 0)).pair
      ((fpart hj).pair (fpart (spart hj)))))) (app (Regime.fixed
      (if right then [(tally 2,false,tally 0,tally 0,tally 0)] else []))
      (cons (Regime.fixed (tally 3,right,tally 0,tally 0,tally 0)) (spart (spart hj))))))

theorem joinDeck (hp : Realizes r p) (hq : Realizes r q)
    (hx : r.Has (fun i => deck (p i) (q i) (f i)))
    (hy : r.Has (fun i => deck (p i) (q i) (g i))) :
    r.Has (fun i => deck (p i) (q i) (join (f i) (g i))) := by
  have left := place (Realizes.fix 1) hx
  have right := place ((Realizes.fix 1).plus (width hx)) hy
  have hb : Realizes r (fun i => max (f i).stageLen (g i).stageLen) := by
    simp_rw [max_def]
    convert (stages hy).select (stages hx) (((stages hx).below (stages hy))) using 1
    funext i; split <;> split <;> omega
  have l := markDeck hp hq (stages hx) hb false (spart (spart (spart left)))
  have v := markDeck hp hq (stages hy) hb true (spart (spart (spart right)))
  simp only [List.map_append] at l v
  simp only [deck,view,join,renumber,treeSize,stageLen,tiles,clauses,List.map_append,List.map_cons,
    stageLen_renumber,treeSize_renumber,zero_add]
  exact (cash (((Realizes.fix 1).plus (width hx)).plus (width hy))).pair
    ((cash hb).pair ((cons ((Regime.fixed (tally 0)).pair (cash hb))
      (app (fpart (spart (spart left))) (fpart (spart (spart right))))).pair
    (app l v)))

def coin (p : ℕ) (c : ℕ × ℤ) : Tile := (tally c.1,tally (res p c.2))

theorem leafDeck {cs : I → List (ℕ × ℤ)} (hq : Realizes r q)
    (h : r.Has (fun i => (cs i).map (coin (p i)))) :
    r.Has (fun i => deck (p i) (q i) (leaf (cs i))) := by
  let pay (i : I) (c : ℕ × ℤ) := line (p i) 0 ⟨0,1,[.coeff c.1 c.2]⟩
  have hh := mapped h (fun i c => if c.1 = q i then [pay i c] else []) (by
    intro J s u a j _ hj
    exact branch (eqNum (toNum (fpart hj)) (a.num hq))
      (single ((Regime.fixed (tally 0)).pair ((Regime.fixed (tally 1)).pair
      (single ((Regime.fixed (tally 0)).pair ((Regime.fixed false).pair
      ((Regime.fixed (tally 0)).pair ((Regime.fixed (tally 0)).pair (spart hj)))))))))
      (Regime.fixed []))
  have hs : Realizes r (fun i => (cs i).length) := by simpa only [List.length_map] using hlen h
  convert (cash (hs.plus (Realizes.fix 1))).pair ((Regime.fixed (tally 1)).pair
    ((Regime.fixed ([] : List Tile)).pair (flat hh))) using 1
  funext i
  simp only [deck,view,renumber,treeSize,stageLen,tiles,clauses,List.map_nil,List.map_map,
    Function.comp_def,pay]
  congr 3
  induction cs i with
  | nil => rfl
  | cons a l ih => by_cases e : a.1 = q i <;> simp [e,ih]

theorem nilDeck (p q : I → ℕ) (r : Regime I) : r.Has (fun i => deck (p i) (q i) (leaf [])) :=
  Regime.fixed (tally 1,tally 1,[],[])

#print axioms mulDeck
#print axioms joinDeck
#print axioms leafDeck
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
