/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintList
import AdaptiveNativeSiteList
import AdaptiveNativeElementary

/-! The compact tape is the traversal's actual output, with local sum addresses
and integer leaf coefficients already reduced in the current prime. No integer
coefficient, spectator product or full bank occurs in its codec. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 1200000

abbrev Tile := Tally × Tally
abbrev Op := Tally × Bool × Tally × Tally × Tally
abbrev Line := Tally × Tally × List Op
abbrev Deck := Tally × Tally × List Tile × List Line

def tile (d : ℕ) (t : ℕ × ℕ) : Tile := (tally (d+t.1),tally t.2)

def res (p : ℕ) (z : ℤ) := (z : ZMod p).val

def op (p d : ℕ) : Tok → Op
  | .coeff _ z => (tally 0,false,tally 0,tally 0,tally (res p z))
  | .clockTest i r lo hi => (tally 1,r,tally (d+i),tally lo,tally hi)
  | .phase i => (tally 2,false,tally (d+i),tally 0,tally 0)
  | .advance i r => (tally 3,r,tally (d+i),tally 0,tally 0)

def line (p d : ℕ) (x : Clause) : Line := (tally x.lo,tally x.hi,x.ops.map (op p d))

def view (p q d : ℕ) (f : Formula) : Deck :=
  (tally f.treeSize,tally f.stageLen,(tiles f).map (tile d),(f.clauses q).map (line p d))

def deck (p q : ℕ) (f : Formula) := view p q 0 (renumber 0 f)

private theorem renTiles (f : Formula) (d k : ℕ) :
    (tiles (renumber k f)).map (tile d) = (tiles (renumber (d+k) f)).map (tile 0) := by
  induction f generalizing k with
  | leaf _ => rfl
  | prod u v hu hv => simp only [renumber,tiles,List.map_append,hu,hv,add_assoc]
  | sum id b u v hu hv =>
    simp only [renumber,tiles,List.map_cons,List.map_append,hu,hv,add_assoc]
    simp only [tile,zero_add]

def shiftLine (d : ℕ) (x : Line) : Line :=
  (tally d ++ x.1,tally d ++ x.2.1,x.2.2)

def mark (k b : ℕ) (r : Bool) (x : Line) : Line :=
  (tally 0,tally b,(tally 1,r,tally k,x.1,x.2.1) ::
    ((if r then [(tally 2,false,tally k,tally 0,tally 0)] else []) ++
    (tally 3,r,tally k,tally 0,tally 0) :: x.2.2))

theorem line_off (p d n : ℕ) (x : Clause) :
    line p d (x.offset n) = shiftLine n (line p d x) := by
  simp only [line,Clause.offset,shiftLine,tally,List.replicate_add]

theorem line_dec (p d k b : ℕ) (r : Bool) (x : Clause) :
    line p d (decorate k b r x) = mark (d+k) b r (line p d x) := by
  cases r <;> simp [line,decorate,mark,op]

theorem line_pad (p d b n q : ℕ) :
    (pad n b q).map (line p d) = (pad n b q).map (line p 0) := by
  unfold pad; split <;> rfl

private theorem repack (m : Line → Line) (p d : ℕ) (l : List Clause) :
    l.map (fun x => m (line p d x)) = (l.map (line p d)).map m := by rw [List.map_map]; rfl

private theorem renLines (f : Formula) (p q d k : ℕ) :
    ((renumber k f).clauses q).map (line p d) =
    ((renumber (d+k) f).clauses q).map (line p 0) := by
  induction f generalizing k with
  | leaf _ => simp only [renumber,clauses,List.map_map,Function.comp_def,line,List.map_cons,List.map_nil,op]
  | prod u v hu hv =>
    simp only [renumber,clauses,stageLen_renumber,List.map_append,List.map_map,
      Function.comp_def,line_off]
    simp only [repack,hu,hv,add_assoc]
  | sum id b u v hu hv =>
    simp only [renumber,clauses,stageLen_renumber,List.map_append,List.map_map,
      Function.comp_def,line_dec,zero_add]
    simp only [repack,hu,hv,line_pad p d,add_assoc]

theorem renView (f : Formula) (p q d : ℕ) :
    view p q d (renumber 0 f) = view p q 0 (renumber d f) := by
  simp only [view,treeSize_renumber,stageLen_renumber,renTiles f d,renLines f p q d,add_zero]

variable {I : Type} {r : Regime I} {p q d : I → ℕ} {f : I → Formula}

theorem moveOp {x : I → Tok} (hd : Realizes r d) (h : r.Has (fun i => op (p i) 0 (x i))) :
    r.Has (fun i => op (p i) (d i) (x i)) := by
  let a i := op (p i) 0 (x i)
  have h' : r.Has a := h
  have idx := hlen (fpart (spart (spart h')))
  have id' := idx.select (hd.plus idx) (eqNum (hlen (fpart h')) (Realizes.fix 0))
  have z : r.Has (fun i => tally (if (a i).1.length = 0 then (a i).2.2.1.length else
      d i + (a i).2.2.1.length)) := id'
  convert (fpart h').pair ((fpart (spart h')).pair (z.pair (spart (spart (spart h'))))) using 1
  funext i; unfold a; cases x i <;> simp [op]

theorem move {x : I → Formula} (hd : Realizes r d) (h : r.Has (fun i => view (p i) (q i) 0 (x i))) :
    r.Has (fun i => view (p i) (q i) (d i) (x i)) := by
  have ht := mapped (l := fun i => tiles (x i)) (f := fun _ => tile 0)
    (fpart (spart (spart h))) (fun i => tile (d i)) (by
      intro J s u a j _ hj
      have left : Realizes s (fun k => (j k).1) := by
        simpa only [Realizes,Function.comp_def,box,tile,zero_add] using fpart hj
      exact (show s.Has (fun k => tally (d (u k)+(j k).1)) from
        (a.num hd).plus left).pair (spart hj))
  have hl := mapped (l := fun i => (x i).clauses (q i)) (f := fun i => line (p i) 0)
    (spart (spart (spart h))) (fun i => line (p i) (d i)) (by
      intro J s u a j _ hj
      refine (fpart hj).pair ((fpart (spart hj)).pair ?_)
      refine mapped (l := fun k => (j k).ops) (f := fun k => op (p (u k)) 0)
        (spart (spart hj)) (fun k => op (p (u k)) (d (u k))) ?_
      intro K t v b y _ hy
      exact moveOp (p := fun k => p (u (v k))) ((a.comp b).num hd) hy)
  exact (fpart h).pair ((fpart (spart h)).pair (ht.pair hl))

theorem place (hd : Realizes r d) (h : r.Has (fun i => deck (p i) (q i) (f i))) :
    r.Has (fun i => view (p i) (q i) 0 (renumber (d i) (f i))) := by
  simp_rw [← renView]
  exact move hd h

theorem width (h : r.Has (fun i => deck (p i) (q i) (f i))) : Realizes r (fun i => (f i).treeSize) := by
  simpa only [Realizes,Function.comp_def,box,deck,view,treeSize_renumber] using fpart h

theorem stages (h : r.Has (fun i => deck (p i) (q i) (f i))) : Realizes r (fun i => (f i).stageLen) := by
  simpa only [Realizes,Function.comp_def,box,deck,view,stageLen_renumber] using fpart (spart h)

#print axioms place
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
