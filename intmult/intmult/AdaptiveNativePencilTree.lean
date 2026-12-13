/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI

namespace AdaptiveTape.NativePairLoop.Path

/-- Each sum owns a private pair of clocks. An interval is a *single* local
mask, not one independent path per value of a spectator clock. -/
inductive Tok where
  | coeff (q : ℕ) (c : ℤ)
  | clockTest (id : ℕ) (right : Bool) (lo hi : ℕ)
  | phase (id : ℕ)
  | advance (id : ℕ) (right : Bool)
deriving DecidableEq, Repr

inductive Formula where
  | leaf (cs : List (ℕ × ℤ))
  | prod (u v : Formula)
  | sum (id b : ℕ) (u v : Formula)
deriving DecidableEq, Repr

namespace Formula

/-- Number of stages of the stage list of a formula. -/
def stageLen : Formula → ℕ
  | .leaf _ => 1
  | .prod u v => stageLen u + stageLen v
  | .sum _ b _ _ => b

/-- Grade: products add, sums take max, a leaf has grade 1 (03 §2). -/
def grade : Formula → ℕ
  | .leaf _ => 1
  | .prod u v => grade u + grade v
  | .sum _ _ u v => max (grade u) (grade v)

/-- Explicit tree size, counting leaf coefficients. -/
def treeSize : Formula → ℕ
  | .leaf cs => cs.length + 1
  | .prod u v => 1 + treeSize u + treeSize v
  | .sum _ _ u v => 1 + treeSize u + treeSize v

/-- Every node of the tree has grade `≤ G`. -/
def AllGradesLe (G : ℕ) : Formula → Prop
  | .leaf _ => 1 ≤ G
  | .prod u v => grade u + grade v ≤ G ∧ AllGradesLe G u ∧ AllGradesLe G v
  | .sum _ _ u v => max (grade u) (grade v) ≤ G ∧ AllGradesLe G u ∧ AllGradesLe G v

/-- Half-open active stage interval and its ordered factors. -/
structure Clause where
  lo : ℕ
  hi : ℕ
  ops : List Tok

def Clause.offset (n : ℕ) (x : Clause) : Clause := ⟨n+x.lo,n+x.hi,x.ops⟩
def Clause.active (s : ℕ) (x : Clause) : Bool := decide (x.lo ≤ s ∧ s < x.hi)

def decorate (id b : ℕ) (right : Bool) (x : Clause) : Clause :=
  ⟨0,b,[.clockTest id right x.lo x.hi] ++ (if right then [.phase id] else []) ++
    [.advance id right] ++ x.ops⟩

def pad (n b q : ℕ) : List Clause := if q = 0 ∧ n < b then [⟨n,b,[.coeff 0 1]⟩] else []

def clauses : Formula → ℕ → List Clause
  | .leaf cs, q => (cs.filter fun c => c.1 = q).map fun c => ⟨0,1,[.coeff c.1 c.2]⟩
  | .prod u v, q => clauses u q ++ (clauses v q).map (Clause.offset u.stageLen)
  | .sum id b u v, q =>
    (clauses u q ++ pad u.stageLen b q).map (decorate id b false) ++
    (clauses v q ++ pad v.stageLen b q).map (decorate id b true)

def paths (f : Formula) (s q : ℕ) : List (List Tok) :=
  ((f.clauses q).filter (Clause.active s)).map Clause.ops

def valid : Formula → Prop
  | .leaf _ => True
  | .prod u v => valid u ∧ valid v
  | .sum _ b u v => valid u ∧ valid v ∧ b = max u.stageLen v.stageLen

theorem pad_le (n b q : ℕ) : (pad n b q).length ≤ 1 := by unfold pad; split <;> simp

theorem clauses_le (f : Formula) (q : ℕ) : (f.clauses q).length ≤ 2*f.treeSize := by
  induction f with
  | leaf cs => simp only [clauses,List.length_map,treeSize]; have := List.length_filter_le (fun c : ℕ × ℤ => decide (c.1 = q)) cs; omega
  | prod u v hu hv => simp only [clauses,List.length_append,List.length_map,treeSize]; omega
  | sum id b u v hu hv =>
    simp only [clauses,List.length_append,List.length_map,treeSize]
    have := pad_le u.stageLen b q; have := pad_le v.stageLen b q; omega

theorem paths_le (f : Formula) (s q : ℕ) : (f.paths s q).length ≤ 2*f.treeSize := by
  rw [paths,List.length_map]; exact (List.length_filter_le _ _).trans (clauses_le f q)

#print axioms paths_le
end Formula
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
