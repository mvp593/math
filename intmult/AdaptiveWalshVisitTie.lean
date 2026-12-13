/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitBase
import AdaptiveWalshVisitStrideIndex
import AdaptiveWalshVisitTrace
import AdaptiveWalshVisitCountBound

/-! Close the mixed, variable-length recursive trace with the actual terminal
command. Local time is added once. Two frame budgets per record suffice
for both peaks since each child has at most half as many records. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open private dispatch from OAI.Computability.NearSquareRoot.PhysicalWalshRecursion
noncomputable section

structure Node where
  k : ℕ
  s : Shape
  hd : W k ^ s.level ∣ s.pref
  x : Fin (count (A k) s) → Record k
  y : Fin (count (A k) s) → Record k

def Job.node (j : Job) : Node where
  k := j.p.k
  s := j.shape
  hd := VisitDescent.visitShape_dvd j.p.hl j.p.hd j.p.visit
  x := j.x ∘ j.p.emb
  y := j.action.run (j.x ∘ j.p.emb)

namespace Node
variable (n : Node)
def input := send (Header.wire (A n.k) n.s,List.ofFn (Dusk.mark ∘ n.x))
def output := send (Header.wire (A n.k) n.s,List.ofFn (Dusk.mark ∘ n.y))
def query := Tree.fork (.atom (decide (0 < n.s.level))) n.input
def parent (h : 0 < n.s.level) : Parent := ⟨n.k,n.s,h,n.hd⟩
def ticks (M : ℕ → ℝ) := ⌊Parent.credit n.k (M n.k) n.s⌋₊
def frame (D : ℕ → ℕ) := D n.k * count (A n.k) n.s

def BaseReady (hz : n.s.level = 0) : Prop :=
  let e := stridedEquiv (A n.k) n.s hz
  ∃ w : n.s.w = componentBits n.k,
    SeqFitsAtLevelZero e.toEmbedding n.x ∧ baseGuard n.s (bankToData w n.x) ∧
    n.y = finished e n.x

def baseCost := terminal.factor * (allowance (A n.k) terminal.degree n.s + 1)

private theorem baseRun (hz : n.s.level = 0) (ready : n.BaseReady hz)
    (env : Env) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
    BoundedFits env terminal.command (pile 0 n.input r) (pile 0 n.output r)
      n.baseCost (b + n.baseCost) n.baseCost := by
  obtain ⟨w,fit,room,out⟩ := ready
  unfold output
  rw [out]
  exact run_terminal w _ (stridedEquiv_terminalCells_val _ _ hz) n.x hz fit room env r b hr

variable {n} {qs : List Job} {hl : 0 < n.s.level}
private theorem split (ord : (n.parent hl).Ordered qs) (D : ℕ → ℕ) (j : Job) (hj : j ∈ qs) :
    j.node.k = n.k ∧ 2 * j.node.frame D ≤ n.frame D := by
  obtain ⟨v,_,he⟩ := ord.child hj
  have ek : j.node.k = n.k := (congrArg Site.k he).symm
  have hw : 2 ≤ W n.k := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ walshQueryExponent n.k + 1 by omega)).trans (VisitCountBound.two_pow_succ_le_W n.k)
  have es : j.node.s = visitShape n.s v := by
    change visitShape j.p.s j.p.visit = _
    rw [← he]; rfl
  refine ⟨ek,?_⟩
  unfold frame
  rw [ek,es,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hw).trans_eq
    (visitShape_split hl n.hd v))

/-- Step interface for the body under the binder. Only the exact reached
jobs are supplied as recursive premises. The `+8` and `+2` reserves are
for removing the branch tag. -/
def Step (ok : Node → Prop) (M : ℕ → ℝ) (D : ℕ → ℕ) (cmd : Cmd) : Prop :=
  ∀ n, ok n → ∀ hl : 0 < n.s.level, ∃ (qs : List Job) (work : ℕ),
    (n.parent hl).Ordered qs ∧ (∀ j ∈ qs, ok j.node) ∧
    ((work + 8 : ℕ) : ℝ) ≤ M n.k * Parent.weight n.k n.s ∧ 2 ≤ n.frame D ∧
    ∀ (body : Cmd) (env : Env),
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (j.node.ticks M) (b + n.frame D) (n.frame D)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd (pile 0 n.input r) (pile 0 n.output r)
      (work + (qs.map (fun j => j.node.ticks M)).sum) (b + (2*n.frame D-2)) (2*n.frame D-2)

/-- One tied command, also usable at a root (no fictitious incoming job). -/
theorem close {ok : Node → Prop} {M : ℕ → ℝ} {D : ℕ → ℕ} {cmd : Cmd}
    (step : Step ok M D cmd) (hm : ∀ k, 0 ≤ M k)
    (small : ∀ n, ok n → ∀ hz : n.s.level = 0, n.BaseReady hz ∧
      n.baseCost + 8 ≤ n.ticks M ∧ n.baseCost + 2 ≤ 2*n.frame D)
    (n : Node) (hn : ok n) (env : Env) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
    BoundedFits env (.tie (decodeBit terminal.command cmd)) (pile 0 n.query r) (pile 0 n.output r)
      (n.ticks M + 1) (b + 2*n.frame D) (2*n.frame D) := by
  let body := decodeBit terminal.command cmd
  suffices run : ∀ m, ok m → ∀ p a, DeckCap a p → BoundedFits (body :: env) body
      (pile 0 m.query p) (pile 0 m.output p) (m.ticks M) (a + 2*m.frame D) (2*m.frame D) from
    (run n hn r b hr).tie
  intro m
  induction m using (measure (fun z : Node => z.s.level)).wf.induction with
  | h m ih =>
    intro good p a hp
    unfold query
    by_cases hz : m.s.level = 0
    · obtain ⟨ready,ht,hs⟩ := small m good hz
      have rb := m.baseRun hz ready (body :: env) p a hp
      have run := dispatch (c := terminal.command) (e := cmd) false rb
      rw [show decide (0 < m.s.level) = false by simp [hz]]
      exact run.mono ht (Nat.add_le_add_left hs _) hs
    · have pos : 0 < m.s.level := Nat.pos_of_ne_zero hz
      obtain ⟨jobs,work,ord,valid,ho,reserve,exec⟩ := step m good pos
      have go := exec body env (fun j hj => by
        have lt := (ord.descends hj VisitDescent.Descends.refl).2
        have bound := (split ord D j hj).2
        intro r' b' hr'
        exact (ih j.node lt (valid j hj) r' b' hr').mono le_rfl (Nat.add_le_add_left bound b') bound) p a hp
      have run := dispatch (c := terminal.command) (e := cmd) true go
      rw [show decide (0 < m.s.level) = true by simp [pos]]
      have ht := ord.charge (fun j => j.node.ticks M) (work+8) (hm m.k) ho (by
        intro j hj
        have eq := (split ord D j hj).1
        change (j.node.ticks M : ℝ) ≤ Parent.credit m.k (M m.k) j.node.s
        rw [← eq]
        exact Nat.floor_le (by unfold Parent.credit Parent.weight Parent.rate; have := hm j.node.k; positivity))
      have tt : work + 8 + (jobs.map (fun j => j.node.ticks M)).sum ≤ m.ticks M := Nat.le_floor ht
      exact run.mono (by omega) (by omega) (by omega)

#print axioms close
end Node
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
