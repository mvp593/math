/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree

namespace AdaptiveTape.NativePairLoop.Path

open Formula

variable {R : Type*} [AddCommMonoid R] (act : Tok → R → R)

/-- Sequential evaluation of a token list: the head acts first. -/
def evalOps : R → List Tok → R
  | x, [] => x
  | x, t :: ts => evalOps (act t x) ts

/-- Evaluate (sum) a list of token lists, each starting from the same `x`. -/
def evalPaths (x : R) (ps : List (List Tok)) : R :=
  (ps.map fun p => evalOps act x p).sum

/-- Evaluate (sum) all clauses, each starting from the same `x`. -/
def evalClauses (x : R) (cs : List Clause) : R :=
  (cs.map fun c => evalOps act x c.ops).sum

theorem evalOps_append (x : R) (l₁ l₂ : List Tok) :
    evalOps act x (l₁ ++ l₂) = evalOps act (evalOps act x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons t ts ih =>
      show evalOps act (act t x) (ts ++ l₂) =
        evalOps act (evalOps act (act t x) ts) l₂
      exact ih (act t x)

theorem evalOps_zero (hz : ∀ t, act t (0 : R) = 0) (x : List Tok) :
    evalOps act (0 : R) x = 0 := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
      show evalOps act (act t (0 : R)) ts = 0
      rw [hz t]; exact ih

theorem evalPaths_append (x : R) (p₁ p₂ : List (List Tok)) :
    evalPaths act x (p₁ ++ p₂) = evalPaths act x p₁ + evalPaths act x p₂ := by
  simp [evalPaths, List.map_append, List.sum_append]

theorem evalClauses_append (x : R) (c₁ c₂ : List Clause) :
    evalClauses act x (c₁ ++ c₂) = evalClauses act x c₁ + evalClauses act x c₂ := by
  simp [evalClauses, List.map_append, List.sum_append]

theorem evalPaths_map_ops (x : R) (cs : List Clause) :
    evalPaths act x (cs.map Clause.ops) = evalClauses act x cs := by
  simp [evalPaths, evalClauses, List.map_map, Function.comp_def]

/-- Tokens inserted by `decorate` between its clock test and the child ops:
left branch advances; right branch applies phase first, then advances. -/
def branchPrefix (id : ℕ) (right : Bool) : List Tok :=
  if right then [.phase id, .advance id true] else [.advance id false]

theorem decorate_ops (id b : ℕ) (right : Bool) (c : Clause) :
    (decorate id b right c).ops =
      .clockTest id right c.lo c.hi :: (branchPrefix id right ++ c.ops) := by
  cases right <;> simp [decorate, branchPrefix]

/-- Child clause active intervals are bounded by the child's stage length.
(Privately proved here; used to see padding is the sole survivor when
`h ≥ stageLen`.) -/
theorem clause_hi_le_stageLen (f : Formula) (q : ℕ) {c : Clause}
    (hc : c ∈ f.clauses q) : c.hi ≤ f.stageLen := by
  induction f generalizing q c with
  | leaf cs =>
      simp only [clauses, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨_, _⟩, _, _, rfl⟩ := hc
      simp [stageLen]
  | prod u v hu hv =>
      simp only [clauses, List.mem_append, List.mem_map] at hc
      rcases hc with hc | ⟨d, hd, rfl⟩
      · have := hu q hc; simp only [stageLen]; omega
      · have := hv q hd; simp only [stageLen, Clause.offset] at *; omega
  | sum id b u v _ _ =>
      simp only [clauses, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩ <;> simp [decorate, stageLen]

theorem paths_eq_nil_of_stageLen_le (f : Formula) (q h : ℕ)
    (hh : f.stageLen ≤ h) : f.paths h q = [] := by
  rw [paths]
  have : (f.clauses q).filter (Clause.active h) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have hle := clause_hi_le_stageLen f q hc
    simp [Clause.active]
    omega
  rw [this]; rfl

/-- The identity path contributed by padding, visible exactly when
`q = 0` and the initial clock has reached the child's stage length
(under the ambient assumption `h < b`). -/
def padPath (n h q : ℕ) : List (List Tok) :=
  if q = 0 ∧ n ≤ h then [[.coeff 0 1]] else []

theorem filter_pad_map_ops (n b h q : ℕ) (hh : h < b) :
    ((pad n b q).filter (Clause.active h)).map Clause.ops = padPath n h q := by
  by_cases hq : q = 0
  · by_cases hn : n ≤ h
    · have hnb : n < b := by omega
      have hact : Clause.active h ⟨n, b, [.coeff 0 1]⟩ = true := by
        simp [Clause.active, hn, hh]
      simp [pad, padPath, hq, hn, hnb, hact]
    · have hact : Clause.active h ⟨n, b, [.coeff 0 1]⟩ = false := by
        simp [Clause.active, hn]
      simp [pad, padPath, hq, hn, hact]
  · simp [pad, padPath, hq]

theorem filter_map_decorate_of_lt {s b id : ℕ} (hs : s < b) (right : Bool)
    (cs : List Clause) :
    ((cs.map (decorate id b right)).filter (Clause.active s)) =
      cs.map (decorate id b right) := by
  rw [List.filter_eq_self]
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  simp [Clause.active, decorate, hs]

/-- Sum-branch factorization of `paths`: for `s < b` every decorated
clause is outer-active, so `paths` is just the concatenation of the
decorated child clause ops (child clauses followed by padding). -/
theorem paths_sum_of_lt {s id b q : ℕ} (hs : s < b) (u v : Formula) :
    (Formula.sum id b u v).paths s q =
      (((u.clauses q ++ pad u.stageLen b q).map (decorate id b false)).map Clause.ops) ++
      (((v.clauses q ++ pad v.stageLen b q).map (decorate id b true)).map Clause.ops) := by
  simp only [paths, clauses, List.filter_append, List.map_append,
    filter_map_decorate_of_lt hs]

theorem eval_decorate_of_active {id b h : ℕ} {right : Bool} {x : R} {c : Clause}
    (hid : ∀ (lo hi : ℕ), lo ≤ h ∧ h < hi →
      act (.clockTest id right lo hi) x = x)
    (hc : c.lo ≤ h ∧ h < c.hi) :
    evalOps act x (decorate id b right c).ops =
      evalOps act (evalOps act x (branchPrefix id right)) c.ops := by
  rw [decorate_ops]
  show evalOps act (act (.clockTest id right c.lo c.hi) x) _ = _
  rw [hid c.lo c.hi hc, evalOps_append]

theorem eval_decorate_of_inactive {id b h : ℕ} {right : Bool} {x : R} {c : Clause}
    (hz : ∀ t, act t (0 : R) = 0)
    (hzero : ∀ (lo hi : ℕ), ¬(lo ≤ h ∧ h < hi) →
      act (.clockTest id right lo hi) x = 0)
    (hc : ¬(c.lo ≤ h ∧ h < c.hi)) :
    evalOps act x (decorate id b right c).ops = 0 := by
  rw [decorate_ops]
  show evalOps act (act (.clockTest id right c.lo c.hi) x) _ = _
  rw [hzero c.lo c.hi hc]
  exact evalOps_zero act hz _

/-- Evaluating decorated clauses: inactive child clauses vanish (clock test
forces zero, every later action preserves zero), active ones act as the
prefix (`phase` on the right, then `advance`) applied before child ops. -/
theorem evalClauses_map_decorate {id b h : ℕ} {right : Bool} (x : R)
    (hz : ∀ t, act t (0 : R) = 0)
    (hid : ∀ (lo hi : ℕ), lo ≤ h ∧ h < hi →
      act (.clockTest id right lo hi) x = x)
    (hzero : ∀ (lo hi : ℕ), ¬(lo ≤ h ∧ h < hi) →
      act (.clockTest id right lo hi) x = 0)
    (cs : List Clause) :
    evalClauses act x (cs.map (decorate id b right)) =
      evalPaths act (evalOps act x (branchPrefix id right))
        ((cs.filter (Clause.active h)).map Clause.ops) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c.lo ≤ h ∧ h < c.hi
      · have hact : Clause.active h c = true := by simp [Clause.active, hc]
        rw [List.filter_cons_of_pos hact]
        simp only [evalClauses, evalPaths, List.map_cons, List.sum_cons]
        rw [eval_decorate_of_active act hid hc]
        congr 1
      · have hact : Clause.active h c = false := by simp [Clause.active, hc]
        rw [List.filter_cons_of_neg (by simp [hact])]
        simp only [evalClauses, evalPaths, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        rw [eval_decorate_of_inactive act hz hzero hc, zero_add]
        exact ih

/-- One branch (left or right) of a sum: evaluating *all* decorated child
clauses (including padding) at initial clock `h` equals evaluating only
the child paths active at `h`, plus the padding identity path when
`q = 0 ∧ stageLen ≤ h`.  The branch prefix acts before those child paths. -/
theorem eval_decorated_branch {id b h q : ℕ} {right : Bool} (f : Formula) (x : R)
    (hh : h < b)
    (hz : ∀ t, act t (0 : R) = 0)
    (hid : ∀ (lo hi : ℕ), lo ≤ h ∧ h < hi →
      act (.clockTest id right lo hi) x = x)
    (hzero : ∀ (lo hi : ℕ), ¬(lo ≤ h ∧ h < hi) →
      act (.clockTest id right lo hi) x = 0) :
    evalClauses act x
        ((f.clauses q ++ pad f.stageLen b q).map (decorate id b right)) =
      evalPaths act (evalOps act x (branchPrefix id right))
        (f.paths h q ++ padPath f.stageLen h q) := by
  rw [evalClauses_map_decorate act x hz hid hzero]
  congr 1
  simp only [List.filter_append, List.map_append, paths,
    filter_pad_map_ops _ _ _ _ hh]

/-- An outer stage selects both branches. The two *source* clocks are
independent and neither has to equal the outer stage number. -/
theorem eval_paths_sum {id b s q : ℕ} (u v : Formula) (x : R)
    (hs : s < b) (h : Bool → ℕ) (hh : ∀ r, h r < b)
    (hz : ∀ t, act t (0 : R) = 0)
    (hid : ∀ (r : Bool) (lo hi : ℕ), lo ≤ h r ∧ h r < hi →
      act (.clockTest id r lo hi) x = x)
    (hzero : ∀ (r : Bool) (lo hi : ℕ), ¬(lo ≤ h r ∧ h r < hi) →
      act (.clockTest id r lo hi) x = 0) :
    evalPaths act x ((Formula.sum id b u v).paths s q) =
      evalPaths act (evalOps act x [.advance id false])
          (u.paths (h false) q ++ padPath u.stageLen (h false) q) +
        evalPaths act (evalOps act x [.phase id, .advance id true])
          (v.paths (h true) q ++ padPath v.stageLen (h true) q) := by
  rw [paths_sum_of_lt hs]
  rw [evalPaths_append, evalPaths_map_ops, evalPaths_map_ops]
  rw [eval_decorated_branch act u x (hh false) hz (hid false) (hzero false),
    eval_decorated_branch act v x (hh true) hz (hid true) (hzero true)]
  rfl

/-- Specialization before the padding point: only the child paths at `h`. -/
theorem eval_decorated_branch_of_lt_stageLen {id b h q : ℕ} {right : Bool}
    (f : Formula) (x : R) (hh : h < b) (hlt : h < f.stageLen)
    (hz : ∀ t, act t (0 : R) = 0)
    (hid : ∀ (lo hi : ℕ), lo ≤ h ∧ h < hi →
      act (.clockTest id right lo hi) x = x)
    (hzero : ∀ (lo hi : ℕ), ¬(lo ≤ h ∧ h < hi) →
      act (.clockTest id right lo hi) x = 0) :
    evalClauses act x
        ((f.clauses q ++ pad f.stageLen b q).map (decorate id b right)) =
      evalPaths act (evalOps act x (branchPrefix id right)) (f.paths h q) := by
  rw [eval_decorated_branch act f x hh hz hid hzero]
  simp [padPath, not_le.mpr hlt]

/-- Specialization at/after the padding point (`q = 0`): no child path is
active (intervals bounded by `stageLen`), leaving exactly the identity
path applied after the branch prefix. -/
theorem eval_decorated_branch_of_ge_stageLen {id b h q : ℕ} {right : Bool}
    (f : Formula) (x : R) (hh : h < b) (hq : q = 0) (hge : f.stageLen ≤ h)
    (hz : ∀ t, act t (0 : R) = 0)
    (hid : ∀ (lo hi : ℕ), lo ≤ h ∧ h < hi →
      act (.clockTest id right lo hi) x = x)
    (hzero : ∀ (lo hi : ℕ), ¬(lo ≤ h ∧ h < hi) →
      act (.clockTest id right lo hi) x = 0) :
    evalClauses act x
        ((f.clauses q ++ pad f.stageLen b q).map (decorate id b right)) =
      evalOps act (evalOps act x (branchPrefix id right)) [.coeff 0 1] := by
  rw [eval_decorated_branch act f x hh hz hid hzero,
    paths_eq_nil_of_stageLen_le f q h hge]
  simp [padPath, hq, hge, evalPaths]

#print axioms clause_hi_le_stageLen
#print axioms paths_sum_of_lt
#print axioms eval_paths_sum
#print axioms eval_decorated_branch_of_lt_stageLen
#print axioms eval_decorated_branch_of_ge_stageLen

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
