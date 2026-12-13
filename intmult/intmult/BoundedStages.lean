/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.BoundedProgramCompile
import OAI.Computability.IntegerMultiplication.Code.Move

/-! Fixed bounded execution of an input-supplied list of stage parameters. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot (VisitsAtMost)
open OAI.Computability.NearSquareRoot.Space

namespace TapeDeck

theorem pile_add (i : ℕ) (x : Tree) (r : Deck) (base : ℕ)
    (hr : ∀ j, (letters r j).length ≤ base) (j : ℕ) :
    (letters (pile i x r) j).length ≤ base + x.count := by
  by_cases h : j = i
  · subst j
    rw [letters_here, List.length_append, Tree.spell_length]
    simpa [Nat.add_comm] using Nat.add_le_add_left (hr i) x.count
  · rw [pile_far _ _ (Ne.symm h)]
    exact (hr j).trans (Nat.le_add_right ..)

private theorem split_bounded {i : ℕ} {e : Ltr} {rest : List Ltr} {p q r : Deck}
    {env : Env} {f : Option Ltr → Cmd} {t cap depth : ℕ}
    (head : letters p i = e :: rest)
    (tail : Function.update (letters p) i rest = letters q)
    (hp : ∀ j, (letters p j).length ≤ cap) (hd : 1 ≤ depth)
    (child : BoundedFits env (f (some e)) q r t cap depth) :
    BoundedFits env (.look i (fun o => .join (.pop i) (f o))) p r (t + 4) cap depth := by
  obtain ⟨n, hn, run⟩ := child
  refine ⟨1 + (1 + 1 + 1 + n), by omega, .look ?_⟩
  rw [head, List.head?_cons]
  refine .join (leftDepth := 0) ?_ run hd
  rw [← tail, ← show (letters p i).tail = rest by rw [head]; rfl]
  exact .pop hp

theorem bit_bounded {b : Bool} {r s : Deck} {i : ℕ} {leaf : Bool → Cmd}
    {pair : Cmd} {n cap depth : ℕ} {env : Env}
    (hp : ∀ j, (letters (pile i (.atom b) r) j).length ≤ cap) (hd : 1 ≤ depth)
    (h : BoundedFits env (leaf b) r s n cap depth) :
    BoundedFits env (splitRoot i leaf pair) (pile i (.atom b) r) s (n + 4) cap depth := by
  apply split_bounded (e := .bit b) (rest := letters r i) _ _ hp hd h
  · rw [letters_here]; rfl
  · funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

theorem pair_bounded {x y : Tree} {r s : Deck} {i : ℕ} {leaf : Bool → Cmd}
    {pair : Cmd} {n cap depth : ℕ} {env : Env}
    (hp : ∀ j, (letters (pile i (.fork x y) r) j).length ≤ cap) (hd : 1 ≤ depth)
    (h : BoundedFits env pair (pile i x (pile i y r)) s n cap depth) :
    BoundedFits env (splitRoot i leaf pair) (pile i (.fork x y) r) s (n + 4) cap depth := by
  apply split_bounded (e := .node) (rest := letters (pile i x (pile i y r)) i) _ _ hp hd h
  · simp [Tree.spell, List.append_assoc]
  · funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, pile_far _ _ (Ne.symm hj)]

end TapeDeck

open TapeDeck

/-- Run a bounded command on the first member of a pair, leaving its
second member on the original stack. -/
theorem boundedTask_left {J : Type*} {time space : J → ℕ} {input output : J → Tree}
    (task : BoundedTask time space input output) (park : J → Tree) :
    BoundedTask time (fun j => space j + (park j).count)
      (fun j => .fork (input j) (park j)) (fun j => .fork (output j) (park j)) := by
  obtain ⟨command, C, execute⟩ := task
  refine ⟨splitRoot 0 (fun _ => .pass) (command.join (pack 0)),
    C + 9, fun j env r base hr => ?_⟩
  let side := park j
  let h := C * (space j + 1)
  let dep := (C + 9) * (space j + side.count + 1)
  let cap := base + dep
  let parked := pile 0 side r
  let first := execute j env parked (base + side.count) (pile_add 0 side r base hr)
  have allowance : side.count + h + 1 ≤ dep := by
    dsimp only [dep, h]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have depth : h + 1 ≤ dep := by omega
  have positive : 1 ≤ dep := by omega
  have lengths : ∀ i, (letters (pile 0 (input j) parked) i).length ≤ base + side.count + h := by
    rcases first with ⟨n, _, run⟩
    exact run.start
  have beforePack : ∀ i, (letters (pile 0 (output j) parked) i).length ≤ base + side.count + h := by
    rcases first with ⟨n, _, run⟩
    exact run.finish
  have packB := BoundedFits.of_fits (fits_pack (output j) side r 0 env) (cap := cap) (depth := dep)
    (fun i => by
      change (letters (pile 0 (output j) parked) i).length + 1 ≤ cap
      have bound := beforePack i
      dsimp only [cap]
      omega) positive
  have entering : ∀ i, (letters (pile 0 (.fork (input j) side) r) i).length ≤ cap := by
    intro i
    by_cases atZero : i = 0
    · subst i
      have bound := lengths 0
      dsimp only [parked] at bound
      simp only [letters_here, List.length_append, Tree.spell_length, Tree.count] at bound ⊢
      dsimp [cap]
      omega
    · rw [pile_far _ _ (Ne.symm atZero)]
      exact (hr i).trans (Nat.le_add_right ..)
  have finish := (first.mono le_rfl (show base + side.count + h ≤ cap by dsimp [cap]; omega)
    le_rfl).join packB depth
  refine (pair_bounded (leaf := fun _ => .pass) entering positive finish).mono ?_ le_rfl le_rfl
  rw [Nat.add_mul]
  omega

variable {D A : Type*}

/-- Run a datum-dependent step once for each descriptor, in tape order. -/
def runStages (step : D → A → A) : List D → A → A
  | [], state => state
  | d :: ds, state => runStages step ds (step d state)

/-- Ghost invariant for a sequence of tape stages. -/
def ValidStages (ok : D → A → Prop) (step : D → A → A) : List D → A → Prop
  | [], _ => True
  | d :: ds, state => ok d state ∧ ValidStages ok step ds (step d state)

/-- A bound on the encoded size of every state, including the final result. -/
def SizedStages [Codec A] (cap : ℕ) (step : D → A → A) : List D → A → Prop
  | [], a => size a ≤ cap
  | d :: ds, a => size a ≤ cap ∧ SizedStages cap step ds (step d a)

theorem SizedStages.initial_le [Codec A] {cap : ℕ} {step : D → A → A}
    {ds : List D} {a : A} (h : SizedStages cap step ds a) : size a ≤ cap := by
  cases ds with
  | nil => exact h
  | cons => exact h.1

private def readStage (step : Cmd) : Cmd :=
  splitRoot 1 (fun _ => .pass)
    (((move 1 0 2).join (pack 0)).join (step.join (.again 0)))

/-- State volume and the subroutine budget at each stage. The descriptor
may contribute to the local budget without being charged on every iteration. -/
def StageBudget [Codec D] [Codec A] (cost : D → A → ℕ) (cap : ℕ)
    (step : D → A → A) : List D → A → Prop
  | [], a => size a ≤ cap
  | d :: ds, a => size a ≤ cap ∧ cost d a ≤ cap + size d + 1 ∧
      StageBudget cost cap step ds (step d a)

theorem StageBudget.initial_le [Codec D] [Codec A] {cost : D → A → ℕ} {cap : ℕ}
    {step : D → A → A} {ds : List D} {a : A}
    (h : StageBudget cost cap step ds a) : size a ≤ cap := by
  cases ds with
  | nil => exact h
  | cons => exact h.1

/-- Run a bounded subroutine on each descriptor, with unread descriptors
parked and workspace reused within a common bound on all states. -/
theorem runStages_bounded_separate [Codec D] [Codec A] {G : Type*}
    (ok : G → D → A → Prop) (step : D → A → A) (time space : G → D → A → ℕ)
    (one : BoundedTask (fun p : {p : G × D × A // ok p.1 p.2.1 p.2.2} => time p.val.1 p.val.2.1 p.val.2.2)
      (fun p => space p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2) (fun p => send (step p.val.2.1 p.val.2.2))) :
    let I := {p : G × ℕ × ℕ × List D × A //
      ValidStages (ok p.1) step p.2.2.2.1 p.2.2.2.2 ∧
        StageBudget (space p.1) p.2.2.1 step p.2.2.2.1 p.2.2.2.2 ∧
        StageBudget (time p.1) p.2.1 step p.2.2.2.1 p.2.2.2.2}
    BoundedTask (fun p : I => (p.val.2.1 + 1) * p.val.2.2.2.1.length + size p.val.2.2.2.1)
      (fun p => p.val.2.2.1 + size p.val.2.2.2.1) (fun p => send p.val.2.2.2)
      (fun p => send (runStages step p.val.2.2.2.1 p.val.2.2.2.2)) := by
  obtain ⟨cmd, C, execute⟩ := one
  let body := readStage cmd
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie body)),
    C + 200, fun ⟨⟨g, t, v, input, initial⟩, ⟨valid, sized, timed⟩⟩ env r base hr => ?_⟩
  let w := size input
  let bulk := v + w + 1
  let depth := (C + 200) * bulk
  let cap := base + depth
  let perStage := (C + 100) * (t + 1)
  have enough : C * bulk + 43 * bulk + 10 ≤ depth := by
    dsimp [depth]
    rw [Nat.add_mul]
    have : 1 ≤ bulk := by dsimp [bulk]; omega
    omega
  have positive : 1 ≤ depth := by omega
  have all : ∀ (ds : List D) (s : A), ValidStages (ok g) step ds s → size ds ≤ w →
      StageBudget (space g) v step ds s → StageBudget (time g) t step ds s →
      BoundedFits (body :: env) body (pile 1 (send ds) (pile 0 (send s) r))
        (pile 0 (send (runStages step ds s)) r)
        (perStage * ds.length + (C + 100) * size ds) cap depth := by
    intro ds
    induction ds with
    | nil =>
      intro s _ _ bounded _
      have hs := bounded.initial_le
      have hsDeck := pile_add 0 (send s) r base hr
      have room : base + size s + 1 ≤ cap := by
        dsimp [bulk, cap] at *
        omega
      have endRun := BoundedFits.of_fits (Fits.pass (env := body :: env) (pile 0 (send s) r))
        (cap := cap) (depth := depth)
        (fun j => (Nat.add_le_add_right (hsDeck j) 1).trans room) positive
      have b := bit_bounded (b := false) (leaf := fun _ => .pass)
        (pair := ((move 1 0 2).join (pack 0)).join (cmd.join (.again 0)))
        (fun j => (pile_add 1 (.atom false) _ _ hsDeck j).trans room) positive endRun
      exact b.mono (by simp) le_rfl le_rfl
    | cons d ds ih =>
      intro s good hw bounded duration
      obtain ⟨allowed, after⟩ := good
      obtain ⟨hs, localBudget, boundedAfter⟩ := bounded
      obtain ⟨_, localTime, timedAfter⟩ := duration
      have smallTail : size ds ≤ w := (by rw [size_cons] at hw; omega)
      have datum : size d + size ds + 1 ≤ w := by simpa only [size_cons] using hw
      let before := pile 0 (send s) r
      let rest := pile 1 (send ds) r
      have restBound := pile_add 1 (send ds) r base hr
      have beforeBound := pile_add 0 (send s) r base hr
      have movePack := (fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
        (send d) (body :: env) (pile 0 (send s) (pile 1 (send ds) r))).join
        (fits_pack (send d) (send s) rest 0 (body :: env))
      have chargePrefix : 42 * size d + 3 + 1 ≤ depth := by dsimp [bulk] at *; omega
      have early := BoundedFits.of_fits movePack (cap := cap) (depth := 42 * size d + 3)
        (fun j => by
          have b := pile_add 1 (send d) (pile 0 (send s) rest) (base + size ds + size s)
            (pile_add 0 (send s) rest (base + size ds) restBound) j
          refine (Nat.add_le_add_right b (42 * size d + 1 + 2)).trans ?_
          change base + size ds + size s + size d + (42 * size d + 1 + 2) ≤ cap
          dsimp [bulk, cap] at *
          omega)
        (by change 42 * size d + 1 + 2 ≤ _; omega)
      have phase := execute ⟨(g, d, s), allowed⟩ (body :: env) rest (base + size ds) restBound
      have pLocal : C * (space g d s + 1) ≤ C * bulk := by
        apply Nat.mul_le_mul_left
        dsimp [bulk]
        omega
      have capLocal : (base + size ds) + C * (space g d s + 1) ≤ cap :=
        (Nat.add_le_add_left pLocal _).trans (by dsimp [bulk, cap] at *; omega)
      have depthLocal : C * (space g d s + 1) + 1 ≤ depth :=
        (Nat.add_le_add_right pLocal 1).trans (by omega)
      have later := (ih (step d s) after smallTail boundedAfter timedAfter).again0
      rw [pile_comm 1 (send ds) r 0 (send (step d s)) (by decide)] at later
      have next := (phase.mono le_rfl capLocal le_rfl).join later depthLocal
      have fullPrefix := early.join next chargePrefix
      rw [← pile_comm 1 (send ds) r 0 (send s) (by decide)] at fullPrefix
      have enter : ∀ j, (letters (pile 1 (send (d :: ds)) before) j).length ≤ cap := by
        intro j
        apply (pile_add 1 (send (d :: ds)) before (base + size s) beforeBound j).trans
        change base + size s + size (d :: ds) ≤ cap
        exact (Nat.add_le_add (Nat.add_le_add_left hs base) hw).trans
          (by dsimp [bulk, cap] at *; omega)
      have full := pair_bounded (leaf := fun _ => .pass) enter positive fullPrefix
      refine full.mono ?_ le_rfl le_rfl
      change 42 * size d + 1 + 2 + (C * (time g d s + 1) +
        (perStage * ds.length + (C + 100) * size ds + 1) + 2) + 2 + 4 ≤ _
      have costForStep : C * (time g d s + 1) + 42 * size d + 12 ≤
          perStage + (C + 100) * (size d + 1) := by
        have sizePair : time g d s + 1 ≤ (t + 1) + (size d + 1) := by
          omega
        have mult := Nat.mul_le_mul_left C sizePair
        rw [Nat.mul_add C (t + 1) (size d + 1)] at mult
        dsimp [perStage]
        rw [Nat.add_mul C 100 (t + 1), Nat.add_mul C 100 (size d + 1)]
        have extra : 42 * size d + 12 ≤ 100 * (t + 1) + 100 * (size d + 1) := by omega
        simpa only [size_prod, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.add_le_add mult extra
      simp only [List.length_cons, size_cons, Nat.mul_add, Nat.mul_one] at costForStep ⊢
      omega
  have setup := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
    (send input) env (pile 0 (send initial) r)
  have run := (all input initial valid le_rfl sized timed).tie
  have initialSize := sized.initial_le
  have setupB := BoundedFits.of_fits setup (cap := cap) (depth := 42 * w)
    (fun j => by
      have deck := pile_add 0 (send input) _ (base + v)
        (fun k => (pile_add 0 (send initial) r base hr k).trans (Nat.add_le_add_left initialSize base)) j
      refine (Nat.add_le_add_right deck (42 * w)).trans ?_
      change base + v + w + 42 * w ≤ cap
      dsimp [bulk, cap] at *
      omega) (by rfl)
  have out := pair_bounded (leaf := fun _ => .pass)
    (fun j => (pile_add 0 (send (input, initial)) r base hr j).trans (by
      change base + (w + size initial + 1) ≤ cap
      dsimp [bulk, cap] at *
      omega)) positive (setupB.join run (by dsimp [bulk] at *; omega))
  refine out.mono ?_ le_rfl le_rfl
  change 42 * w + (perStage * input.length + (C + 100) * w + 1) + 2 + 4 ≤
    (C + 200) * ((t + 1) * input.length + w + 1)
  have main : perStage * input.length ≤ (C + 200) * ((t + 1) * input.length) := by
    rw [show perStage = (C + 100) * (t + 1) by rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul C 200 w]
  rw [Nat.add_mul C 100 w]
  omega

/-- Run a bounded subroutine on each descriptor, with unread descriptors
parked and workspace reused within a common bound on all states. -/
theorem runStages_bounded_budget [Codec D] [Codec A] {G : Type*}
    (ok : G → D → A → Prop) (step : D → A → A) (cost : G → D → A → ℕ)
    (one : BoundedTask (fun p : {p : G × D × A // ok p.1 p.2.1 p.2.2} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => cost p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2) (fun p => send (step p.val.2.1 p.val.2.2))) :
    let I := {p : G × ℕ × List D × A //
      ValidStages (ok p.1) step p.2.2.1 p.2.2.2 ∧
        StageBudget (cost p.1) p.2.1 step p.2.2.1 p.2.2.2}
    BoundedTask (fun p : I => (p.val.2.1 + 1) * p.val.2.2.1.length + size p.val.2.2.1)
      (fun p => p.val.2.1 + size p.val.2.2.1) (fun p => send p.val.2.2)
      (fun p => send (runStages step p.val.2.2.1 p.val.2.2.2)) := by
  intro I
  exact (runStages_bounded_separate ok step cost cost one).on (fun p : I =>
    ⟨(p.val.1, p.val.2.1, p.val.2.1, p.val.2.2), p.property.1, p.property.2, p.property.2⟩)

/-- A stage charged by its encoded input can use a cap on the state alone. -/
theorem runStages_bounded_withCap [Codec D] [Codec A] (ok : D → A → Prop) (step : D → A → A)
    (one : BoundedTask (fun p : {p : D × A // ok p.1 p.2} => size p.val)
      (fun p => size p.val) (fun p => send p.val) (fun p => send (step p.val.1 p.val.2))) :
    BoundedTask
      (fun p : {p : ℕ × List D × A // ValidStages ok step p.2.1 p.2.2 ∧
          SizedStages p.1 step p.2.1 p.2.2} =>
        (p.val.1 + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => p.val.1 + size p.val.2.1) (fun p => send p.val.2)
      (fun p => send (runStages step p.val.2.1 p.val.2.2)) := by
  have transfer (cap : ℕ) (ds : List D) (s : A) (sized : SizedStages cap step ds s) :
      StageBudget (fun d a => size (d, a)) cap step ds s := by
    induction ds generalizing s with
    | nil => exact sized
    | cons d ds ih =>
      refine ⟨sized.1, ?_, ih _ sized.2⟩
      change size (d, s) ≤ cap + size d + 1
      simp only [size_prod]
      have := sized.1
      omega
  have call := one.on (fun p : {p : Unit × D × A // ok p.2.1 p.2.2} =>
    ⟨p.val.2, p.property⟩)
  exact (runStages_bounded_budget (fun (_ : Unit) => ok) step (fun _ d s => size (d, s)) call).on
    (fun p : {p : ℕ × List D × A // ValidStages ok step p.2.1 p.2.2 ∧
        SizedStages p.1 step p.2.1 p.2.2} =>
      ⟨((), p.val), p.property.1, transfer _ _ _ p.property.2⟩)

/-- Nonincreasing stage state sizes let the initial input supply the bound. -/
theorem runStages_bounded [Codec D] [Codec A] (ok : D → A → Prop) (step : D → A → A)
    (one : BoundedTask (fun p : {p : D × A // ok p.1 p.2} => size p.val)
      (fun p => size p.val) (fun p => send p.val) (fun p => send (step p.val.1 p.val.2)))
    (sizeStep : ∀ d a, ok d a → size (step d a) ≤ size a) :
    BoundedTask
      (fun p : {p : List D × A // ValidStages ok step p.1 p.2} =>
        (size p.val.2 + 1) * p.val.1.length + size p.val.1)
      (fun p => size p.val.2 + size p.val.1) (fun p => send p.val)
      (fun p => send (runStages step p.val.1 p.val.2)) := by
  have sized (cap : ℕ) (ds : List D) (a : A) (valid : ValidStages ok step ds a)
      (ha : size a ≤ cap) : SizedStages cap step ds a := by
    induction ds generalizing a with
    | nil => exact ha
    | cons d ds ih => exact ⟨ha, ih _ valid.2 ((sizeStep d a valid.1).trans ha)⟩
  exact (runStages_bounded_withCap ok step one).on (fun (p : {p : List D × A //
      ValidStages ok step p.1 p.2}) =>
    ⟨(size p.val.2, p.val.1, p.val.2), p.property, sized _ _ _ p.property le_rfl⟩)

/-- Release a bounded command on its encoded inputs under the pinned
multitape model. The output-copy cost is recorded explicitly. -/
theorem releaseBoundedTask {J : Type*} {time space : J → ℕ} {input output : J → Tree}
    (task : BoundedTask time space input output) :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : Ltr → X) (blank : X) (inp out : I) (start : Q) (machine : TM.Rule X Q I)
      (C K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ j, ∃ (load : I → TM.Tape X) (done : TM.Config X Q I) (n : ℕ),
        load inp = TM.Tape.loaded blank ((input j).spell.map sym) ∧
        (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
        Trace (TM.advance machine) ⟨start, load⟩ n done ∧ TM.advance machine done = none ∧
        TM.whole blank ((output j).spell.map sym) (done.tape out) ∧
        n ≤ 2 * (C * (time j + 1)) + 1 + (output j).count ∧
        VisitsAtMost machine ⟨start, load⟩ n (K * (4 * (C * (space j + 1)) + 5)) := by
  let : Fintype Ltr := ⟨{.node, .sep, .bit true, .bit false}, by
    intro a
    cases a with
    | node | sep => simp
    | bit b => cases b <;> simp⟩
  obtain ⟨command, C, certificate⟩ := task
  obtain ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, K, inject, separate, distinct,
    release⟩ := bounded_release command
  refine ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K,
    inject, separate, distinct, fun j => ?_⟩
  let empty : Deck := fun _ => []
  have encode (x : Tree) : letters (pile 0 x empty) = fun i => if i = 0 then x.spell else [] := by
    funext i
    rw [letters_pile]
    simp [empty, letters, Function.update_apply]
  obtain ⟨n, timeBound, run⟩ := certificate j [] empty 0 (by intro i; rfl)
  rw [encode] at run
  simp only [Nat.zero_add] at run
  obtain ⟨load, done, loaded, blanked, execution, stopped, written, visits⟩ := release _ _ _ _ _ run
  have outList : letters (pile 0 (output j) empty) 0 = (output j).spell := by
    simp [letters, empty]
  rw [outList] at written execution visits
  rw [max_self] at visits
  refine ⟨load, done, _, loaded, blanked, execution, stopped, written, ?_, visits⟩
  rw [Tree.spell_length]
  omega

#print axioms runStages_bounded_withCap
#print axioms runStages_bounded
#print axioms releaseBoundedTask
#print axioms boundedTask_left

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
