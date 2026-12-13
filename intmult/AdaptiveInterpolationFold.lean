/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBank

/-! A shared-state serial fold for interpolation samples.

The table contains candidate nodes once. The indexed-pass state contains the
shared digit bank and one accumulator. Each node consumer receives only the
current node and that state, then returns the updated bank and accumulator.
In particular, this interface has no completed-sample prefix. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

private def interpolationFoldState {Node D C : Type*} [Codec D] [Codec C]
    (nodes : List Node) (digits : D) (initial : C)
    (step : D → Node → C → C) (j : ℕ) : Tree :=
  send (digits, (nodes.take j).foldl (fun acc node => step digits node acc) initial)

private def interpolationFoldAcc {Node D C : Type*}
    (nodes : List Node) (digits : D) (initial : C)
    (step : D → Node → C → C) : C :=
  nodes.foldl (fun acc node => step digits node acc) initial

private def interpolationListMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (interpolationListMax xs)

private theorem le_interpolationListMax {xs : List ℕ} {x : ℕ}
    (hx : x ∈ xs) : x ≤ interpolationListMax xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact le_trans (ih hx) (Nat.le_max_right _ _)

private def interpolationFoldVolume {Node D C : Type*} [Codec Node] [Codec D] [Codec C]
    [Inhabited Node] (space : Node × (D × C) → ℕ)
    (nodes : List Node) (digits : D) (initial : C)
    (update : D → Node → C → C) : ℕ :=
  max (Task.forest (fun j => send (nodes[j]?.getD default))
      (List.range nodes.length)).count
    (max
      (interpolationListMax ((List.range (nodes.length + 1)).map
        (fun j => (interpolationFoldState nodes digits initial update j).count)))
      (interpolationListMax ((List.range nodes.length).map
        (fun j => space (nodes[j]?.getD default,
          (digits, (nodes.take j).foldl (fun acc node => update digits node acc) initial))))))

private theorem interpolationForestRangeSend {R : Type*} [Inhabited R] [Codec R]
    (rows : List R) :
    Task.forest (fun j => send (rows[j]?.getD default)) (List.range rows.length) = send rows := by
  rw [← Task.forest_map, Task.forest_send]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [h₂]

private theorem boundedTask_exists {I : Type*} {t s : I → ℕ}
    {f g : I → Tree} (task : BoundedTask t s f g) :
    ∃ t s, BoundedTask t s f g := ⟨t, s, task⟩

private theorem interpolationPairTask {A B X Y : Type*} [Codec A] [Codec B]
    [Codec X] [Codec Y] {t : A → ℕ} {s : B → ℕ} {f : A → X} {g : B → Y}
    (left : Computes t f) (right : Computes s g) :
    Computes (fun p : A × B => t p.1 + (size (f p.1) + s p.2))
      (fun p => (f p.1, g p.2)) :=
  ((left.on Prod.fst).left (fun p : A × B => send p.2)).compose
    ((right.on Prod.snd).right (fun p : A × B => send (f p.1)))

/-- Run a bounded accumulator update once for each node, keeping the digit
bank shared and retaining only the accumulator between iterations. `consume`
is the per-node raw sample call followed by the caller's accumulator update.
The three bounds state precisely the live-state, table, and transient-workspace
conditions required by the pinned indexed pass. -/
theorem sharedInterpolationFold_bounded
    {Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (time space : Node × (D × C) → ℕ)
    (initial : C) (update : D → Node → C → C)
    (consume : BoundedTask time space
      (fun p : Node × (D × C) => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)))
    (volume : List Node × D → ℕ)
    (tableBound : ∀ p, (Task.forest (fun j => send ((p.1)[j]?.getD default))
      (List.range p.1.length)).count ≤ volume p)
    (stateBound : ∀ p j, j ≤ p.1.length →
      (interpolationFoldState p.1 p.2 initial update j).count ≤ volume p)
    (workspaceBound : ∀ p j, j < p.1.length →
      space ((p.1[j]?.getD default),
        (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) ≤ volume p) :
    BoundedTask
      (fun p : List Node × D =>
        ((∑ j ∈ Finset.range p.1.length,
          (time ((p.1[j]?.getD default),
            (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) +
            (send ((p.1[j]?.getD default))).count + 1)) + 1) +
          size (p.2, interpolationFoldAcc p.1 p.2 initial update))
      (fun p => max (volume p)
        ((send (p.2, interpolationFoldAcc p.1 p.2 initial update)).count +
          size (p.2, interpolationFoldAcc p.1 p.2 initial update)))
      (fun p => send (p.1, (p.2, initial)))
      (fun p => send (p.2, interpolationFoldAcc p.1 p.2 initial update)) := by
  let n (p : List Node × D) := p.1.length
  let table (p : List Node × D) (j : ℕ) := send (p.1[j]?.getD default)
  let state (p : List Node × D) (j : ℕ) :=
    interpolationFoldState p.1 p.2 initial update j
  let cost (p : List Node × D) (j : ℕ) :=
    time (p.1[j]?.getD default,
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial))
  let scratch (p : List Node × D) (j : ℕ) :=
    space (p.1[j]?.getD default,
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial))
  have transition (p : List Node × D) (j : ℕ) (hj : j < n p) :
      state p (j + 1) = send (p.2,
        update p.2 (p.1[j]) ((p.1.take j).foldl
          (fun acc node => update p.2 node acc) initial)) := by
    simp only [state, interpolationFoldState, n]
    rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
    simp
  have step : BoundedTask
      (fun q : (p : List Node × D) × Fin (n p) => cost q.1 q.2.val)
      (fun q => scratch q.1 q.2.val)
      (fun q => .fork (table q.1 q.2.val) (state q.1 q.2.val))
      (fun q => state q.1 (q.2.val + 1)) := by
    have lifted := consume.on (fun q : (p : List Node × D) × Fin (n p) =>
      ((q.1.1[q.2.val]?.getD default),
        (q.1.2, (q.1.1.take q.2.val).foldl
          (fun acc node => update q.1.2 node acc) initial)))
    refine lifted.conform ?_ ?_ ?_ ?_
    · intro q
      simp [cost, interpolationFoldState, n, q.2.isLt]
    · intro q
      simp [scratch, n, q.2.isLt]
    · intro q
      simp [table, state, interpolationFoldState, n, q.2.isLt]
    · intro q
      rw [transition q.1 q.2.val q.2.isLt]
      simp [n, q.2.isLt]
  have forest (p : List Node × D) :
      Task.forest (table p) (List.range (n p)) = send p.1 := by
    simpa [table, n] using interpolationForestRangeSend p.1
  have indexed := BoundedTask.indexedPasses n table state cost scratch volume step
    (fun p => tableBound p)
    (fun p j hj => stateBound p j (by simpa [n] using hj))
    (fun p j hj => workspaceBound p j (by simpa [n] using hj))
  have finishEasy : Easy (fun p : D × C => p) := Easy.identity
  have finish := BoundedTask.of_time finishEasy
  have finished := indexed.compose (finish.on (fun p : List Node × D =>
    (p.2, (p.1.take p.1.length).foldl
      (fun acc node => update p.2 node acc) initial)))
  refine finished.conform ?_ ?_ ?_ ?_
  · intro p
    simp [n, cost, table, interpolationFoldAcc]
  · intro p
    simp [state, interpolationFoldState, n, interpolationFoldAcc]
  · intro p
    rw [forest]
    simp [state, interpolationFoldState, n, send_prod]
  · intro p
    simp [state, interpolationFoldState, n, interpolationFoldAcc]

#print axioms sharedInterpolationFold_bounded

private theorem interpolationFoldVolume_tableBound
    {Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (space : Node × (D × C) → ℕ) (initial : C)
    (update : D → Node → C → C) (p : List Node × D) :
    (Task.forest (fun j => send (p.1[j]?.getD default))
      (List.range p.1.length)).count ≤ interpolationFoldVolume space p.1 p.2 initial update := by
  change (Task.forest (fun j => send (p.1[j]?.getD default))
      (List.range p.1.length)).count ≤ max _ _
  exact Nat.le_max_left _ _

private theorem interpolationFoldVolume_stateBound
    {Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (space : Node × (D × C) → ℕ) (initial : C)
    (update : D → Node → C → C) (p : List Node × D) (j : ℕ)
    (hj : j ≤ p.1.length) :
    (interpolationFoldState p.1 p.2 initial update j).count ≤
      interpolationFoldVolume space p.1 p.2 initial update := by
  have hmem : j ∈ List.range (p.1.length + 1) := by simp; omega
  have hmap : (interpolationFoldState p.1 p.2 initial update j).count ∈
      (List.range (p.1.length + 1)).map
        (fun i => (interpolationFoldState p.1 p.2 initial update i).count) :=
    List.mem_map.mpr ⟨j, hmem, rfl⟩
  have hmax := le_interpolationListMax hmap
  change (interpolationFoldState p.1 p.2 initial update j).count ≤
    max _ (max _ _)
  exact le_trans hmax (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem interpolationFoldVolume_workspaceBound
    {Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (space : Node × (D × C) → ℕ) (initial : C)
    (update : D → Node → C → C) (p : List Node × D) (j : ℕ)
    (hj : j < p.1.length) :
    space ((p.1[j]?.getD default),
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) ≤
      interpolationFoldVolume space p.1 p.2 initial update := by
  have hmem : j ∈ List.range p.1.length := by simp; omega
  have hmap : space ((p.1[j]?.getD default),
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) ∈
      (List.range p.1.length).map (fun i =>
        space ((p.1[i]?.getD default),
          (p.2, (p.1.take i).foldl (fun acc node => update p.2 node acc) initial))) :=
    List.mem_map.mpr ⟨j, hmem, rfl⟩
  have hmax := le_interpolationListMax hmap
  change space ((p.1[j]?.getD default),
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) ≤
    max _ (max _ _)
  exact le_trans hmax (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Generic bounded serial fold for a caller-supplied node table. This is the
table-preserving form used by the carry/repack scan: the table is input data,
and the implementation keeps only the current accumulator alongside it. -/
theorem sharedListAccumulatorFold_bounded
    {Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (time space : Node × (D × C) → ℕ)
    (initial : C) (update : D → Node → C → C)
    (consume : BoundedTask time space
      (fun p : Node × (D × C) => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2))) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : List Node × D => send p)
      (fun p => send (p.2, interpolationFoldAcc p.1 p.2 initial update)) := by
  let volume (p : List Node × D) :=
    interpolationFoldVolume space p.1 p.2 initial update
  have fold := sharedInterpolationFold_bounded time space initial update consume volume
    (fun p => interpolationFoldVolume_tableBound space initial update p)
    (fun p j hj => interpolationFoldVolume_stateBound space initial update p j hj)
    (fun p j hj => interpolationFoldVolume_workspaceBound space initial update p j hj)
  have prepareEasy : Easy (fun p : List Node × D => (p.1, (p.2, initial))) := by
    fun_prop
  have prepare := BoundedTask.of_time prepareEasy
  have full := prepare.compose (fold.on (fun p : List Node × D => (p.1, p.2)))
  exact boundedTask_exists full

#print axioms sharedListAccumulatorFold_bounded

private theorem interpolationFold_listInvariant
    {Node D : Type*} (digits : D)
    (update : D → Node → List Word → List Word) (P : List Word → Prop)
    (hstep : ∀ acc node, P acc → P (update digits node acc)) :
    ∀ (xs : List Node) (acc : List Word), P acc →
      P (xs.foldl (fun acc node => update digits node acc) acc) := by
  intro xs
  induction xs with
  | nil => intro acc hacc; simpa using hacc
  | cons node xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih (update digits node acc) (hstep acc node hacc)

/-- Compose runtime generation of the consecutive node table with the
sample-free serial accumulator fold. The input digit bank is represented once;
the accumulator consumer is invoked in place for each generated node. -/
theorem sharedRuntimeSampleFold_bounded
    (u r : ℕ) (hr : 0 < r) {C : Type*} [Codec C]
    [Inhabited (SharedSampleCandidateWord r)]
    (time space : SharedSampleCandidateWord r ×
      (SharedInterpolationDigits u r × C) → ℕ)
    (initial : C) (update : SharedInterpolationDigits u r →
      SharedSampleCandidateWord r → C → C)
    (consume : BoundedTask time space
      (fun p : SharedSampleCandidateWord r × (SharedInterpolationDigits u r × C) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2))) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (p.1, interpolationFoldAcc
        (sharedSampleCandidateWords r hr) p.1 initial update)) := by
  have generated := interpolationPairTask
    (Easy.identity : Computes size (fun d : SharedInterpolationDigits u r => d))
    (sharedSampleCandidateWords_computes r hr)
  have generatedTask := BoundedTask.of_time generated
  have generatedTask' : BoundedTask _ _
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (p.1, sharedSampleCandidateWords r hr)) :=
    generatedTask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp)
  have reorderEasy : Easy (fun p : SharedInterpolationDigits u r ×
      List (SharedSampleCandidateWord r) => (p.2, (p.1, initial))) := by
    fun_prop
  have reorder := BoundedTask.of_time
    (show Computes size (fun p : SharedInterpolationDigits u r ×
      List (SharedSampleCandidateWord r) => (p.2, (p.1, initial))) from reorderEasy)
  let volume (p : List (SharedSampleCandidateWord r) × SharedInterpolationDigits u r) :=
    interpolationFoldVolume space p.1 p.2 initial update
  have fold := sharedInterpolationFold_bounded time space initial update consume volume
    (fun p => interpolationFoldVolume_tableBound space initial update p)
    (fun p j hj => interpolationFoldVolume_stateBound space initial update p j hj)
    (fun p j hj => interpolationFoldVolume_workspaceBound space initial update p j hj)
  have reorderOn := reorder.on (fun p : SharedInterpolationDigits u r × Unit =>
    (p.1, sharedSampleCandidateWords r hr))
  have prepared0 := generatedTask'.compose reorderOn
  have prepared : BoundedTask _ _
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (sharedSampleCandidateWords r hr, (p.1, initial))) :=
    prepared0.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [send_prod]) (fun _ => rfl)
  have foldOn := fold.on (fun p : SharedInterpolationDigits u r × Unit =>
    (sharedSampleCandidateWords r hr, p.1))
  have combined := prepared.compose foldOn
  have combined' : BoundedTask _ _
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (p.1, interpolationFoldAcc
        (sharedSampleCandidateWords r hr) p.1 initial update)) :=
    combined.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [send_prod]) (fun _ => rfl)
  exact boundedTask_exists combined'

#print axioms sharedRuntimeSampleFold_bounded

/-- Compose one sample call with a bounded accumulator update. The node and
digit bank are copied only into the current call frame; the state branch keeps
one shared digit bank and the current accumulator. The returned task has the
exact consumer ABI required by `sharedRuntimeSampleFold_bounded`. -/
theorem interpolationConsumer_of_call_and_update
    {A D C : Type*} [Codec A] [Codec D] [Codec C]
    (callTime callSpace : A × D → ℕ) (sample : A × D → Word)
    (call : BoundedTask callTime callSpace
      (fun p : A × D => send p)
      (fun p => send (sample p)))
    (updateTime updateSpace : Word × (A × (D × C)) → ℕ)
    (update : D → A → C → C)
    (updateTask : BoundedTask updateTime updateSpace
      (fun p : Word × (A × (D × C)) => send p)
      (fun p => send (p.2.2.1, update p.2.2.1 p.2.1 p.2.2.2))) :
    ∃ time space, BoundedTask time space
      (fun p : A × (D × C) => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
  let prepare (p : A × (D × C)) : (A × D) × (A × (D × C)) :=
    ((p.1, p.2.1), (p.1, p.2))
  have prepareEasy : Easy prepare := by
    dsimp [prepare]
    fun_prop
  have prepareTask : Computes size prepare := prepareEasy
  have prepareBounded := BoundedTask.of_time prepareTask
  let rawInput (p : (A × D) × (A × (D × C))) := p.1
  let rawState (p : (A × D) × (A × (D × C))) := send p.2
  have called := (call.on rawInput).left rawState
  let postInput (p : (A × D) × (A × (D × C))) := (sample p.1, p.2)
  have updated0 := updateTask.on postInput
  have updated : BoundedTask (fun p => updateTime (postInput p))
      (fun p => updateSpace (postInput p))
      (fun p => (send (sample p.1)).fork (send p.2))
      (fun p => send (p.2.2.1, update p.2.2.1 p.2.1 p.2.2.2)) := by
    exact updated0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [postInput, send_prod]) (fun p => by simp [postInput])
  have callAndUpdate := called.compose updated
  let consumerTime (p : A × (D × C)) :=
    callTime (p.1, p.2.1) + updateTime (postInput (prepare p))
  let consumerSpace (p : A × (D × C)) :=
    max (callSpace (p.1, p.2.1) + (send p).count)
      (updateSpace (postInput (prepare p)))
  have callAndUpdateOn := callAndUpdate.on prepare
  have callAndUpdate' : BoundedTask consumerTime consumerSpace
      (fun p : A × (D × C) => send (prepare p))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
    exact callAndUpdateOn.conform
      (fun p => by simp [consumerTime, prepare, rawInput, postInput])
      (fun p => by simp [consumerSpace, prepare, rawInput, rawState, postInput])
      (fun p => by simp [prepare, rawInput, rawState, send_prod])
      (fun p => by simp [prepare, postInput])
  have prepared := prepareBounded.compose callAndUpdate'
  have combined : BoundedTask
      (fun p : A × (D × C) => size p + consumerTime p)
      (fun p => max ((send p).count + size p) (consumerSpace p))
      (fun p : A × (D × C) => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
    refine prepared.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro p
      simp [prepare, send_prod]
    · intro p
      simp [prepare, rawInput, rawState, postInput, send_prod]
  exact boundedTask_exists combined

#print axioms interpolationConsumer_of_call_and_update

private def sharedFoldRowInput {u r : ℕ}
    (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) :
    SharedSampleInput u r := by
  refine ⟨(p.1.1, p.2.1.1, p.2.1.2), ?_⟩
  exact ⟨p.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

private def sharedFoldRowWord {u r : ℕ}
    (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) : Word :=
  sharedSampleRowResult (sharedFoldRowInput p)

/-- Specialize the consumer bridge to the actual shared-bank raw sample call.
The remaining `updateTask` performs the signed coefficient accumulation from
the sample word and the current node/state. -/
theorem sharedSampleConsumer_of_raw_and_update
    (u r t v : ℕ) (hr : 0 < r) {C : Type*} [Codec C]
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)))
    (updateTime updateSpace : Word ×
      (SharedSampleCandidateWord r ×
        (SharedInterpolationDigits u r × C)) → ℕ)
    (update : SharedInterpolationDigits u r →
      SharedSampleCandidateWord r → C → C)
    (updateTask : BoundedTask updateTime updateSpace
      (fun p : Word × (SharedSampleCandidateWord r ×
        (SharedInterpolationDigits u r × C)) => send p)
      (fun p => send (p.2.2.1,
        update p.2.2.1 p.2.1 p.2.2.2))) :
    ∃ time space, BoundedTask time space
      (fun p : SharedSampleCandidateWord r ×
        (SharedInterpolationDigits u r × C) =>
          .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
  let A := SharedSampleCandidateWord r
  let D := SharedInterpolationDigits u r
  let rowPrepare (p : A × D) :=
    (tally (interpolationOperandWidth u r), (p.1.1, p.2.1))
  have rowPrepareEasy : Easy rowPrepare := by
    have nodeValue : Easy (fun a : A => a.1) := by
      have id : Easy (fun a : A => a) := Easy.identity
      exact id.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have digitsValue : Easy (fun d : D => d.1) := by
      have id : Easy (fun d : D => d) := Easy.identity
      exact id.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have nodeVal : Easy (fun p : A × D => p.1.1) := by
      exact (Easy.fst.compose nodeValue).conform
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have digitsVal : Easy (fun p : A × D => p.2.1) := by
      exact (Easy.snd.compose digitsValue).conform
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have payload : Easy (fun p : A × D => (p.1.1, p.2.1)) :=
      nodeVal.pair digitsVal
    have withTally := (Easy.const (tally (interpolationOperandWidth u r))).pair payload
    exact withTally.conform (fun _ => rfl) (fun _ => rfl) (fun _ => by rfl)
  have rowPrepareTask : Computes size rowPrepare := rowPrepareEasy
  have sampleCall := sharedSampleCall_bounded u r t v raw
  have callTask := (BoundedTask.of_time rowPrepareTask).compose
    (sampleCall.on sharedFoldRowInput)
  obtain ⟨callTime, callSpace, callTask⟩ := boundedTask_exists callTask
  have callTask' : BoundedTask callTime callSpace
      (fun p : A × D => send p)
      (fun p => send (sharedFoldRowWord p)) := by
    exact callTask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => by rfl)
  exact interpolationConsumer_of_call_and_update
    callTime callSpace sharedFoldRowWord callTask' updateTime updateSpace update updateTask

#print axioms sharedSampleConsumer_of_raw_and_update

/-- Full candidate-node generation plus ordered sample calls under the raw
multiplier and signed-update task hypotheses. The shared operand bank enters
once, and the output carries only the final accumulator rather than a sample
product list. -/
theorem sharedRuntimeSampleFold_of_raw_update
    (u r t v : ℕ) (hr : 0 < r)
    [Inhabited (SharedSampleCandidateWord r)]
    {C : Type*} [Codec C]
    (initial : C)
    (update : SharedInterpolationDigits u r →
      SharedSampleCandidateWord r → C → C)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)))
    (updateTime updateSpace : Word ×
      (SharedSampleCandidateWord r ×
        (SharedInterpolationDigits u r × C)) → ℕ)
    (updateTask : BoundedTask updateTime updateSpace
      (fun p : Word × (SharedSampleCandidateWord r ×
        (SharedInterpolationDigits u r × C)) => send p)
      (fun p => send (p.2.2.1,
        update p.2.2.1 p.2.1 p.2.2.2))) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (p.1, interpolationFoldAcc
        (sharedSampleCandidateWords r hr) p.1 initial update)) := by
  obtain ⟨time, space, consume⟩ :=
    sharedSampleConsumer_of_raw_and_update u r t v hr raw
      updateTime updateSpace update updateTask
  exact sharedRuntimeSampleFold_bounded u r hr time space initial update consume

#print axioms sharedRuntimeSampleFold_of_raw_update

/-- The live payload used by a streaming coefficient consumer is linear when
the shared generated node/digit bank and one fixed-width coefficient bank are
each charged at scale `n`. This is the persistent state shape for the fold;
there is no list of sample products in this bound. -/
theorem sharedGeneratedSampleBank_withCoefficients_linear_size
    (u r n coefficientWidth : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (coefficients : List Word)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (Nat.clog 2 (2 * r) + 4) ≤ n)
    (hcoeffCount : coefficients.length ≤ 2 * r)
    (hcoeffWidth : ∀ w ∈ coefficients, w.length ≤ coefficientWidth)
    (hcoeff : r * (coefficientWidth + 4) ≤ 4 * n) :
    size (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr),
      coefficients) ≤ 25 * n + 10 := by
  have hbank := sharedGeneratedSampleBank_linear_size (u := u) (r := r) (n := n)
    hr digits hoperand hnode
  have hwords := size_wordList_le coefficientWidth coefficients hcoeffWidth
  have hwords' : size coefficients ≤ 2 * r * (2 * coefficientWidth + 8) + 1 := by
    calc
      size coefficients ≤ coefficients.length * (2 * coefficientWidth + 8) + 1 := hwords
      _ ≤ 2 * r * (2 * coefficientWidth + 8) + 1 := by nlinarith
  simp only [size_prod]
  nlinarith

#print axioms sharedGeneratedSampleBank_withCoefficients_linear_size

/-- The coefficient width selected by the safe radix carry scan also fits the
linear-state estimate whenever the input digits and the node-word table each
fit at scale `n`. -/
theorem sharedGeneratedSampleBank_withSafeCoefficients_linear_size
    (u r n : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (coefficients : List Word)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (Nat.clog 2 (2 * r) + 4) ≤ n)
    (hcoeffCount : coefficients.length ≤ 2 * r)
    (hcoeffWidth : ∀ w ∈ coefficients,
      w.length ≤ 2 * u + Nat.clog 2 r + 1) :
    size (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr),
      coefficients) ≤ 25 * n + 10 := by
  apply sharedGeneratedSampleBank_withCoefficients_linear_size
    u r n (2 * u + Nat.clog 2 r + 1) hr digits coefficients
      hoperand hnode hcoeffCount hcoeffWidth
  have hlog : Nat.clog 2 r ≤ Nat.clog 2 (2 * r) := by
    apply Nat.clog_mono_right 2
    omega
  have hsmallR : r ≤ n := by nlinarith [hoperand]
  have hcoeff : r * (2 * u + Nat.clog 2 r + 1 + 4) ≤ 4 * n := by
    have hnode' : r * (Nat.clog 2 r + 5) ≤ n + r := by
      nlinarith [Nat.mul_le_mul_left r hlog]
    nlinarith [hoperand, hnode']
  exact hcoeff

#print axioms sharedGeneratedSampleBank_withSafeCoefficients_linear_size

/-- A fixed-width coefficient-word accumulator stays linear in the shared
input scale when every update preserves its slot count and word width. This
provides the fold's live-state certificate without retaining sample outputs. -/
theorem sharedInterpolationFold_wordAccumulator_stateBound
    {Node D : Type*} [Codec Node] [Codec D]
    (nodes : List Node) (digits : D)
    (initial : List Word) (update : D → Node → List Word → List Word)
    (r n coefficientWidth digitBankSize : ℕ)
    (hoperand : r * (coefficientWidth + 4) ≤ 4 * n)
    (hdigits : size digits ≤ digitBankSize)
    (hinitialCount : initial.length ≤ 2 * r)
    (hinitialWidth : ∀ w ∈ initial, w.length ≤ coefficientWidth)
    (preserves : ∀ d node acc,
      acc.length ≤ 2 * r → (∀ w ∈ acc, w.length ≤ coefficientWidth) →
      (update d node acc).length ≤ 2 * r ∧
        (∀ w ∈ update d node acc, w.length ≤ coefficientWidth)) :
    ∀ j, (interpolationFoldState nodes digits initial update j).count ≤
      digitBankSize + 16 * n + 3 := by
  intro j
  let P : List Word → Prop := fun acc =>
    acc.length ≤ 2 * r ∧ (∀ w ∈ acc, w.length ≤ coefficientWidth)
  have hstep : ∀ acc node, P acc → P (update digits node acc) := by
    intro acc node hacc
    exact preserves digits node acc hacc.1 hacc.2
  have hacc := interpolationFold_listInvariant digits update P hstep
    (nodes.take j) initial ⟨hinitialCount, hinitialWidth⟩
  have hsize := size_wordList_le coefficientWidth
    ((nodes.take j).foldl (fun acc node => update digits node acc) initial) hacc.2
  have hsize' : size ((nodes.take j).foldl
      (fun acc node => update digits node acc) initial) ≤
      2 * r * (2 * coefficientWidth + 8) + 1 := by
    calc
      _ ≤ ((nodes.take j).foldl (fun acc node => update digits node acc) initial).length *
          (2 * coefficientWidth + 8) + 1 := hsize
      _ ≤ 2 * r * (2 * coefficientWidth + 8) + 1 := by nlinarith [hacc.1]
  change size (digits, (nodes.take j).foldl
      (fun acc node => update digits node acc) initial) ≤ _
  rw [size_prod]
  nlinarith [hdigits, hsize', hoperand]

#print axioms sharedInterpolationFold_wordAccumulator_stateBound

/-- Concrete candidate-table specialization of the accumulator bound. The
shared digit bank and all live coefficient words together occupy at most a
fixed linear multiple of the top-level scale, at every prefix of the sweep. -/
theorem sharedRuntimeSampleFold_wordAccumulator_linear_state
    (u r n coefficientWidth : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (initial : List Word)
    (update : SharedInterpolationDigits u r → SharedSampleCandidateWord r →
      List Word → List Word)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (Nat.clog 2 (2 * r) + 4) ≤ n)
    (hinitialCount : initial.length ≤ 2 * r)
    (hinitialWidth : ∀ w ∈ initial, w.length ≤ coefficientWidth)
    (preserves : ∀ d node acc,
      acc.length ≤ 2 * r → (∀ w ∈ acc, w.length ≤ coefficientWidth) →
      (update d node acc).length ≤ 2 * r ∧
        (∀ w ∈ update d node acc, w.length ≤ coefficientWidth))
    (hcoeff : r * (coefficientWidth + 4) ≤ 4 * n) :
    ∀ j, (interpolationFoldState (sharedSampleCandidateWords r hr) digits
      initial update j).count ≤ 25 * n + 11 := by
  have hxs := size_wordList_le u digits.val.1 digits.property.2.2.1
  have hys := size_wordList_le u digits.val.2 digits.property.2.2.2
  have hdigits : size digits ≤ 4 * n + 4 := by
    change size (digits.val.1, digits.val.2) ≤ 4 * n + 4
    rw [size_prod]
    have hwidth : digits.val.1.length ≤ r ∧ digits.val.2.length ≤ r :=
      ⟨digits.property.1, digits.property.2.1⟩
    nlinarith [hxs, hys, hoperand]
  have hstate := sharedInterpolationFold_wordAccumulator_stateBound
    (nodes := sharedSampleCandidateWords r hr) (digits := digits)
    (initial := initial) (update := update) (r := r) (n := n)
    (coefficientWidth := coefficientWidth) (digitBankSize := 4 * n + 4)
    hcoeff hdigits hinitialCount hinitialWidth preserves
  intro j
  have h := hstate j
  omega

#print axioms sharedRuntimeSampleFold_wordAccumulator_linear_state

/-- Safe-width specialization for the coefficient width used by the pinned
carry scan. The digit and node bounds supply the missing width inequality. -/
theorem sharedRuntimeSampleFold_safeCarry_linear_state
    (u r n : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (initial : List Word)
    (update : SharedInterpolationDigits u r → SharedSampleCandidateWord r →
      List Word → List Word)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (Nat.clog 2 (2 * r) + 4) ≤ n)
    (hinitialCount : initial.length ≤ 2 * r)
    (hinitialWidth : ∀ w ∈ initial, w.length ≤ 2 * u + Nat.clog 2 r + 1)
    (preserves : ∀ d node acc,
      acc.length ≤ 2 * r →
      (∀ w ∈ acc, w.length ≤ 2 * u + Nat.clog 2 r + 1) →
      (update d node acc).length ≤ 2 * r ∧
        (∀ w ∈ update d node acc, w.length ≤ 2 * u + Nat.clog 2 r + 1)) :
    ∀ j, (interpolationFoldState (sharedSampleCandidateWords r hr) digits
      initial update j).count ≤ 25 * n + 11 := by
  have hlog : Nat.clog 2 r ≤ Nat.clog 2 (2 * r) := by
    apply Nat.clog_mono_right 2
    omega
  have hsmallR : r ≤ n := by nlinarith [hoperand]
  have hnode' : r * (Nat.clog 2 r + 5) ≤ n + r := by
    nlinarith [Nat.mul_le_mul_left r hlog]
  have hcoeff : r * (2 * u + Nat.clog 2 r + 1 + 4) ≤ 4 * n := by
    nlinarith [hoperand, hnode', hsmallR]
  exact sharedRuntimeSampleFold_wordAccumulator_linear_state
    u r n (2 * u + Nat.clog 2 r + 1) hr digits initial update
    hoperand hnode hinitialCount hinitialWidth preserves hcoeff

#print axioms sharedRuntimeSampleFold_safeCarry_linear_state

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
