/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SampleTraversal
import AdaptiveSampleSizing

set_option maxHeartbeats 2400000

/-! The interpolation bank stores each input digit list once and stores the
node words as a separate list to be consumed serially. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem size_wordList_le (u : ℕ) (xs : List Word)
    (hxs : ∀ w ∈ xs, w.length ≤ u) :
    size xs ≤ xs.length * (2 * u + 8) + 1 := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    have hw := hxs w (by simp)
    have htail : ∀ z ∈ xs, z.length ≤ u := by
      intro z hz
      exact hxs z (by simp [hz])
    have ih' := ih htail
    simp only [size_cons, List.length_cons]
    have hwsize : size w ≤ 2 * u + 1 := by
      calc
        size w = 2 * w.length + 1 := size_word w
        _ ≤ 2 * u + 1 := by omega
    nlinarith [hwsize, ih']

/-- With at most `r` digits per operand and `2*r` nodes, the encoded bank has
`O(r*(u+1) + r*(h+1) + 1)` tree nodes. Here `h` is the node-word width. -/
theorem sharedInterpolationBank_size_le (u r h : ℕ)
    (xs ys nodes : List Word)
    (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hnodes : nodes.length ≤ 2 * r)
    (hx : ∀ w ∈ xs, w.length ≤ u)
    (hy : ∀ w ∈ ys, w.length ≤ u)
    (hn : ∀ w ∈ nodes, w.length ≤ h) :
    size (xs, ys, nodes) ≤
      2 * r * (2 * u + 8) + 2 * r * (2 * h + 8) + 12 := by
  have sx := size_wordList_le u xs hx
  have sy := size_wordList_le u ys hy
  have sn := size_wordList_le h nodes hn
  simp only [size_prod]
  nlinarith

/-- A convenient explicit linear-space corollary: if the stored operand
digits and node table each occupy at most `n` symbols up to fixed padding,
the combined shared bank occupies at most `8*n+12` symbols. -/
theorem sharedInterpolationBank_linear_size (u r h n : ℕ)
    (xs ys nodes : List Word)
    (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hnodes : nodes.length ≤ 2 * r)
    (hx : ∀ w ∈ xs, w.length ≤ u)
    (hy : ∀ w ∈ ys, w.length ≤ u)
    (hn : ∀ w ∈ nodes, w.length ≤ h)
    (hoperand : r * (u + 4) ≤ n)
    (hnodetable : r * (h + 4) ≤ n) :
    size (xs, ys, nodes) ≤ 8 * n + 12 := by
  have bound := sharedInterpolationBank_size_le u r h xs ys nodes
    hxs hys hnodes hx hy hn
  nlinarith

private def sharedPassPrepare {A D : Type*} [Codec A] [Codec D]
    (p : A × (D × List Word)) : (A × D) × (D × List Word) :=
  ((p.1, p.2.1), p.2)

private def sharedPassFinish {D : Type*} [Codec D]
    (p : Word × (D × List Word)) : D × List Word :=
  (p.2.1, p.1 :: p.2.2)

/-- One indexed pass can call a row machine on `(node, sharedData)` while the
shared data remains in the pass state. Only the current call receives its
temporary copy; the next state retains one bank and a reverse sample prefix. -/
theorem sharedIndexedStep_uniform_bounded {I A D : Type*} [Codec A] [Codec D]
    (node : I → A) (data : I → D) (completed : I → List Word)
    (rowResult : I → Word) (t s : I → ℕ)
    (call : BoundedTask t s (fun i => send (node i, data i))
      (fun i => send (rowResult i))) :
    let input i := (node i, (data i, completed i))
    let output i := (rowResult i, (data i, completed i))
    BoundedTask
      (fun i => size (input i) + t i + size (output i))
      (fun i => max (2 * size (input i))
        (max (s i + size (data i, completed i)) (2 * size (output i))))
      (fun i => send (input i))
      (fun i => send (data i, rowResult i :: completed i)) := by
  intro input output
  have prep : Easy (sharedPassPrepare (A := A) (D := D)) := by
    unfold sharedPassPrepare
    fun_prop
  have finish : Easy (sharedPassFinish (D := D)) := by
    unfold sharedPassFinish
    fun_prop
  have prepTask : Computes size (sharedPassPrepare (A := A) (D := D)) := prep
  have finishTask : Computes size (sharedPassFinish (D := D)) := finish
  have invoke := call.left (fun i => send (data i, completed i))
  have first := ((BoundedTask.of_time prepTask).on input).compose invoke
  have finishOn := (BoundedTask.of_time finishTask).on output
  have full := first.compose finishOn
  exact full.conform (fun _ => rfl)
    (fun _ => by simp only [size]; omega)
    (fun _ => rfl) (fun _ => rfl)

theorem sharedIndexedStep_bounded {A D : Type*} [Codec A] [Codec D]
    (rowResult : A × D → Word) (t s : A × D → ℕ)
    (call : BoundedTask t s (fun p => send p) (fun p => send (rowResult p))) :
    BoundedTask
      (fun p : A × (D × List Word) =>
        size p + t (p.1, p.2.1) + size (rowResult (p.1, p.2.1), p.2))
      (fun p => max (2 * size p)
        (max (s (p.1, p.2.1) + size p.2)
          (2 * size (rowResult (p.1, p.2.1), p.2))))
      (fun p => send p)
      (fun p => send (sharedPassFinish (D := D) (rowResult (p.1, p.2.1), p.2))) :=
  let args := fun p : A × (D × List Word) => (p.1, p.2.1)
  sharedIndexedStep_uniform_bounded (I := A × (D × List Word))
    Prod.fst (fun p => p.2.1) (fun p => p.2.2)
    (rowResult ∘ args) (t ∘ args) (s ∘ args) (call.on args)

#print axioms size_wordList_le
#print axioms sharedInterpolationBank_size_le
#print axioms sharedInterpolationBank_linear_size
#print axioms sharedIndexedStep_bounded
#print axioms sharedIndexedStep_uniform_bounded

/-- The reusable digit bank carries the operand-length and padding facts once.
Node range proofs are carried by candidate words. -/
abbrev SharedInterpolationDigits (u r : ℕ) :=
  {d : List Word × List Word //
    d.1.length ≤ r ∧ d.2.length ≤ r ∧
      (∀ w ∈ d.1, w.length ≤ u) ∧ (∀ w ∈ d.2, w.length ≤ u)}

instance (u r : ℕ) : Codec (SharedInterpolationDigits u r) :=
  ⟨fun d => send d.1⟩

private def sharedBankRow (u r : ℕ)
    (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) :
    SharedSampleInput u r := by
  refine ⟨(p.1.1, p.2.1.1, p.2.1.2), ?_⟩
  exact ⟨p.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

private def sharedBankRowArgument (u r : ℕ)
    (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) :=
  (tally (interpolationOperandWidth u r), (sharedBankRow u r p).val)

private def sharedBankRowCallSpace (u r v : ℕ)
    (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) : ℕ :=
  max (size p + size p)
    (max (size (sharedBankRowArgument u r p) + size (sharedBankRowArgument u r p))
      (max (max
        (sampleOperandSpace (sharedSamplePair (sharedBankRow u r p)).val.1 +
          size (sampleOperandPacked (sharedSamplePair (sharedBankRow u r p)).val.2))
        (sampleOperandSpace (sharedSamplePair (sharedBankRow u r p)).val.2 +
          size (sampleOperandWord (sharedSamplePair (sharedBankRow u r p)).val.1))) v))

/-- Convert a node plus the one shared digit bank to the exact input encoding
expected by `sharedSampleCall_bounded`. The node and digit proofs are erased
by their codecs; no list of duplicated rows is created. -/
theorem sharedBankRowCall_bounded (u r t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    let A := SharedSampleCandidateWord r
    let D := SharedInterpolationDigits u r
    BoundedTask
      (fun p : A × D => size p +
        sharedSampleRowTime (t := t) (sharedBankRow u r p))
      (fun p => sharedBankRowCallSpace u r v p)
      (fun p => send p)
      (fun p => send (sharedSampleRowResult (sharedBankRow u r p))) := by
  intro A D
  have nodeValue : Easy (fun x : A => x.1) := by
    have id : Easy (fun x : A => x) := Easy.identity
    exact id.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have digitsValue : Easy (fun x : D => x.1) := by
    have id : Easy (fun x : D => x) := Easy.identity
    exact id.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have nodeVal : Easy (fun p : A × D => p.1.1) := by
    exact (Easy.fst.compose nodeValue).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have digitVal : Easy (fun p : A × D => p.2.1) := by
    exact (Easy.snd.compose digitsValue).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have payload : Easy (fun p : A × D => (p.1.1, p.2.1)) := nodeVal.pair digitVal
  have prepare : Easy (sharedBankRowArgument u r) := by
    unfold sharedBankRowArgument
    have withTally := (Easy.const (tally (interpolationOperandWidth u r))).pair payload
    exact withTally.conform (fun _ => rfl) (fun _ => rfl) (fun _ => by rfl)
  have prepareTask : Computes
      (fun p : A × D => size p)
      (fun p => sharedBankRowArgument u r p) := prepare
  have call := sharedSampleCall_bounded u r t v raw
  have call' := call.on (sharedBankRow u r)
  have composed := (BoundedTask.of_time prepareTask).compose call'
  refine composed.conform ?_ ?_ ?_ ?_
  · intro p
    rfl
  · intro p
    rfl
  · intro p
    rfl
  · intro p
    simp [sharedSampleRowResult, sharedBankRow]

#print axioms sharedBankRowCall_bounded

/-- A verified interpolation sample step reads one candidate node together
with the shared operand bank, calls the raw multiplication-backed evaluator,
and appends exactly one sample to the reverse output prefix. -/
theorem sharedSampleBankStep_bounded (u r t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    let A := SharedSampleCandidateWord r
    let D := SharedInterpolationDigits u r
    BoundedTask
      (fun p : A × (D × List Word) =>
        size p + size (p.1, p.2.1) +
          sharedSampleRowTime (t := t) (sharedBankRow u r (p.1, p.2.1)) +
          size (sharedSampleRowResult (sharedBankRow u r (p.1, p.2.1)), p.2))
      (fun p => max (2 * size p)
        (max (sharedBankRowCallSpace u r v (p.1, p.2.1) + size p.2)
          (2 * size (sharedSampleRowResult (sharedBankRow u r (p.1, p.2.1)), p.2))))
      (fun p => send p)
      (fun p => send (p.2.1,
        sharedSampleRowResult (sharedBankRow u r (p.1, p.2.1)) :: p.2.2)) := by
  intro A D
  let rowResult : A × D → Word := fun p => sharedSampleRowResult (sharedBankRow u r p)
  let time : A × D → ℕ := fun p => size p + sharedSampleRowTime (t := t) (sharedBankRow u r p)
  let space : A × D → ℕ := fun p => sharedBankRowCallSpace u r v p
  have call := sharedBankRowCall_bounded u r t v raw
  have call' : BoundedTask time space (fun p => send p) (fun p => send (rowResult p)) := by
    simpa [time, space, rowResult, sharedBankRowCall_bounded] using call
  have step := sharedIndexedStep_bounded rowResult time space call'
  exact step.conform
    (by intro p; simp [time, rowResult, size_prod]; omega)
    (by intro p; simp [space, rowResult, size_prod])
    (by intro p; rfl)
    (by intro p; simp [sharedPassFinish, rowResult])

#print axioms sharedSampleBankStep_bounded

structure SharedSampleExecutionBank (u r : ℕ) where
  nodes : List (SharedSampleCandidateWord r)
  digits : SharedInterpolationDigits u r
  seed : List Word

instance (u r : ℕ) : Codec (SharedSampleExecutionBank u r) :=
  ⟨fun b => send (b.nodes, (b.digits, b.seed))⟩

private theorem size_candidateWordList_le {r : ℕ} (h : ℕ)
    (xs : List (SharedSampleCandidateWord r))
    (hxs : ∀ a ∈ xs, a.1.length ≤ h) :
    size xs ≤ xs.length * (2 * h + 8) + 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hxs a (by simp)
    have htail : ∀ z ∈ xs, z.1.length ≤ h := by
      intro z hz
      exact hxs z (by simp [hz])
    have ih' := ih htail
    simp only [size_cons, List.length_cons]
    have haSize : size a ≤ 2 * h + 1 := by
      change size a.1 ≤ 2 * h + 1
      rw [size_word]
      omega
    nlinarith [haSize, ih']

/-- Concrete tape-size estimate for the shared bank: the two input digit
lists and candidate node words are charged once, plus the already-supplied
seed. The subtype range proofs do not add encoded copies. -/
theorem sharedSampleExecutionBank_size_bound {u r h : ℕ}
    (b : SharedSampleExecutionBank u r)
    (hnodes : b.nodes.length ≤ 2 * r)
    (hnodeWidth : ∀ a ∈ b.nodes, a.1.length ≤ h) :
    size b ≤ 2 * r * (2 * u + 8) + 2 * r * (2 * h + 8) +
      size b.seed + 8 := by
  have hxs := size_wordList_le u b.digits.1.1 b.digits.2.2.2.1
  have hys := size_wordList_le u b.digits.1.2 b.digits.2.2.2.2
  have hns := size_candidateWordList_le h b.nodes hnodeWidth
  have hb : size b = size b.nodes + size (b.digits, b.seed) + 1 := by
    change size (b.nodes, (b.digits, b.seed)) = _
    rw [size_prod, size_prod]
  have hd : size b.digits = size b.digits.1.1 + size b.digits.1.2 + 1 := by
    change size (b.digits.1.1, b.digits.1.2) = _
    simp only [size_prod]
  have hds : size (b.digits, b.seed) = size b.digits + size b.seed + 1 := by
    simp [size_prod]
  have hxl : b.digits.1.1.length ≤ r := b.digits.2.1
  have hyl : b.digits.1.2.length ≤ r := b.digits.2.2.1
  have hxs' : size b.digits.1.1 ≤ r * (2 * u + 8) + 1 := by
    calc
      size b.digits.1.1 ≤ b.digits.1.1.length * (2 * u + 8) + 1 := hxs
      _ ≤ r * (2 * u + 8) + 1 := by nlinarith
  have hys' : size b.digits.1.2 ≤ r * (2 * u + 8) + 1 := by
    calc
      size b.digits.1.2 ≤ b.digits.1.2.length * (2 * u + 8) + 1 := hys
      _ ≤ r * (2 * u + 8) + 1 := by nlinarith
  have hns' : size b.nodes ≤ 2 * r * (2 * h + 8) + 1 := by
    calc
      size b.nodes ≤ b.nodes.length * (2 * h + 8) + 1 := hns
      _ ≤ 2 * r * (2 * h + 8) + 1 := by nlinarith
  nlinarith [hxs', hys', hns']

/-- Linear-space corollary when the operand digit bank, node table, and seed
each have linear encoded volume. -/
theorem sharedSampleExecutionBank_linear_size {u r h n : ℕ}
    (b : SharedSampleExecutionBank u r)
    (hnodes : b.nodes.length ≤ 2 * r)
    (hnodeWidth : ∀ a ∈ b.nodes, a.1.length ≤ h)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (h + 4) ≤ n)
    (hseed : size b.seed ≤ n) :
    size b ≤ 9 * n + 8 := by
  have h := sharedSampleExecutionBank_size_bound b hnodes hnodeWidth
  nlinarith

/-- The generated candidate nodes all have their fixed height as word width. -/
theorem sharedSampleCandidateWord_width (r : ℕ) (hr : 0 < r)
    (a : SharedSampleCandidateWord r)
    (ha : a ∈ sharedSampleCandidateWords r hr) :
    a.1.length = Nat.clog 2 (2 * r) := by
  have hm : a.1 ∈ (sharedSampleCandidateWords r hr).map Subtype.val :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [sharedSampleCandidateWords_value, sharedSampleCandidatePrefix_eq_range r hr] at hm
  rcases List.mem_map.mp hm with ⟨i, hi, heq⟩
  simp [← heq, phrase_length]

theorem sharedSampleCandidateWords_length (r : ℕ) (hr : 0 < r) :
    (sharedSampleCandidateWords r hr).length = 2 * r - 1 := by
  have hl := congrArg List.length (sharedSampleCandidateWords_value r hr)
  simpa only [List.length_map, sharedSampleCandidatePrefix_length r hr] using hl

/-- Attach a generated candidate-node list to one shared digit bank. This
constructor stores the digit lists once and creates no row payload copies. -/
def sharedSampleBankFromNodes {u r : ℕ} (digits : SharedInterpolationDigits u r)
    (nodes : List (SharedSampleCandidateWord r)) : SharedSampleExecutionBank u r :=
  ⟨nodes, digits, []⟩

/-- Consequently the concrete node-and-digit bank is linear in n whenever
the digit and fixed-width node table each fit in n (and the seed is blank). -/
theorem sharedGeneratedSampleBank_linear_size {u r n : ℕ} (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (hoperand : r * (u + 4) ≤ n)
    (hnode : r * (Nat.clog 2 (2 * r) + 4) ≤ n) :
    size (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)) ≤
      9 * n + 8 := by
  apply sharedSampleExecutionBank_linear_size
    (h := Nat.clog 2 (2 * r))
  · have hl := sharedSampleCandidateWords_length r hr
    change (sharedSampleCandidateWords r hr).length ≤ 2 * r
    rw [hl]
    exact Nat.sub_le _ _
  · intro a ha
    exact (sharedSampleCandidateWord_width r hr a ha).le
  · exact hoperand
  · exact hnode
  · have hn : 1 ≤ n := by nlinarith [hnode, Nat.zero_le (Nat.clog 2 (2 * r))]
    simpa [sharedSampleBankFromNodes] using hn

private def bankSample {u r : ℕ} (b : SharedSampleExecutionBank u r)
    (a : SharedSampleCandidateWord r) : Word :=
  sharedSampleRowResult (sharedBankRow u r (a, b.digits))

private theorem easy_sharedSampleBankFromNodes {u r : ℕ}
    (digits : SharedInterpolationDigits u r) :
    Easy (sharedSampleBankFromNodes digits) := by
  have tail : Easy (fun _ : List (SharedSampleCandidateWord r) =>
      (digits, ([] : List Word))) := (Easy.const digits).pair (Easy.const [])
  have packed := Easy.identity.pair tail
  exact packed.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem bank_pairTask {V W X Y : Type*} [Codec V] [Codec W] [Codec X] [Codec Y]
    {t : V → ℕ} {u : W → ℕ} {f : V → X} {g : W → Y}
    (left : Computes t f) (right : Computes u g) :
    Computes (fun p : V × W => t p.1 + (size (f p.1) + u p.2))
      (fun p => (f p.1, g p.2)) :=
  ((left.on Prod.fst).left (fun p : V × W => send p.2)).compose
    ((right.on Prod.snd).right (fun p : V × W => send (f p.1)))

private def sharedSampleCandidateGenerationCost (r : ℕ) : ℕ :=
  size (() : Unit) +
    (12 * (Nat.clog 2 (2 * r) + 1) * 2 ^ Nat.clog 2 (2 * r) +
      size (scalingRunWords (Nat.clog 2 (2 * r)), tally (2 * r - 1)))

/-- Generate the node table at runtime while keeping the supplied digit lists
as one input field. The generated table is then attached to that one bank. -/
theorem sharedSampleBankCandidateNodes_computes_of_runtimeDigits
    (u r : ℕ) (hr : 0 < r) :
    Computes
      (fun p : SharedInterpolationDigits u r × Unit =>
        size p.1 + (size p.1 + sharedSampleCandidateGenerationCost r +
          size (p.1, sharedSampleCandidateWords r hr)))
      (fun p => sharedSampleBankFromNodes p.1 (sharedSampleCandidateWords r hr)) := by
  have pair := bank_pairTask (Easy.identity : Computes size (fun d : SharedInterpolationDigits u r => d))
    (sharedSampleCandidateWords_computes r hr)
  have attach : Easy (fun p : SharedInterpolationDigits u r ×
      List (SharedSampleCandidateWord r) => sharedSampleBankFromNodes p.1 p.2) := by
    have packed : Easy (fun p : SharedInterpolationDigits u r ×
        List (SharedSampleCandidateWord r) => (p.2, (p.1, ([] : List Word)))) := by
      fun_prop
    change Computes size (fun p : SharedInterpolationDigits u r ×
      List (SharedSampleCandidateWord r) =>
        (p.2, (p.1, ([] : List Word)))) at packed
    exact packed.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have composed := Computes.comp attach pair
  refine composed.conform ?_ (fun _ => rfl) ?_
  · intro p
    simp only [id, sharedSampleCandidateGenerationCost, size_prod]
    omega
  · intro p
    simp [sharedSampleBankFromNodes]

/-- Generate the fixed-width candidate nodes using the checked power-of-two
enumerator, truncate them to `2*r-1`, and attach a supplied digit bank.
This helper charges no per-node digit copies. The bank is a fixed parameter
here; turning it into a runtime input remains part of the outer wrapper. -/
theorem sharedSampleBankCandidateNodes_computes_of_fixedDigits
    (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) :
    Computes
      (fun _ : Unit => size (() : Unit) +
        (12 * (Nat.clog 2 (2 * r) + 1) * 2 ^ Nat.clog 2 (2 * r) +
          size (scalingRunWords (Nat.clog 2 (2 * r)), tally (2 * r - 1))) +
          size (sharedSampleCandidateWords r hr))
      (fun _ => sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)) := by
  exact Computes.comp (easy_sharedSampleBankFromNodes digits)
    (sharedSampleCandidateWords_computes r hr)

@[simp] theorem bankSample_eq_interpolationSample {u r : ℕ}
    (b : SharedSampleExecutionBank u r) (a : SharedSampleCandidateWord r) :
    bankSample b a = interpolationSample u r (value a.1)
      ((b.digits.1.1).map value) ((b.digits.1.2).map value) := by
  rfl

theorem sharedSampleBankFromNodes_output (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) :
    (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)).nodes.map
        (bankSample (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr))) =
      (sharedSampleCandidateWords r hr).map (fun a =>
        interpolationSample u r (value a.1)
          (digits.1.1.map value) (digits.1.2.map value)) := by
  simp [sharedSampleBankFromNodes, bankSample_eq_interpolationSample]

/-- The serial bank output is in precisely the consecutive-node order expected
by the signed coefficient reconstruction, with values represented as words. -/
theorem sharedSampleBank_output_values (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) :
    ((sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)).nodes.map
      (bankSample (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)))).map
        value =
      (List.range (2 * r - 1)).map (fun j =>
        value (interpolationSample u r j (digits.1.1.map value) (digits.1.2.map value))) := by
  have hvals : (sharedSampleCandidateWords r hr).map (fun a => value a.1) =
      List.range (2 * r - 1) := by
    calc
      _ = ((sharedSampleCandidateWords r hr).map Subtype.val).map value := by
        simp [List.map_map]
      _ = ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)).map value := by
        rw [sharedSampleCandidateWords_value]
      _ = List.range (2 * r - 1) := sharedSampleCandidatePrefix_values r hr
  rw [sharedSampleBankFromNodes_output]
  simp only [List.map_map, Function.comp_def]
  have h := congrArg (List.map (fun j =>
    value (interpolationSample u r j (digits.1.1.map value) (digits.1.2.map value)))) hvals
  simpa only [List.map_map, Function.comp_def] using h

/-- Integer encoding of the ordered output as a list, for the stream consumer. -/
theorem sharedSampleBank_output_integer_values (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) :
    ((sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)).nodes.map
      (bankSample (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)))).map
        (fun w => (value w : ℤ)) =
      (List.range (2 * r - 1)).map (fun j =>
        (value (interpolationSample u r j (digits.1.1.map value)
          (digits.1.2.map value)) : ℤ)) := by
  have h := congrArg (List.map (fun n : ℕ => (n : ℤ)))
    (sharedSampleBank_output_values u r hr digits)
  simpa [List.map_map, Function.comp_def] using h

/-- Looking up the j-th completed sample gives the exact value consumed by
the Fin-indexed signed interpolation stream. -/
theorem sharedSampleBank_sample_at (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) (j : Fin (2 * r - 1)) :
    (((sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)).nodes.map
      (bankSample (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)))).map
        (fun w => (value w : ℤ)))[j.val]? =
      some (value (interpolationSample u r j.val (digits.1.1.map value)
        (digits.1.2.map value)) : ℤ) := by
  rw [sharedSampleBank_output_integer_values]
  simp [j.isLt]

theorem sharedSampleBank_output_length (u r : ℕ) (hr : 0 < r)
    (digits : SharedInterpolationDigits u r) :
    ((sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)).nodes.map
      (bankSample (sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)))).length =
      2 * r - 1 := by
  simp [sharedSampleBankFromNodes, sharedSampleCandidateWords_length]

#print axioms sharedSampleBankCandidateNodes_computes_of_fixedDigits
#print axioms sharedSampleBankFromNodes_output

/-- The completed output bank occupies linear space in its number of nodes
times the fixed sample width. -/
theorem sharedSampleBankOutput_size_le (u r : ℕ)
    (b : SharedSampleExecutionBank u r) :
    size (b.nodes.map (bankSample b)) ≤
      b.nodes.length * (4 * interpolationOperandWidth u r + 8) + 1 := by
  have h := size_wordList_le (2 * interpolationOperandWidth u r)
    (b.nodes.map (bankSample b)) (by
      intro w hw
      rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
      simp [bankSample_eq_interpolationSample, interpolationSample])
  rw [List.length_map] at h
  nlinarith [h]

/-- At the generated nodes, the complete bank can retain every sample once
within a linear encoding budget. The scale includes the width overhead of
evaluating a digit polynomial at a nonbinary node. -/
theorem sharedGeneratedSampleBank_output_size_le {u r n : ℕ} (hr : 0 < r)
    (digits : SharedInterpolationDigits u r)
    (hsize : r * (interpolationOperandWidth u r + 2) ≤ n) :
    let bank := sharedSampleBankFromNodes digits (sharedSampleCandidateWords r hr)
    size (bank.nodes.map (bankSample bank)) ≤ 8 * n + 1 := by
  intro bank
  have hcount : bank.nodes.length ≤ 2 * r := by
    change (sharedSampleCandidateWords r hr).length ≤ 2 * r
    rw [sharedSampleCandidateWords_length]
    exact Nat.sub_le _ _
  calc
    size (bank.nodes.map (bankSample bank)) ≤
        bank.nodes.length * (4 * interpolationOperandWidth u r + 8) + 1 :=
      sharedSampleBankOutput_size_le u r bank
    _ ≤ 2 * r * (4 * interpolationOperandWidth u r + 8) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) 1
    _ = 8 * (r * (interpolationOperandWidth u r + 2)) + 1 := by ring
    _ ≤ 8 * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 8 hsize) 1

#print axioms sharedGeneratedSampleBank_output_size_le

/-- The wrapper's selected operand widths give a uniform linear size bound
for the retained sample outputs at all input lengths. -/
theorem selectedSampleBank_output_size_le (n : ℕ)
    (digits : SharedInterpolationDigits (sampleLimbWidth n) (sampleSplitCount n)) :
    let bank := sharedSampleBankFromNodes digits
      (sharedSampleCandidateWords (sampleSplitCount n) (sampleSplitCount_pos n))
    size (bank.nodes.map (bankSample bank)) ≤ 40 * n + 65 := by
  have hr : sampleSplitCount n ≤ 2 + n := by
    calc
      sampleSplitCount n ≤ (sampleSplitCount n) ^ 5 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (sampleSplitCount_pos n)
          (show (1 : ℕ) ≤ 5 by decide)
      _ ≤ sampleLogWidth n := (sampleSplitCount_fifthRoot n).1
      _ ≤ 2 + n := Nat.log_le_self _ _
  have hwidth := sampleOperandWidth_mul_split_le n
  have hsize : sampleSplitCount n *
      (interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) + 2) ≤
        5 * n + 8 := by
    rw [Nat.mul_add, Nat.mul_comm (sampleSplitCount n) 2]
    omega
  have h := sharedGeneratedSampleBank_output_size_le (sampleSplitCount_pos n) digits hsize
  rw [show 8 * (5 * n + 8) + 1 = 40 * n + 65 by ring] at h
  exact h

#print axioms selectedSampleBank_output_size_le

private def bankSamplePrefix {u r : ℕ} (b : SharedSampleExecutionBank u r) (j : ℕ) : List Word :=
  ((b.nodes.take j).map (bankSample b)).reverse ++ b.seed

private def bankSampleTable {u r : ℕ} [Inhabited (SharedSampleCandidateWord r)]
    (b : SharedSampleExecutionBank u r) (j : ℕ) : Tree :=
  send (b.nodes[j]?.getD default)

private def bankSampleState {u r : ℕ} (b : SharedSampleExecutionBank u r) (j : ℕ) : Tree :=
  send (b.digits, bankSamplePrefix b j)

private def bankSampleStepTime {u r t : ℕ} [Inhabited (SharedSampleCandidateWord r)]
    (b : SharedSampleExecutionBank u r) (j : ℕ) : ℕ :=
  let a := b.nodes[j]?.getD default
  size (a, (b.digits, bankSamplePrefix b j)) +
    size (a, b.digits) + sharedSampleRowTime (t := t) (sharedBankRow u r (a, b.digits)) +
      size (bankSample b a, (b.digits, bankSamplePrefix b j))

private def bankSampleStepSpace {u r v : ℕ} [Inhabited (SharedSampleCandidateWord r)]
    (b : SharedSampleExecutionBank u r) (j : ℕ) : ℕ :=
  let a := b.nodes[j]?.getD default
  max (2 * size (a, (b.digits, bankSamplePrefix b j)))
    (max (sharedBankRowCallSpace u r v (a, b.digits) + size (b.digits, bankSamplePrefix b j))
      (2 * size (bankSample b a, (b.digits, bankSamplePrefix b j))))

private theorem foldl_max_mono (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    xs.foldl max a ≤ xs.foldl max b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons y ys ih =>
    simp only [List.foldl_cons]
    apply ih
    omega

private theorem foldl_max_grows (xs : List ℕ) (a : ℕ) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih (max a y))

private theorem le_foldl_max_of_mem (xs : List ℕ) (x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right 0 x) (foldl_max_grows ys (max 0 x))
    · exact le_trans (ih hx) (foldl_max_mono ys (Nat.zero_le y))

private def bankSampleSweepVolume {u r v : ℕ} [Inhabited (SharedSampleCandidateWord r)]
    (b : SharedSampleExecutionBank u r) : ℕ :=
  max (Task.forest (bankSampleTable b) (List.range b.nodes.length)).count
    (max
      ((List.range (b.nodes.length + 1)).map (fun j => (bankSampleState b j).count)
        |>.foldl max 0)
      ((List.range b.nodes.length).map
        (fun j => bankSampleStepSpace (u := u) (r := r) (v := v) b j)
        |>.foldl max 0))

private def bankSampleVolume {u r v : ℕ}
    (b : SharedSampleExecutionBank u r) (W : ℕ) : ℕ :=
  100 * (size b + size ((b.nodes.map (bankSample b))) + W + 1)

private theorem forest_range_send_bank {R : Type*} [Inhabited R] [Codec R]
    (rows : List R) :
    Task.forest (fun j => send (rows[j]?.getD default)) (List.range rows.length) = send rows := by
  rw [← Task.forest_map, Task.forest_send]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [h₂]

theorem size_reverse_list_bank {R : Type*} [Codec R] (xs : List R) :
    size xs.reverse = size xs := by
  rw [← costSum_le_length_size, ← costSum_le_length_size xs]
  simp [costSum]

theorem size_prefix_map_bank {R : Type*} (xs : List R) (f : R → Word) (j : ℕ) :
    size ((xs.take j).map f) ≤ size (xs.map f) := by
  have eq := size_append_right ((xs.take j).map f) ((xs.drop j).map f)
  rw [← List.map_append, List.take_append_drop] at eq
  have pos := size_pos ((xs.drop j).map f)
  omega

private theorem size_mem_le_bank {A : Type*} [Codec A] (xs : List A) (x : A)
    (hx : x ∈ xs) : size x ≤ size xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [size_cons]
      omega
    · have h := ih hx
      simp only [size_cons]
      omega

private theorem bankSamplePrefix_size_le {u r : ℕ}
    (b : SharedSampleExecutionBank u r) (j : ℕ) :
    size (bankSamplePrefix b j) ≤ size (b.nodes.map (bankSample b)) + size b.seed := by
  unfold bankSamplePrefix
  have hrev := size_reverse_list_bank ((b.nodes.take j).map (bankSample b))
  have hpre := size_prefix_map_bank b.nodes (bankSample b) j
  have happ := size_append_right ((b.nodes.take j).map (bankSample b)).reverse b.seed
  omega

private theorem bankSampleState_size_le {u r : ℕ}
    (b : SharedSampleExecutionBank u r) (j : ℕ) :
    size (b.digits, bankSamplePrefix b j) ≤ size b + size (b.nodes.map (bankSample b)) := by
  have hp := bankSamplePrefix_size_le b j
  simp only [size_prod] at hp ⊢
  have hb : size b = size b.nodes + size (b.digits, b.seed) + 1 := by
    change size (b.nodes, (b.digits, b.seed)) = _
    rw [size_prod, size_prod]
  have hpair : size (b.digits, b.seed) = size b.digits + size b.seed + 1 := by
    simp [size_prod]
  omega

/-- The indexed scanner runs directly from a node table plus one shared digit
bank. Its state contains the bank once and a reversed prefix of completed
samples; no `SharedSampleInput` table is retained between calls. The three
certificate hypotheses are exactly the forest, live-prefix, and one-step
workspace bounds required by the generic pinned indexed-pass theorem. -/
theorem sharedSampleBankSweep_bounded_of_certificate (u r t v : ℕ) (hr : 0 < r)
    [Inhabited (SharedSampleCandidateWord r)]
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)))
    (V : SharedSampleExecutionBank u r → ℕ)
    (forestBound : ∀ b,
      (Task.forest (bankSampleTable b) (List.range b.nodes.length)).count ≤ V b)
    (stateBound : ∀ b j, j ≤ b.nodes.length →
      (bankSampleState b j).count ≤ V b)
    (spaceBound : ∀ b j, j < b.nodes.length →
      bankSampleStepSpace (u := u) (r := r) (v := v) b j ≤ V b) :
    BoundedTask
      (fun b : SharedSampleExecutionBank u r =>
        ((∑ j ∈ Finset.range b.nodes.length,
          (bankSampleStepTime (u := u) (r := r) (t := t) b j +
            (bankSampleTable (u := u) (r := r) b j).count + 1)) + 1) +
          size (b.digits, bankSamplePrefix b b.nodes.length))
      (fun b => max (V b)
        ((send (b.digits, bankSamplePrefix b b.nodes.length)).count +
          size (b.digits, bankSamplePrefix b b.nodes.length)))
      (fun b => send b)
      (fun b => send (List.reverse b.seed ++ b.nodes.map (bankSample b))) := by
  -- The generic indexed pass consumes only node words; the digit bank and
  -- completed sample prefix live in the pass state.
  let d (b : SharedSampleExecutionBank u r) := b.nodes.length
  let table (b : SharedSampleExecutionBank u r) (j : ℕ) := bankSampleTable b j
  let state (b : SharedSampleExecutionBank u r) (j : ℕ) := bankSampleState b j
  let cost (b : SharedSampleExecutionBank u r) (j : ℕ) := bankSampleStepTime (t := t) b j
  let space (b : SharedSampleExecutionBank u r) (j : ℕ) := bankSampleStepSpace (v := v) b j
  let volume := V
  let rowResult (p : SharedSampleCandidateWord r × SharedInterpolationDigits u r) :=
    sharedSampleRowResult (sharedBankRow u r p)
  have transition (b : SharedSampleExecutionBank u r) (j : ℕ) (hj : j < d b) :
      state b (j + 1) = send (b.digits,
        rowResult (b.nodes[j], b.digits) :: bankSamplePrefix b j) := by
    simp only [state, bankSampleState, bankSamplePrefix, d]
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton]
    simp [bankSample, rowResult]
  have step : BoundedTask
      (fun p : (b : SharedSampleExecutionBank u r) × Fin (d b) => cost p.1 p.2.val)
      (fun p => space p.1 p.2.val)
      (fun p => .fork (table p.1 p.2.val) (state p.1 p.2.val))
      (fun p => state p.1 (p.2.val + 1)) := by
    have localStep := sharedSampleBankStep_bounded u r t v raw
    have local' := localStep.on (fun p : (b : SharedSampleExecutionBank u r) × Fin (d b) =>
      (p.1.nodes[p.2.val], (p.1.digits, bankSamplePrefix p.1 p.2.val)))
    refine local'.conform ?_ ?_ ?_ ?_
    · intro p
      simp [cost, bankSampleStepTime, d, size_prod, bankSample]
    · intro p
      simp [space, bankSampleStepSpace, d, size_prod, bankSample]
    · intro p
      simp [table, bankSampleTable, state, bankSampleState, bankSamplePrefix,
        d, p.2.isLt]
    · intro p
      rw [transition p.1 p.2.val p.2.isLt]
  have forest (b : SharedSampleExecutionBank u r) :
      Task.forest (table b) (List.range (d b)) = send b.nodes := by
    simpa [table, bankSampleTable, d] using forest_range_send_bank b.nodes
  have indexed := BoundedTask.indexedPasses d table state cost space volume step
    (fun b => by
      exact forestBound b)
    (fun b j hj => by
      exact stateBound b j (by simpa [d] using hj))
    (fun b j hj => by
      exact spaceBound b j (by simpa [d] using hj))
  -- The remaining wrapper reverses the completed stream and drops the one
  -- retained digit bank.
  have finishEasy : Easy (fun p : SharedInterpolationDigits u r × List Word => p.2.reverse) := by
    fun_prop
  have finish := BoundedTask.of_time finishEasy
  have finished := indexed.compose (finish.on (fun b : SharedSampleExecutionBank u r =>
    (b.digits, bankSamplePrefix b b.nodes.length)))
  refine finished.conform ?_ ?_ ?_ ?_
  · intro b
    simp [d, cost, table, bankSampleStepTime]
  · intro b
    simp [volume, state, bankSampleState, bankSamplePrefix, d]
  · intro b
    rw [forest]
    change send (b.nodes, (b.digits, b.seed)) = send b
    rfl
  · intro b
    simp [bankSamplePrefix, List.reverse_append, bankSample, rowResult,
      List.reverse_reverse]

#print axioms sharedSampleBankSweep_bounded_of_certificate

/-- The sweep has a concrete finite workspace bound obtained from its actual
finite family of scanner states and row workspaces. This removes the three
abstract certificate arguments from the executable serial sweep. -/
theorem sharedSampleBankSweep_bounded (u r t v : ℕ) (hr : 0 < r)
    [Inhabited (SharedSampleCandidateWord r)]
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    BoundedTask
      (fun b : SharedSampleExecutionBank u r =>
        ((∑ j ∈ Finset.range b.nodes.length,
          (bankSampleStepTime (u := u) (r := r) (t := t) b j +
            (bankSampleTable (u := u) (r := r) b j).count + 1)) + 1) +
          size (b.digits, bankSamplePrefix b b.nodes.length))
      (fun b => max (bankSampleSweepVolume (v := v) b)
        ((send (b.digits, bankSamplePrefix b b.nodes.length)).count +
          size (b.digits, bankSamplePrefix b b.nodes.length)))
      (fun b => send b)
      (fun b => send (List.reverse b.seed ++ b.nodes.map (bankSample b))) := by
  let V : SharedSampleExecutionBank u r → ℕ :=
    bankSampleSweepVolume (u := u) (r := r) (v := v)
  have forestBound (b : SharedSampleExecutionBank u r) :
      (Task.forest (bankSampleTable b) (List.range b.nodes.length)).count ≤ V b := by
    exact Nat.le_trans (Nat.le_refl _) (Nat.le_max_left _ _)
  have stateBound (b : SharedSampleExecutionBank u r) (j : ℕ)
      (hj : j ≤ b.nodes.length) : (bankSampleState b j).count ≤ V b := by
    have hmem : j ∈ List.range (b.nodes.length + 1) := by simp [List.mem_range]; omega
    have hmap : (bankSampleState b j).count ∈
        (List.range (b.nodes.length + 1)).map (fun k => (bankSampleState b k).count) :=
      List.mem_map.mpr ⟨j, hmem, rfl⟩
    have hfold := le_foldl_max_of_mem _ _ hmap
    exact le_trans hfold (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right _ _))
  have spaceBound (b : SharedSampleExecutionBank u r) (j : ℕ)
      (hj : j < b.nodes.length) :
      bankSampleStepSpace (u := u) (r := r) (v := v) b j ≤ V b := by
    have hmem : j ∈ List.range b.nodes.length := by simp [List.mem_range]; exact hj
    have hmap : bankSampleStepSpace (u := u) (r := r) (v := v) b j ∈
        (List.range b.nodes.length).map
          (fun k => bankSampleStepSpace (u := u) (r := r) (v := v) b k) :=
      List.mem_map.mpr ⟨j, hmem, rfl⟩
    have hfold := le_foldl_max_of_mem _ _ hmap
    exact le_trans hfold (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _))
  simpa [V, bankSampleSweepVolume] using
    (sharedSampleBankSweep_bounded_of_certificate u r t v hr raw V
      forestBound stateBound spaceBound)

#print axioms sharedSampleBankSweep_bounded

private theorem boundedTask_exists {I : Type*} {t s : I → ℕ}
    {f g : I → Tree} (task : BoundedTask t s f g) :
    ∃ t s, BoundedTask t s f g := ⟨t, s, task⟩

/-- Compose runtime candidate-bank generation with the serial sample sweep.
The only operand data supplied to this task is the shared digit bank; the raw
sample multiplier remains an explicit bounded-task parameter. -/
theorem sharedRuntimeDigitSampleSweep_bounded (u r t v : ℕ) (hr : 0 < r)
    [Inhabited (SharedSampleCandidateWord r)]
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    ∃ time space, BoundedTask time space
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send (((sharedSampleBankFromNodes p.1
        (sharedSampleCandidateWords r hr)).seed.reverse ++
      ((sharedSampleBankFromNodes p.1 (sharedSampleCandidateWords r hr)).nodes).map
        (bankSample (sharedSampleBankFromNodes p.1
          (sharedSampleCandidateWords r hr)))))) := by
  let bank (p : SharedInterpolationDigits u r × Unit) :=
    sharedSampleBankFromNodes p.1 (sharedSampleCandidateWords r hr)
  have generate := sharedSampleBankCandidateNodes_computes_of_runtimeDigits u r hr
  have sweep := sharedSampleBankSweep_bounded u r t v hr raw
  have combined := (BoundedTask.of_time generate).compose (sweep.on bank)
  have combined' : BoundedTask _ _
      (fun p : SharedInterpolationDigits u r × Unit => send p)
      (fun p => send ((bank p).seed.reverse ++ (bank p).nodes.map (bankSample (bank p)))) :=
    combined.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [send_prod]) (fun _ => by simp [bank, sharedSampleBankFromNodes])
  exact boundedTask_exists combined'

/-- Signed integer accumulation of the common-denominator Lagrange basis
polynomials. A concrete tape loop may accumulate its coefficients one node at
a time without introducing rational arithmetic. -/
noncomputable def signedLagrangeAccumulation {d : ℕ} (samples : Fin (d + 1) → ℤ) :
    Polynomial ℤ :=
  ∑ j : Fin (d + 1), Polynomial.C (samples j) * lagrangeFactorialBasis j

/-- The signed accumulation is exactly `d!` times the rational interpolant.
This identity supplies the algebraic exact-divisibility invariant for each
coefficient of the streamed accumulator. -/
theorem signedLagrangeAccumulation_map {d : ℕ}
    (samples : Fin (d + 1) → ℤ) :
    (signedLagrangeAccumulation samples).map (Int.castRingHom ℚ) =
      Polynomial.C (d.factorial : ℚ) *
        lagrangeInterpolant (fun j => (samples j : ℚ)) := by
  classical
  unfold signedLagrangeAccumulation
  rw [Polynomial.map_sum]
  simp_rw [Polynomial.map_mul, Polynomial.map_C, lagrangeFactorialBasis_map]
  unfold lagrangeInterpolant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change Polynomial.C (samples j : ℚ) *
      (Polynomial.C (d.factorial : ℚ) * _) = _ *
        (Polynomial.C (samples j : ℚ) * _)
  calc
    _ = (Polynomial.C (samples j : ℚ) * Polynomial.C (d.factorial : ℚ)) * _ := by
      rw [mul_assoc]
    _ = (Polynomial.C (d.factorial : ℚ) * Polynomial.C (samples j : ℚ)) * _ := by
      rw [mul_comm (Polynomial.C (samples j : ℚ)) (Polynomial.C (d.factorial : ℚ))]
    _ = _ := by rw [mul_assoc]

#print axioms signedLagrangeAccumulation_map

/-- Low-to-high coefficient stream emitted by signed interpolation. The first
`d+1` entries contain the full degree-at-most-`d` accumulator. -/
noncomputable def signedLagrangeCoefficientStream {d : ℕ}
    (samples : Fin (d + 1) → ℤ) : List ℤ :=
  (List.range (d + 1)).map (fun n => (signedLagrangeAccumulation samples).coeff n)

theorem signedLagrangeCoefficientStream_length {d : ℕ}
    (samples : Fin (d + 1) → ℤ) :
    (signedLagrangeCoefficientStream samples).length = d + 1 := by
  simp [signedLagrangeCoefficientStream]

theorem signedLagrangeCoefficientStream_get {d : ℕ}
    (samples : Fin (d + 1) → ℤ) {n : ℕ} (hn : n < d + 1) :
    (signedLagrangeCoefficientStream samples)[n]'(by
      simpa [signedLagrangeCoefficientStream] using hn) =
      (signedLagrangeAccumulation samples).coeff n := by
  simp [signedLagrangeCoefficientStream, hn]

/-- Each streamed integer coefficient, viewed in `ℚ`, is divisible by the
common factorial denominator and yields the corresponding interpolant
coefficient exactly. -/
theorem signedLagrangeCoefficient_exact_division {d : ℕ}
    (samples : Fin (d + 1) → ℤ) (n : ℕ) :
    ((signedLagrangeAccumulation samples).coeff n : ℚ) =
      (d.factorial : ℚ) *
        (lagrangeInterpolant (fun j => (samples j : ℚ))).coeff n := by
  have h := congrArg (fun p : Polynomial ℚ => p.coeff n)
    (signedLagrangeAccumulation_map samples)
  simpa using h

#print axioms signedLagrangeCoefficient_exact_division

/-- For the actual product samples at nodes `0,...,2*r-2`, each signed
accumulator coefficient is the factorial denominator times the corresponding
integer product-polynomial coefficient. Thus short division is exact and its
quotient is the desired product coefficient. -/
theorem signedProductCoefficient_exact (u r : ℕ) (hr : 0 < r)
    (xs ys : List ℕ) (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u)
    (n : ℕ) :
    (signedLagrangeAccumulation (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n =
      ((2 * r - 2).factorial : ℤ) * (digitPolynomial xs * digitPolynomial ys).coeff n := by
  let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
    (value (interpolationSample u r j.val xs ys) : ℤ)
  have hinterp := lagrangeInterpolant_binarySamples (u := u) (r := r) hr lx ly hx hy
  have hcoeff := signedLagrangeCoefficient_exact_division
    (d := 2 * r - 2) samples n
  rw [show lagrangeInterpolant (fun j => (samples j : ℚ)) =
      (digitPolynomial xs * digitPolynomial ys).map (Int.castRingHom ℚ) by
        simpa [samples] using hinterp] at hcoeff
  have hcoeff' : ((signedLagrangeAccumulation samples).coeff n : ℚ) =
      ((2 * r - 2).factorial : ℚ) *
        (((digitPolynomial xs * digitPolynomial ys).coeff n : ℤ) : ℚ) := by
    rw [Polynomial.coeff_map] at hcoeff
    simpa using hcoeff
  exact_mod_cast hcoeff'

#print axioms signedProductCoefficient_exact

/-- The signed coefficient can be divided on tape by the short factorial
denominator using integer `ediv`; the quotient is exactly the nonnegative
product coefficient. -/
theorem signedProductCoefficient_ediv (u r : ℕ) (hr : 0 < r)
    (xs ys : List ℕ) (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u)
    (n : ℕ) :
    (signedLagrangeAccumulation (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n /
        ((2 * r - 2).factorial : ℤ) =
      (digitPolynomial xs * digitPolynomial ys).coeff n := by
  have h := signedProductCoefficient_exact u r hr xs ys lx ly hx hy n
  have hf : ((2 * r - 2).factorial : ℤ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hdvd : ((2 * r - 2).factorial : ℤ) ∣
      (signedLagrangeAccumulation (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n := by
    refine ⟨(digitPolynomial xs * digitPolynomial ys).coeff n, ?_⟩
    exact h
  have hcancel := Int.ediv_mul_cancel hdvd
  apply mul_right_cancel₀ hf
  calc
    _ = (signedLagrangeAccumulation (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n := hcancel
    _ = ((2 * r - 2).factorial : ℤ) *
        (digitPolynomial xs * digitPolynomial ys).coeff n := h
    _ = (digitPolynomial xs * digitPolynomial ys).coeff n *
        ((2 * r - 2).factorial : ℤ) := mul_comm _ _

#print axioms signedProductCoefficient_ediv

theorem signedProductCoefficient_ediv_nonneg (u r : ℕ) (hr : 0 < r)
    (xs ys : List ℕ) (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u)
    (n : ℕ) :
    0 ≤ (signedLagrangeAccumulation (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ))).coeff n /
        ((2 * r - 2).factorial : ℤ) := by
  rw [signedProductCoefficient_ediv u r hr xs ys lx ly hx hy n]
  exact (digitPolynomial_mul_coeff_bound hr lx hx hy).1

#print axioms signedProductCoefficient_ediv_nonneg

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
