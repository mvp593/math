/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativeMatrixMask

/-!
# Diagonal mask control for the native-pair loop path

For limits `l`, positive dimensions `P b S` with `P * b * S = l.n`,
`b ≤ l.b`, `b ^ 2 ≤ l.steps` and `1 ≤ l.w`, the width-one diagonal mask at
`hsel : Fin b` gives a legal control: its factor list is the packed legal
factors of `maskWord hsel` at shape `⟨P, b, S, l.k, l.w⟩`, of length
`b ^ 2`.  For every full buffer `x`, one `tick` of this control reads back
exactly as `Action.dstBank_out_diagMask` predicts for the corresponding
action, over the prime modulus `M = value l.p`: at word coordinate
`t < l.k`, prefix `pr`, digit `h` and suffix `r`, the destination bank of
the tick output is the source bank at the same digit when `h = hsel`, and
`0` otherwise.
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue

noncomputable section

/-- The shape attached to dimensions `P b S` under limits `l`. -/
def diagShape (l : Limits) (P b S : ℕ) (hb : 0 < b) (hS : 0 < S) : Shape :=
  ⟨P, b, S, l.k, l.w, hb, hS⟩

/-- The packed legal factors of the diagonal mask word matrix at
`hsel : Fin b`, as plain factors. -/
def diagFactors {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b) (hS : 0 < S)
    (hw : 1 ≤ l.w) (hsel : Fin b) : List Factor :=
  (legalFactors (i := diagShape l P b S hb hS) (maskWord hsel)
    (maskWordBound (i := diagShape l P b S hb hS) hsel hw)).map Subtype.val

/-- Diagonal-mask control: mask factors, prime word `l.p`, and tally
dimensions `P`, `b`, `S`. -/
def diagControl {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b) (hS : 0 < S)
    (hw : 1 ≤ l.w) (hsel : Fin b) : Control :=
  (diagFactors P hb hS hw hsel, (l.p, tally P, tally b, tally S))

theorem diagFactors_length {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (hsel : Fin b) :
    (diagFactors P hb hS hw hsel).length = b ^ 2 := by
  simp [diagFactors, diagShape, legalFactors_length, pow_two]

theorem diagFactors_legal {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (hsel : Fin b) :
    ∀ f ∈ diagFactors P hb hS hw hsel, legal (diagShape l P b S hb hS) f := by
  intro f hf
  obtain ⟨⟨g, hg⟩, -, hf⟩ := List.mem_map.mp hf
  rw [← hf]
  exact hg

/-- The diagonal-mask control is legal under `l`. -/
theorem diagLegal {l : Limits} {P b S : ℕ} (hP : 0 < P) (hb : 0 < b)
    (hS : 0 < S) (hvol : P * b * S = l.n) (hle : b ≤ l.b)
    (hsteps : b ^ 2 ≤ l.steps) (hw : 1 ≤ l.w) (hsel : Fin b) :
    Legal l (diagControl P hb hS hw hsel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [diagControl] using hP
  · simpa [diagControl] using hb
  · simpa [diagControl] using hS
  · simpa [diagControl] using hvol
  · simpa [diagControl] using hle
  · rw [diagControl, diagFactors_length P hb hS hw hsel]; exact hsteps
  · intro f hf
    have hf' := diagFactors_legal P hb hS hw hsel f hf
    refine ⟨hf'.1, ?_, ?_⟩
    · simpa [diagControl, diagShape] using hf'.2.1
    · simpa [diagControl, diagShape] using hf'.2.2

/-- The diagonal-mask action on a full buffer `x`: shape
`⟨P, b, S, l.k, l.w⟩`, prime word `l.p`, mask factors, source `x`. -/
def diagAction {l : Limits} {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hw : 1 ≤ l.w) (hsel : Fin b)
    (x : Buffer) (hx : Full l x) : Action :=
  ⟨diagShape l P b S hb hS, hP, l.p, l.hp,
    diagFactors P hb hS hw hsel, diagFactors_legal P hb hS hw hsel,
    x, hx.len.trans hvol.symm, hx.bound, hx.full⟩

theorem diagAction_eq_action {l : Limits} {P b S : ℕ} (hP : 0 < P) (hb : 0 < b)
    (hS : 0 < S) (hvol : P * b * S = l.n) (hle : b ≤ l.b)
    (hsteps : b ^ 2 ≤ l.steps) (hw : 1 ≤ l.w) (hsel : Fin b)
    (x : Buffer) (hx : Full l x) :
    diagAction hP hb hS hvol hw hsel x hx
      = action ⟨(l, diagControl P hb hS hw hsel, x),
          diagLegal hP hb hS hvol hle hsteps hw hsel, hx⟩ := by
  have hshape : shape (diagLegal hP hb hS hvol hle hsteps hw hsel)
      = diagShape l P b S hb hS := by
    simp [shape, diagShape, diagControl]
  unfold diagAction action
  simp only [hshape]
  rfl

/-- **Exact tick readback of the diagonal mask.**  One tick of the
diagonal-mask control at `hsel`, applied to any full buffer `x`, reads
over `ZMod (value l.p)` exactly as the source bank at the selected digit
and zero elsewhere. -/
theorem tick_diagMask {l : Limits} {P b S : ℕ} (hP : 0 < P) (hb : 0 < b)
    (hS : 0 < S) (hvol : P * b * S = l.n) (hle : b ≤ l.b)
    (hsteps : b ^ 2 ≤ l.steps) (hw : 1 ≤ l.w) (hsel : Fin b)
    (x : Buffer) (hx : Full l x) [Fact (value l.p).Prime]
    {t : ℕ} (ht : t < l.k) (pr : Fin P) (h : Fin b) (r : Fin S) :
    @dstBank (value l.p) P b S (tick (diagControl P hb hS hw hsel, x)) t pr h r
      = if h = hsel then
          @srcBank (value l.p) P b S x t pr h r
        else 0 := by
  have htick : tick (diagControl P hb hS hw hsel, x)
      = (diagAction hP hb hS hvol hw hsel x hx).out := by
    rw [diagAction_eq_action hP hb hS hvol hle hsteps hw hsel x hx]
    exact tick_eq ⟨(l, diagControl P hb hS hw hsel, x),
      diagLegal hP hb hS hvol hle hsteps hw hsel, hx⟩
  rw [htick]
  exact (diagAction hP hb hS hvol hw hsel x hx).dstBank_out_diagMask
    (M := value l.p) hsel hw rfl rfl ht pr h r

/-- Existential form: there is a legal diagonal-mask control with exact
tick readback for every full buffer. -/
theorem exists_diagMask_control {l : Limits} {P b S : ℕ} (hP : 0 < P)
    (hb : 0 < b) (hS : 0 < S) (hvol : P * b * S = l.n) (hle : b ≤ l.b)
    (hsteps : b ^ 2 ≤ l.steps) (hw : 1 ≤ l.w) (hsel : Fin b) :
    ∃ c : Control, Legal l c ∧
      ∀ (x : Buffer) (hx : Full l x) [Fact (value l.p).Prime]
        {t : ℕ} (ht : t < l.k) (pr : Fin P) (h : Fin b) (r : Fin S),
        @dstBank (value l.p) P b S (tick (c, x)) t pr h r
          = if h = hsel then
              @srcBank (value l.p) P b S x t pr h r
            else 0 := by
  refine ⟨diagControl P hb hS hw hsel,
    diagLegal hP hb hS hvol hle hsteps hw hsel, ?_⟩
  intro x hx _ t ht pr h r
  exact tick_diagMask hP hb hS hvol hle hsteps hw hsel x hx ht pr h r

#print axioms diagLegal
#print axioms tick_diagMask
#print axioms exists_diagMask_control

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
