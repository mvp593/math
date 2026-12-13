/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativeActionPhase

/-!
# Joint-phase control for the native-pair loop path (term phase)

For limits `l`, positive dimensions `P S` and a local radix `c * d`
(clock `c` × basis `d`, with `[NeZero c]`), `0 < c * d`, `P * (c * d) * S = l.n`,
`c * d ≤ l.b` and `(c * d) ^ 2 ≤ l.steps`, the packed legal factors of the
tile word matrix `tileWordMatrix AW` (basis words `AW i j' j` of length
`≤ l.w`, prescribed for old clock `i` at the clock advance
`clockAdvance i`) give a legal control: its factor list is that packed
list, of length `(c * d) ^ 2`, with prime word `l.p` and tally dimensions
`P`, `c * d`, `S`.  For every full buffer `x`, one `tick` of this control
reads back exactly as `Action.dstBank_out_jointPhase` predicts for the
corresponding action, over the prime modulus `M = value l.p`: at word
coordinate `t < l.k`, prefix `pr`, old clock `i`, basis output `j'` and
suffix `r`, the destination bank at joint destination
`(clockAdvance i, j')` is
`∑ j, wordValZ M (AW i j' j) * srcBank pr (jointIdx i j) r`.

This follows the diagonal-mask control of `AdaptiveNativePathMask`, with
names prefixed `termPhase` to avoid colliding with `PathSem`.
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

variable {l : Limits}

/-- The joint shape of local radix `c * d` under limits `l`:
`tileShape P c d S l.k l.w hb hS`, i.e. `⟨P, c * d, S, l.k, l.w, hb, hS⟩`. -/
def termPhaseShape (P : ℕ) {c d S : ℕ} (hb : 0 < c * d) (hS : 0 < S) : Shape :=
  tileShape P c d S l.k l.w hb hS

/-- The packed legal factors of the tile word matrix `tileWordMatrix AW`
at the joint shape, as plain factors. -/
def termPhaseFactors (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) : List Factor :=
  (legalFactors (i := tileShape P c d S l.k l.w hb hS) (tileWordMatrix AW)
    (tileWordMatrix_length_le AW hAW)).map Subtype.val

/-- Joint-phase control: tile factors, prime word `l.p`, and tally
dimensions `P`, `c * d`, `S`. -/
def termPhaseControl (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) : Control :=
  (termPhaseFactors P hb hS AW hAW, (l.p, tally P, tally (c * d), tally S))

theorem termPhaseFactors_length (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d)
    (hS : 0 < S) (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    (termPhaseFactors P hb hS AW hAW).length = (c * d) ^ 2 := by
  simp [termPhaseFactors, legalFactors_length, pow_two]

theorem termPhaseFactors_legal (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d)
    (hS : 0 < S) (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    ∀ f ∈ termPhaseFactors P hb hS AW hAW,
      legal (tileShape P c d S l.k l.w hb hS) f := by
  intro f hf
  obtain ⟨⟨g, hg⟩, -, hf⟩ := List.mem_map.mp hf
  rw [← hf]
  exact hg

/-- The joint-phase control is legal under `l`. -/
theorem termPhaseLegal {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d)
    (hS : 0 < S) (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    Legal l (termPhaseControl P hb hS AW hAW) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [termPhaseControl] using hP
  · simpa [termPhaseControl] using hb
  · simpa [termPhaseControl] using hS
  · simpa [termPhaseControl] using hvol
  · simpa [termPhaseControl] using hle
  · rw [termPhaseControl, termPhaseFactors_length P hb hS AW hAW]; exact hsteps
  · intro f hf
    have hf' := termPhaseFactors_legal (l := l) P hb hS AW hAW f hf
    refine ⟨hf'.1, ?_, ?_⟩
    · simpa [termPhaseControl, tileShape] using hf'.2.1
    · simpa [termPhaseControl, tileShape] using hf'.2.2

/-- The joint-phase action on a full buffer `x`: joint shape
`⟨P, c * d, S, l.k, l.w⟩`, prime word `l.p`, tile factors, source `x`. -/
def termPhaseAction {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d) (hS : 0 < S)
    (hvol : P * (c * d) * S = l.n)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    (x : Buffer) (hx : Full l x) : Action :=
  ⟨termPhaseShape (l := l) P hb hS, hP, l.p, l.hp,
    termPhaseFactors P hb hS AW hAW, termPhaseFactors_legal P hb hS AW hAW,
    x, hx.len.trans hvol.symm, hx.bound, hx.full⟩

theorem termPhaseAction_eq_action {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d)
    (hS : 0 < S) (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    (x : Buffer) (hx : Full l x) :
    termPhaseAction hP hb hS hvol AW hAW x hx
      = action ⟨(l, termPhaseControl P hb hS AW hAW, x),
          termPhaseLegal hP hb hS hvol hle hsteps AW hAW, hx⟩ := by
  have hshape : shape (termPhaseLegal hP hb hS hvol hle hsteps AW hAW)
      = termPhaseShape (l := l) P hb hS := by
    simp [shape, termPhaseShape, termPhaseControl, tileShape]
  unfold termPhaseAction action
  simp only [hshape]
  rfl

/-- **Exact tick readback of the joint phase.**  One tick of the
joint-phase control for `AW`, applied to any full buffer `x`, reads over
`ZMod (value l.p)` exactly as `Action.dstBank_out_jointPhase` predicts:
at joint destination `(clockAdvance i, j')` the value is
`∑ j, wordValZ (AW i j' j) * srcBank x pr (jointIdx i j) r`. -/
theorem tick_termPhaseJoint {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d)
    (hS : 0 < S) (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    (x : Buffer) (hx : Full l x) [Fact (value l.p).Prime]
    {t : ℕ} (ht : t < l.k) (pr : Fin P) (i : Fin c) (j' : Fin d) (r : Fin S) :
    @dstBank (value l.p) P (c * d) S
        (tick (termPhaseControl P hb hS AW hAW, x)) t pr
        (AdaptiveNativeTilePhase.jointIdx
          (AdaptiveNativeDigitOrdinal.clockAdvance i) j') r
      = ∑ j : Fin d, wordValZ (value l.p) (AW i j' j)
          * (@srcBank (value l.p) P (c * d) S x t pr
              (AdaptiveNativeTilePhase.jointIdx i j) r) := by
  have htick : tick (termPhaseControl P hb hS AW hAW, x)
      = (termPhaseAction hP hb hS hvol AW hAW x hx).out := by
    rw [termPhaseAction_eq_action hP hb hS hvol hle hsteps AW hAW x hx]
    exact tick_eq ⟨(l, termPhaseControl P hb hS AW hAW, x),
      termPhaseLegal hP hb hS hvol hle hsteps AW hAW, hx⟩
  rw [htick]
  exact Action.dstBank_out_jointPhase (M := value l.p) hb hS AW hAW hP l.p l.hp x
    (hx.len.trans hvol.symm) hx.bound hx.full rfl
    (termPhaseFactors_legal P hb hS AW hAW) rfl ht pr i j' r

/-- Existential form: there is a legal joint-phase control with exact
tick readback for every full buffer. -/
theorem exists_termPhase_control {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d)
    (hS : 0 < S) (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    ∃ ctl : Control, Legal l ctl ∧
      ∀ (x : Buffer) (hx : Full l x) [Fact (value l.p).Prime]
        {t : ℕ} (ht : t < l.k) (pr : Fin P) (i : Fin c) (j' : Fin d) (r : Fin S),
        @dstBank (value l.p) P (c * d) S (tick (ctl, x)) t pr
            (AdaptiveNativeTilePhase.jointIdx
              (AdaptiveNativeDigitOrdinal.clockAdvance i) j') r
          = ∑ j : Fin d, wordValZ (value l.p) (AW i j' j)
              * (@srcBank (value l.p) P (c * d) S x t pr
                  (AdaptiveNativeTilePhase.jointIdx i j) r) := by
  refine ⟨termPhaseControl P hb hS AW hAW,
    termPhaseLegal hP hb hS hvol hle hsteps AW hAW, ?_⟩
  intro x hx _ t ht pr i j' r
  exact tick_termPhaseJoint hP hb hS hvol hle hsteps AW hAW x hx ht pr i j' r

#print axioms termPhaseLegal
#print axioms tick_termPhaseJoint
#print axioms exists_termPhase_control

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
