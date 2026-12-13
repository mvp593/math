/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativeTermPhase
import AdaptiveNativePathSem

/-!
# Operator (flat) joint phase for `termPhaseControl`

For limits `l`, positive dimensions `P S` and a local radix `c * d`
(clock `c` × basis `d`, with `[NeZero c]`), `0 < c * d`,
`P * (c * d) * S = l.n`, `c * d ≤ l.b` and `(c * d) ^ 2 ≤ l.steps`, the
flat `operator` (from `AdaptiveNativePathSem`) of the joint-phase control
`termPhaseControl P hb hS AW hAW` (from `AdaptiveNativeTermPhase`), with
its legality proof `termPhaseLegal`, applied to an **arbitrary** flat
vector `y : Fin l.n → ZMod M` (`M` prime, no buffer and no `Full`
representability hypothesis on `y`), at the flat triple index
`Fin.cast hvol (idx pr (jointIdx (clockAdvance i) j') r)`, is exactly
the joint-matrix sum over the basis coordinate:

`∑ j, wordValZ M (AW i j' j) * y (Fin.cast hvol (idx pr (jointIdx i j) r))`.

Proof route via decoded factors: `decodedOf` of the control is
`decodedFactors` of its attached legal factor list, which depends only
on the underlying factor values (`decodedFactors_eq_of_map_val_eq`); a
general shape lemma (proved by substituting the shape equality) reduces
`runPairs` on any attached list with the tile factors' values to the
joint-matrix evaluation `runPairs_decodedFactors_tileWordMatrix`.
No representability of `y` by a full buffer is used.
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- Components of the control's shape are `P`, `c * d`, `S`. -/
theorem termPhase_shape_components {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    (shape (termPhaseLegal hP hb hS hvol hle hsteps AW hAW)).P = P
      ∧ (shape (termPhaseLegal hP hb hS hvol hle hsteps AW hAW)).b = c * d
      ∧ (shape (termPhaseLegal hP hb hS hvol hle hsteps AW hAW)).S = S := by
  simp [shape, termPhaseControl]

/-- The shape of the legal joint-phase control is the tile shape. -/
theorem termPhase_shape_eq {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    shape (termPhaseLegal hP hb hS hvol hle hsteps AW hAW)
      = tileShape P c d S l.k l.w hb hS := by
  simp [shape, termPhaseControl, tileShape]

/-- **General-shape joint evaluation of decoded factors.**  At any shape
`i` equal to the tile shape, for any attached legal factor list `fs`
whose underlying values are those of the tile legal factors, `runPairs`
from zero at the advanced joint destination (transported along the
shape equality) is the joint-matrix sum.  Proved by substituting
`i = tileShape`, identifying decoded factors via
`decodedFactors_eq_of_map_val_eq`, and applying
`runPairs_decodedFactors_tileWordMatrix`. -/
theorem runPairs_decodedFactors_tile_of {P c d S : ℕ} [NeZero c]
    (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    {i : Shape} (hi : i = tileShape P c d S l.k l.w hb hS)
    {fs : List {f : Factor // legal i f}}
    (hfs : fs.map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors
          (i := tileShape P c d S l.k l.w hb hS) (tileWordMatrix AW)
          (tileWordMatrix_length_le AW hAW)).map Subtype.val)
    (src : TBank i.P i.b i.S (ZMod M)) (pr : Fin i.P) (ii : Fin c)
    (j' : Fin d) (r : Fin i.S) :
    runPairs src (fun _ _ _ => 0) (decodedFactors (M := M) fs) pr
        (Fin.cast (show c * d = i.b by rw [hi])
          (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j')) r
      = ∑ j : Fin d, wordValZ M (AW ii j' j)
          * src pr (Fin.cast (show c * d = i.b by rw [hi])
              (AdaptiveNativeTilePhase.jointIdx ii j)) r := by
  subst hi
  rw [decodedFactors_eq_of_map_val_eq hfs]
  exact runPairs_decodedFactors_tileWordMatrix (M := M) P hb hS AW hAW
    src pr ii j' r

/-- **Flat operator joint phase on an arbitrary vector.**  The operator of
`termPhaseControl` at any word coordinate `t` (the operator is
independent of `t` and of any buffer), applied to an arbitrary
`y : Fin l.n → ZMod M`, at the triple index of prefix `pr`, advanced
joint destination `(clockAdvance ii, j')` and suffix `r`, equals
`∑ j, wordValZ M (AW ii j' j) * y` at the triple `(pr, jointIdx ii j, r)`. -/
theorem operator_termPhaseControl_idx {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    (y : Fin l.n → ZMod M) (t : ℕ) (pr : Fin P) (ii : Fin c) (j' : Fin d)
    (r : Fin S) :
    operator (M := M) (termPhaseControl P hb hS AW hAW)
        (termPhaseLegal hP hb hS hvol hle hsteps AW hAW) t y
        (Fin.cast hvol (idx pr
          (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j') r))
      = ∑ j : Fin d, wordValZ M (AW ii j' j)
          * y (Fin.cast hvol
              (idx pr (AdaptiveNativeTilePhase.jointIdx ii j) r)) := by
  have hc := termPhaseLegal hP hb hS hvol hle hsteps AW hAW
  have hshape := termPhase_shape_eq (l := l) hP hb hS hvol hle hsteps AW hAW
  obtain ⟨hP', hb', hS'⟩ := termPhase_shape_components (l := l)
    hP hb hS hvol hle hsteps AW hAW
  have hfs : (legalFactors (termPhaseControl P hb hS AW hAW) hc).map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors
          (i := tileShape P c d S l.k l.w hb hS) (tileWordMatrix AW)
          (tileWordMatrix_length_le AW hAW)).map Subtype.val := by
    rw [legalFactors_map_val]
    rfl
  unfold operator decodedOf
  have hcast : ∀ (e : c * d = (shape hc).b) (x : Fin (c * d)) (y' : Fin (c * d)),
      Fin.cast hb'.symm x = Fin.cast e y' → x = y' := by
    intro e x y' h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa using this
  have hidxeq : (Fin.cast (shape_volume hc).symm)
        (Fin.cast hvol (idx pr
          (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j') r))
      = idx (Fin.cast hP'.symm pr)
          (Fin.cast hb'.symm
            (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j'))
          (Fin.cast hS'.symm r) := by
    apply Fin.ext
    simp [idx_val, hP', hb', hS']
  rw [hidxeq, toFlat_idx]
  have hdest : (Fin.cast hb'.symm
        (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j') :
        Fin (shape hc).b)
      = Fin.cast (show c * d = (shape hc).b by rw [hshape])
          (AdaptiveNativeTilePhase.jointIdx (clockAdvance ii) j') :=
    Fin.ext rfl
  rw [hdest]
  rw [runPairs_decodedFactors_tile_of (l := l) (M := M) hb hS AW hAW hshape hfs
    (ofFlat fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
      y (Fin.cast (shape_volume hc) q))
    (Fin.cast hP'.symm pr) ii j' (Fin.cast hS'.symm r)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply congrArg y
  apply Fin.ext
  simp [idx_val, hP', hb', hS', AdaptiveNativeTilePhase.jointIdx_val]

#print axioms termPhase_shape_components
#print axioms termPhase_shape_eq
#print axioms runPairs_decodedFactors_tile_of
#print axioms operator_termPhaseControl_idx

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
