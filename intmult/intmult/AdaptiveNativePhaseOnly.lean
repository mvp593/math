/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeOperatorPhase

/-!
# Phase-only controlled joint tile: `V` without first-clock advance

The clock-controlled tile (`AdaptiveNativeTilePhase.tileMatrix`, via
`AdaptiveNativeOperatorPhase.operator_termPhaseControl_idx`) applies the
basis matrix `AW i` prescribed for the old clock `i` at joint destination
`(clockAdvance i, j')`: the first clock advances inside the tile.

For the operator `V` of `VU = qUV` (chapter 03, sum node) the phase must
instead be applied *at the current first clock*, with no advance: `V`
reads the current first clock `i`, multiplies by the phase/matrix
prescribed for `i`, and leaves the first clock unchanged, so that it
q-commutes with the (clock-advancing) `U`.  This file is the phase-only
specialization: the joint matrix is *diagonal in the clock*

  `phaseOnlyMatrix A (jointIdx i j) (jointIdx i' j')
     = if i' = i then A i j' j else 0`,

i.e. output clock `i'` receives `A i'` only from input clock `i = i'`.
Its full `(c * d)²` enumeration, from a zero destination, at the
*unchanged* joint destination `(i, j')` equals
`∑ j, A i j' j * src p (jointIdx i j) r`.

The word-matrix version `phaseOnlyWordMatrix AW`, its legal control
`phaseOnlyControl` (mirroring `termPhaseControl` in
`AdaptiveNativeTermPhase`), and the flat-operator index theorem
`operator_phaseOnlyControl_idx` (mirroring
`operator_termPhaseControl_idx`, with `clockAdvance ii` replaced by the
unchanged `ii`) are proved here.  No representability of the flat vector
by a full buffer is used.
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

/-! ## Diagonal-clock (phase-only) joint matrix over a field -/

variable {K : Type*} [Field K] {c d : ℕ} [NeZero c]

/-- The phase-only joint matrix: input `(i, j)`, output `(i', j')` has
coefficient `A i j' j` when the output clock `i'` equals the input clock
`i` (first clock unchanged), else `0`. -/
def phaseOnlyMatrix (A : Fin c → Fin d → Fin d → K) :
    Fin (c * d) → Fin (c * d) → K :=
  fun q h =>
    if (finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1 then
      A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm h).2
        (finProdFinEquiv.symm q).2
    else 0

/-- `phaseOnlyMatrix` on explicit joint indices (the diagonal-clock form). -/
theorem phaseOnlyMatrix_jointIdx (A : Fin c → Fin d → Fin d → K)
    (i i' : Fin c) (j j' : Fin d) :
    phaseOnlyMatrix A (AdaptiveNativeTilePhase.jointIdx i j)
        (AdaptiveNativeTilePhase.jointIdx i' j')
      = if i' = i then A i j' j else 0 := by
  simp [phaseOnlyMatrix, AdaptiveNativeTilePhase.jointIdx]

/-- **Phase-only joint tile at the unchanged clock.**  From a zero
destination, the entry at joint destination `(i, j')` — the *same* clock
`i` as the input block — is `∑ j, A i j' j * src p (jointIdx i j) r`:
the basis matrix prescribed for the current clock `i` acts, and the
first clock does not advance. -/
theorem runPairs_phaseOnlyMatrix_zero (A : Fin c → Fin d → Fin d → K)
    (src : TBank P (c * d) S K) (p : Fin P) (i : Fin c) (j' : Fin d)
    (r : Fin S) :
    runPairs src (fun _ _ _ => 0)
        (AdaptiveNativeClockWrap.matrixPairs (phaseOnlyMatrix A))
        p (AdaptiveNativeTilePhase.jointIdx i j') r
      = ∑ j : Fin d, A i j' j
          * src p (AdaptiveNativeTilePhase.jointIdx i j) r := by
  have hsum :
      (∑ q : Fin (c * d), phaseOnlyMatrix A q
          (AdaptiveNativeTilePhase.jointIdx i j') * src p q r)
        = ∑ z : Fin c × Fin d,
            phaseOnlyMatrix A (finProdFinEquiv z)
              (AdaptiveNativeTilePhase.jointIdx i j') * src p (finProdFinEquiv z) r :=
    (Equiv.sum_comp finProdFinEquiv
      (fun q => phaseOnlyMatrix A q
        (AdaptiveNativeTilePhase.jointIdx i j') * src p q r)).symm
  rw [AdaptiveNativeClockWrap.runPairs_matrixPairs_zero, hsum,
    Fintype.sum_prod_type]
  have hsingle :
      (∑ i' : Fin c, ∑ j : Fin d,
          phaseOnlyMatrix A (finProdFinEquiv (i', j))
            (AdaptiveNativeTilePhase.jointIdx i j')
            * src p (finProdFinEquiv (i', j)) r)
        = ∑ j : Fin d,
            phaseOnlyMatrix A (finProdFinEquiv (i, j))
              (AdaptiveNativeTilePhase.jointIdx i j')
              * src p (finProdFinEquiv (i, j)) r := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro i' _ hi
    apply Finset.sum_eq_zero
    intro j _
    have hne : i ≠ i' := fun hh => hi hh.symm
    simp only [AdaptiveNativeTilePhase.jointIdx] at hne ⊢
    rw [phaseOnlyMatrix_jointIdx, if_neg hne, zero_mul]
  rw [hsingle]
  apply Finset.sum_congr rfl
  intro j _
  simp only [AdaptiveNativeTilePhase.jointIdx]
  rw [phaseOnlyMatrix_jointIdx, if_pos rfl]

/-! ## Word-matrix specialization -/

variable {P S k w : ℕ}

/-- The phase-only word matrix: on the diagonal clock `i' = i` it is the
prescribed basis word `AW i j' j`; off the diagonal clock it is the
empty word (value `0`). -/
def phaseOnlyWordMatrix (AW : Fin c → Fin d → Fin d → Word) :
    Fin (c * d) → Fin (c * d) → Word :=
  fun q h =>
    if (finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1 then
      AW (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm h).2
        (finProdFinEquiv.symm q).2
    else []

theorem phaseOnlyWordMatrix_length_le (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w) :
    ∀ q h, (phaseOnlyWordMatrix AW q h).length ≤ w := by
  intro q h
  unfold phaseOnlyWordMatrix
  split_ifs
  · exact hAW _ _ _
  · simp

/-- `wordValZ` of the phase-only word matrix is `phaseOnlyMatrix` of the
coefficient matrices `fun i j' j => wordValZ M (AW i j' j)`. -/
theorem wordValZ_phaseOnlyWordMatrix (AW : Fin c → Fin d → Fin d → Word)
    (q h : Fin (c * d)) :
    wordValZ M (phaseOnlyWordMatrix AW q h)
      = phaseOnlyMatrix (fun i j' j => wordValZ M (AW i j' j)) q h := by
  unfold phaseOnlyWordMatrix phaseOnlyMatrix
  by_cases hc : (finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    simp [wordValZ]

/-- **Phase-only tile specialization.**  The decoded legal factors of the
phase-only word matrix are exactly `matrixPairs (phaseOnlyMatrix …)`. -/
theorem decodedFactors_phaseOnlyWordMatrix (P : ℕ) (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w) :
    decodedFactors (M := M)
        (AdaptiveTape.NativePairLoop.legalFactors
          (i := tileShape P c d S k w hb hpos) (phaseOnlyWordMatrix AW)
          (phaseOnlyWordMatrix_length_le AW hAW))
      = AdaptiveNativeClockWrap.matrixPairs
          (phaseOnlyMatrix (fun i j' j => wordValZ M (AW i j' j))) := by
  rw [decodedFactors_legalFactors]
  congr 1
  funext q h
  exact wordValZ_phaseOnlyWordMatrix AW q h

/-- **Phase-only tile semantics of decoded factors.**  From a zero
destination, `runPairs` on the decoded phase-only factors at the
*unchanged* joint destination `(i, j')` is
`∑ j, wordValZ M (AW i j' j) * src p (jointIdx i j) r`. -/
theorem runPairs_decodedFactors_phaseOnlyWordMatrix (P : ℕ) (hb : 0 < c * d)
    (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w)
    (src : TBank P (c * d) S (ZMod M)) (p : Fin P) (i : Fin c) (j' : Fin d)
    (r : Fin S) :
    runPairs src (fun _ _ _ => 0)
        (decodedFactors (M := M)
          (AdaptiveTape.NativePairLoop.legalFactors
            (i := tileShape P c d S k w hb hpos) (phaseOnlyWordMatrix AW)
            (phaseOnlyWordMatrix_length_le AW hAW)))
        p (AdaptiveNativeTilePhase.jointIdx i j') r
      = ∑ j : Fin d, wordValZ M (AW i j' j)
          * src p (AdaptiveNativeTilePhase.jointIdx i j) r := by
  rw [decodedFactors_phaseOnlyWordMatrix (M := M) P hb hpos AW hAW]
  exact runPairs_phaseOnlyMatrix_zero
    (fun i j' j => wordValZ M (AW i j' j)) src p i j' r

/-! ## Legal phase-only control (mirroring `termPhaseControl`) -/

/-- The joint shape of local radix `c * d` under limits `l`. -/
def phaseOnlyShape (P : ℕ) {c d S : ℕ} (hb : 0 < c * d) (hS : 0 < S) : Shape :=
  tileShape P c d S l.k l.w hb hS

/-- The packed plain factors of the phase-only word matrix at the joint
shape. -/
def phaseOnlyFactors (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) : List Factor :=
  (AdaptiveTape.NativePairLoop.legalFactors
    (i := tileShape P c d S l.k l.w hb hS) (phaseOnlyWordMatrix AW)
    (phaseOnlyWordMatrix_length_le AW hAW)).map Subtype.val

/-- Phase-only control: phase-only tile factors, prime word `l.p`, and
tally dimensions `P`, `c * d`, `S`. -/
def phaseOnlyControl (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) : Control :=
  (phaseOnlyFactors P hb hS AW hAW, (l.p, tally P, tally (c * d), tally S))

theorem phaseOnlyFactors_length (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d)
    (hS : 0 < S) (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    (phaseOnlyFactors P hb hS AW hAW).length = (c * d) ^ 2 := by
  simp [phaseOnlyFactors, legalFactors_length, pow_two]

theorem phaseOnlyFactors_legal (P : ℕ) {c d S : ℕ} [NeZero c] (hb : 0 < c * d)
    (hS : 0 < S) (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    ∀ f ∈ phaseOnlyFactors P hb hS AW hAW,
      legal (tileShape P c d S l.k l.w hb hS) f := by
  intro f hf
  obtain ⟨⟨g, hg⟩, -, hf⟩ := List.mem_map.mp hf
  rw [← hf]
  exact hg

/-- The phase-only control is legal under `l`. -/
theorem phaseOnlyLegal {P c d S : ℕ} [NeZero c] (hP : 0 < P) (hb : 0 < c * d)
    (hS : 0 < S) (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    Legal l (phaseOnlyControl P hb hS AW hAW) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [phaseOnlyControl] using hP
  · simpa [phaseOnlyControl] using hb
  · simpa [phaseOnlyControl] using hS
  · simpa [phaseOnlyControl] using hvol
  · simpa [phaseOnlyControl] using hle
  · rw [phaseOnlyControl, phaseOnlyFactors_length P hb hS AW hAW]; exact hsteps
  · intro f hf
    have hf' := phaseOnlyFactors_legal (l := l) P hb hS AW hAW f hf
    refine ⟨hf'.1, ?_, ?_⟩
    · simpa [phaseOnlyControl, tileShape] using hf'.2.1
    · simpa [phaseOnlyControl, tileShape] using hf'.2.2

/-! ## Flat operator theorem (mirroring `AdaptiveNativeOperatorPhase`) -/

/-- Components of the phase-only control's shape are `P`, `c * d`, `S`. -/
theorem phaseOnly_shape_components {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    (shape (phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW)).P = P
      ∧ (shape (phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW)).b = c * d
      ∧ (shape (phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW)).S = S := by
  simp [shape, phaseOnlyControl]

/-- The shape of the legal phase-only control is the tile shape. -/
theorem phaseOnly_shape_eq {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w) :
    shape (phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW)
      = tileShape P c d S l.k l.w hb hS := by
  simp [shape, phaseOnlyControl, tileShape]

/-- **General-shape phase-only evaluation of decoded factors.**  At any
shape `i` equal to the tile shape, for any attached legal factor list
`fs` whose underlying values are those of the phase-only legal factors,
`runPairs` from zero at the *unchanged* joint destination (transported
along the shape equality) is the phase-only sum. -/
theorem runPairs_decodedFactors_phase_of {P c d S : ℕ} [NeZero c]
    (hb : 0 < c * d) (hS : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    {i : Shape} (hi : i = tileShape P c d S l.k l.w hb hS)
    {fs : List {f : Factor // legal i f}}
    (hfs : fs.map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors
          (i := tileShape P c d S l.k l.w hb hS) (phaseOnlyWordMatrix AW)
          (phaseOnlyWordMatrix_length_le AW hAW)).map Subtype.val)
    (src : TBank i.P i.b i.S (ZMod M)) (pr : Fin i.P) (ii : Fin c)
    (j' : Fin d) (r : Fin i.S) :
    runPairs src (fun _ _ _ => 0) (decodedFactors (M := M) fs) pr
        (Fin.cast (show c * d = i.b by rw [hi])
          (AdaptiveNativeTilePhase.jointIdx ii j')) r
      = ∑ j : Fin d, wordValZ M (AW ii j' j)
          * src pr (Fin.cast (show c * d = i.b by rw [hi])
              (AdaptiveNativeTilePhase.jointIdx ii j)) r := by
  subst hi
  rw [decodedFactors_eq_of_map_val_eq hfs]
  exact runPairs_decodedFactors_phaseOnlyWordMatrix (M := M) P hb hS AW hAW
    src pr ii j' r

/-- **Flat operator phase-only joint action on an arbitrary vector.**
The operator of `phaseOnlyControl` at any word coordinate `t` (the
operator is independent of `t` and of any buffer), applied to an
arbitrary `y : Fin l.n → ZMod M`, at the triple index of prefix `pr`,
*unchanged* joint destination `(ii, j')` and suffix `r` — note: `ii`,
not `clockAdvance ii` — equals
`∑ j, wordValZ M (AW ii j' j) * y` at the triple `(pr, jointIdx ii j, r)`. -/
theorem operator_phaseOnlyControl_idx {P c d S : ℕ} [NeZero c] (hP : 0 < P)
    (hb : 0 < c * d) (hS : 0 < S) (hvol : P * (c * d) * S = l.n)
    (hle : c * d ≤ l.b) (hsteps : (c * d) ^ 2 ≤ l.steps)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ l.w)
    (y : Fin l.n → ZMod M) (t : ℕ) (pr : Fin P) (ii : Fin c) (j' : Fin d)
    (r : Fin S) :
    operator (M := M) (phaseOnlyControl P hb hS AW hAW)
        (phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW) t y
        (Fin.cast hvol (idx pr
          (AdaptiveNativeTilePhase.jointIdx ii j') r))
      = ∑ j : Fin d, wordValZ M (AW ii j' j)
          * y (Fin.cast hvol
              (idx pr (AdaptiveNativeTilePhase.jointIdx ii j) r)) := by
  have hc := phaseOnlyLegal hP hb hS hvol hle hsteps AW hAW
  have hshape := phaseOnly_shape_eq (l := l) hP hb hS hvol hle hsteps AW hAW
  obtain ⟨hP', hb', hS'⟩ := phaseOnly_shape_components (l := l)
    hP hb hS hvol hle hsteps AW hAW
  have hfs : (legalFactors (phaseOnlyControl P hb hS AW hAW) hc).map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors
          (i := tileShape P c d S l.k l.w hb hS) (phaseOnlyWordMatrix AW)
          (phaseOnlyWordMatrix_length_le AW hAW)).map Subtype.val := by
    rw [legalFactors_map_val]
    rfl
  unfold operator decodedOf
  have hidxeq : (Fin.cast (shape_volume hc).symm)
        (Fin.cast hvol (idx pr
          (AdaptiveNativeTilePhase.jointIdx ii j') r))
      = idx (Fin.cast hP'.symm pr)
          (Fin.cast hb'.symm
            (AdaptiveNativeTilePhase.jointIdx ii j'))
          (Fin.cast hS'.symm r) := by
    apply Fin.ext
    simp [idx_val, hP', hb', hS']
  rw [hidxeq, toFlat_idx]
  have hdest : (Fin.cast hb'.symm
        (AdaptiveNativeTilePhase.jointIdx ii j') :
        Fin (shape hc).b)
      = Fin.cast (show c * d = (shape hc).b by rw [hshape])
          (AdaptiveNativeTilePhase.jointIdx ii j') :=
    Fin.ext rfl
  rw [hdest]
  rw [runPairs_decodedFactors_phase_of (l := l) (M := M) hb hS AW hAW hshape hfs
    (ofFlat fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
      y (Fin.cast (shape_volume hc) q))
    (Fin.cast hP'.symm pr) ii j' (Fin.cast hS'.symm r)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply congrArg y
  apply Fin.ext
  simp [idx_val, hP', hb', hS', AdaptiveNativeTilePhase.jointIdx_val]

#print axioms phaseOnlyMatrix_jointIdx
#print axioms runPairs_phaseOnlyMatrix_zero
#print axioms wordValZ_phaseOnlyWordMatrix
#print axioms decodedFactors_phaseOnlyWordMatrix
#print axioms runPairs_decodedFactors_phaseOnlyWordMatrix
#print axioms phaseOnlyLegal
#print axioms runPairs_decodedFactors_phase_of
#print axioms operator_phaseOnlyControl_idx

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
