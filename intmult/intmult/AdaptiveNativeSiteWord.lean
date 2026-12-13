/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler

namespace AdaptiveTape.NativeSite

open AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

variable {p c d : ℕ} [NeZero p] [Fact p.Prime]

/-! ## Word codec for `ZMod p` values (existing `Bits.phrase`) -/

/-- Encode a `ZMod p` value as the binary word of its least residue:
`phrase (Nat.clog 2 p + 1) z.val`, of length exactly `Nat.clog 2 p + 1`. -/
def zmodWord (z : ZMod p) : Word :=
  phrase (Nat.clog 2 p + 1) z.val

theorem zmodWord_length (z : ZMod p) :
    (zmodWord z).length = Nat.clog 2 p + 1 :=
  phrase_length _ _

theorem zmodWord_length_le (z : ZMod p) :
    (zmodWord z).length ≤ Nat.clog 2 p + 1 :=
  le_of_eq (zmodWord_length z)

theorem zmodWord_val_lt (z : ZMod p) :
    z.val < 2 ^ (Nat.clog 2 p + 1) := by
  have h1 : z.val < p := ZMod.val_lt z
  have h2 : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide : 1 < 2) p
  have h3 : (2 : ℕ) ^ Nat.clog 2 p ≤ 2 ^ (Nat.clog 2 p + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

theorem wordValZ_zmodWord (z : ZMod p) :
    wordValZ p (zmodWord z) = z := by
  show ((value (phrase (Nat.clog 2 p + 1) z.val) : ℕ) : ZMod p) = z
  rw [value_phrase (zmodWord_val_lt z)]
  exact ZMod.natCast_zmod_val z

/-! ## Encode an arbitrary phase matrix -/

/-- The word encoding of a phase matrix `A : Fin c → Fin d → Fin d → ZMod p`:
entrywise `zmodWord`.  No oracle: the word is `phrase` of the least residue. -/
def phaseWords (A : Fin c → Fin d → Fin d → ZMod p) :
    Fin c → Fin d → Fin d → Word :=
  fun i j' j => zmodWord (A i j' j)

theorem phaseWords_length (A : Fin c → Fin d → Fin d → ZMod p)
    (i : Fin c) (j' j : Fin d) :
    (phaseWords A i j' j).length = Nat.clog 2 p + 1 :=
  zmodWord_length _

theorem phaseWords_length_le (A : Fin c → Fin d → Fin d → ZMod p) :
    ∀ i j' j, (phaseWords A i j' j).length ≤ Nat.clog 2 p + 1 :=
  fun _ _ _ => zmodWord_length_le _

theorem wordValZ_phaseWords (A : Fin c → Fin d → Fin d → ZMod p)
    (i : Fin c) (j' j : Fin d) :
    wordValZ p (phaseWords A i j' j) = A i j' j :=
  wordValZ_zmodWord _

/-- **Any `ZMod p` phase matrix has a short word family:** for every
`A : Fin c → Fin d → Fin d → ZMod p` there is a word family `aw` with every
length `≤ Nat.clog 2 p + 1` whose actual pair-loop field readback
`wordValZ p` (i.e. `(value · : ZMod p)`, the decode used by `decodedFactors`)
is exactly `A`. -/
theorem exists_phaseWord_family (A : Fin c → Fin d → Fin d → ZMod p) :
    ∃ aw : Fin c → Fin d → Fin d → Word,
      (∀ i j' j, (aw i j' j).length ≤ Nat.clog 2 p + 1) ∧
      (∀ i j' j, wordValZ p (aw i j' j) = A i j' j) :=
  ⟨phaseWords A, phaseWords_length_le A, wordValZ_phaseWords A⟩

/-! ## Decoding by the actual pair loop -/

/-- **Decoded pair-loop semantics of the encoded phase matrix.**
`runPairs` on the decoded factors of `phaseOnlyWordMatrix (phaseWords A)`
(from a zero destination) at the unchanged joint destination `(i, j')` is
`∑ j, A i j' j * src p (jointIdx i j) r` — the phase matrix `A` itself,
through the actual `decodedFactors`/`runPairs` pair loop. -/
theorem runPairs_phaseWords {P S k : ℕ} [NeZero c] (hb : 0 < c * d)
    (hS : 0 < S) (A : Fin c → Fin d → Fin d → ZMod p)
    (src : TBank P (c * d) S (ZMod p)) (pr : Fin P) (i : Fin c) (j' : Fin d)
    (r : Fin S) :
    runPairs src (fun _ _ _ => 0)
        (decodedFactors (M := p)
          (AdaptiveTape.NativePairLoop.legalFactors
            (i := tileShape P c d S k (Nat.clog 2 p + 1) hb hS)
            (phaseOnlyWordMatrix (phaseWords A))
            (phaseOnlyWordMatrix_length_le _ (phaseWords_length_le A))))
        pr (AdaptiveNativeTilePhase.jointIdx i j') r
      = ∑ j : Fin d, A i j' j
          * src pr (AdaptiveNativeTilePhase.jointIdx i j) r := by
  have h := runPairs_decodedFactors_phaseOnlyWordMatrix (M := p) (k := k)
    P hb hS (phaseWords A) (phaseWords_length_le A) src pr i j' r
  simp only [wordValZ_phaseWords] at h
  exact h

/-- **Flat operator semantics.**  The flat `operator` (actual pair-loop
field interpretation) of the legal phase-only control built from
`phaseWords A`, applied to an arbitrary `y : Fin l.n → ZMod p` at the
triple index of prefix `pr`, unchanged clock `i` and output digit `j'`,
is `∑ j, A i j' j * y` at the source triples. -/
theorem operator_phaseWords {l : Limits} {P S : ℕ} [NeZero c]
    (hP : 0 < P) (hb : 0 < c * d) (hS : 0 < S)
    (hvol : P * (c * d) * S = l.n) (hle : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps) (hw : Nat.clog 2 p + 1 ≤ l.w)
    (A : Fin c → Fin d → Fin d → ZMod p)
    (y : Fin l.n → ZMod p) (t : ℕ) (pr : Fin P) (i : Fin c) (j' : Fin d)
    (r : Fin S) :
    operator (M := p)
        (phaseOnlyControl P hb hS (phaseWords A)
          (fun i j' j => (phaseWords_length_le A i j' j).trans hw))
        (phaseOnlyLegal hP hb hS hvol hle hsteps (phaseWords A)
          (fun i j' j => (phaseWords_length_le A i j' j).trans hw)) t y
        (Fin.cast hvol (idx pr
          (AdaptiveNativeTilePhase.jointIdx i j') r))
      = ∑ j : Fin d, A i j' j * y (Fin.cast hvol
          (idx pr (AdaptiveNativeTilePhase.jointIdx i j) r)) := by
  have h := operator_phaseOnlyControl_idx (M := p) hP hb hS hvol hle hsteps
    (phaseWords A) (fun i j' j => (phaseWords_length_le A i j' j).trans hw)
    y t pr i j' r
  simp only [wordValZ_phaseWords] at h
  exact h

/-! ## Packaged as a compiler `Block` -/

/-- The encoded phase matrix as a `Block l` (the `aw` field of
`AdaptiveNativePencilCompiler.Block`), provided the width bound
`Nat.clog 2 p + 1 ≤ l.w` and the usual shape hypotheses hold. -/
def phaseBlockOfMatrix {l : Limits} {P S : ℕ}
    (hP : 0 < P) (hc : 0 < c) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (c * d) * S = l.n) (hsmall : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps) (hw : Nat.clog 2 p + 1 ≤ l.w)
    (A : Fin c → Fin d → Fin d → ZMod p) : Block l where
  P := P
  c := c
  d := d
  S := S
  hp := hP
  hc := hc
  hd := hd
  hs := hS
  count := hcount
  small := hsmall
  steps := hsteps
  aw := phaseWords A
  short := fun i j' j => (zmodWord_length_le _).trans hw

theorem phaseBlockOfMatrix_aw {l : Limits} {P S : ℕ}
    (hP : 0 < P) (hc : 0 < c) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (c * d) * S = l.n) (hsmall : c * d ≤ l.b)
    (hsteps : (c * d) ^ 2 ≤ l.steps) (hw : Nat.clog 2 p + 1 ≤ l.w)
    (A : Fin c → Fin d → Fin d → ZMod p) :
    (phaseBlockOfMatrix hP hc hd hS hcount hsmall hsteps hw A).aw
      = phaseWords A ∧
    ∀ i j' j, wordValZ p
      ((phaseBlockOfMatrix hP hc hd hS hcount hsmall hsteps hw A).aw i j' j)
      = A i j' j :=
  ⟨rfl, wordValZ_phaseWords A⟩

#print axioms wordValZ_zmodWord
#print axioms exists_phaseWord_family
#print axioms runPairs_phaseWords
#print axioms operator_phaseWords
#print axioms phaseBlockOfMatrix_aw

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
