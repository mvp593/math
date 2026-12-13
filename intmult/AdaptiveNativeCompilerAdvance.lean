/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- The `advance` token of the canonical compiler acts, at every flat
coordinate `j : Fin l.n` and on an arbitrary `y`, exactly as the flat
wrapped-control operator: decomposing `j` as the triple `(p, h, r)` at
the site's shape, the value is `y` at the same triple with the digit
replaced by its cyclic predecessor `clockPred h`.  This is
`operator_wrapControl_apply` transported along the definitional
unfolding of `Compiler.emit`, `Compiler.one` at `.advance`, and
`Site.advance`. -/
theorem tokAct_advance_apply (a : Compiler l) (id : ℕ) (right : Bool) (w : ℕ)
    [NeZero (shape ((a.site id right).advance a.hw).2).b]
    (y : Fin l.n → ZMod M) (j : Fin l.n) :
    ∃ (p : Fin (shape ((a.site id right).advance a.hw).2).P)
      (h : Fin (shape ((a.site id right).advance a.hw).2).b)
      (r : Fin (shape ((a.site id right).advance a.hw).2).S),
      j = Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p h r) ∧
      tokAct (M := M) a.emit w (.advance id right) y j
        = y (Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
            (idx p (AdaptiveNativeClockWrap.clockPred h) r)) := by
  have hc : Legal l (wrapControl l (a.site id right).P (a.site id right).b
      (a.site id right).S) :=
    wrapControl_legal l (a.site id right).hp (a.site id right).hb (a.site id right).hs
      (a.site id right).count (a.site id right).small
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (a.site id right).steps) a.hw
  haveI : NeZero (shape hc).b :=
    ⟨by rw [shape_wrapControl_b hc]; exact (a.site id right).hb.ne'⟩
  obtain ⟨p, h, r, hj, hk⟩ :=
    operator_wrapControl_apply (M := M) (a.site id right).hb hc w y j
  refine ⟨p, h, r, hj, ?_⟩
  have htok : tokAct (M := M) a.emit w (.advance id right) y
      = operator (M := M)
          (wrapControl l (a.site id right).P (a.site id right).b (a.site id right).S)
          ((a.site id right).advance a.hw).2 w y := by
    simp [tokAct, Compiler.emit, Compiler.one, Site.advance, runOperators]
  rw [htok]
  exact hk

/-- Forward form on a single-supported flat vector: the `advance`
token sends `Pi.single j z`, where `j` is the flat coordinate of the
triple `(p, h, r)`, to `Pi.single j' z` at the triple whose digit is
advanced by one, `(p, clockAdvance h, r)` (cyclically).  The output
coordinate reads the source at its predecessor digit, and
`clockPred (clockAdvance h) = h` while `clockAdvance (clockPred h')`
recovers `h'`, so the support moves forward by exactly one digit. -/
theorem tokAct_advance_single (a : Compiler l) (id : ℕ) (right : Bool) (w : ℕ)
    [NeZero (shape ((a.site id right).advance a.hw).2).b] (z : ZMod M)
    (p : Fin (shape ((a.site id right).advance a.hw).2).P)
    (h : Fin (shape ((a.site id right).advance a.hw).2).b)
    (r : Fin (shape ((a.site id right).advance a.hw).2).S) :
    tokAct (M := M) a.emit w (.advance id right)
        (Pi.single
          (Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p h r)) z)
      = Pi.single
          (Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
            (idx p (AdaptiveNativeDigitOrdinal.clockAdvance h) r)) z := by
  -- Injectivity of the flat triple coordinate at this shape.
  have hinj : ∀ {p₁ p₂ : Fin (shape ((a.site id right).advance a.hw).2).P}
      {h₁ h₂ : Fin (shape ((a.site id right).advance a.hw).2).b}
      {r₁ r₂ : Fin (shape ((a.site id right).advance a.hw).2).S},
      Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p₁ h₁ r₁)
        = Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p₂ h₂ r₂) →
      p₁ = p₂ ∧ h₁ = h₂ ∧ r₁ = r₂ := by
    intro p₁ p₂ h₁ h₂ r₁ r₂ heq
    have heq' : idx p₁ h₁ r₁ = idx p₂ h₂ r₂ := by
      have h2 := congrArg
        (Fin.cast (shape_volume ((a.site id right).advance a.hw).2).symm) heq
      simpa using h2
    have h3 : ((p₁, h₁), r₁) = ((p₂, h₂), r₂) := idx_injective heq'
    simp only [Prod.mk.injEq] at h3
    exact ⟨h3.1.1, h3.1.2, h3.2⟩
  -- `clockPred h' = h ↔ h' = clockAdvance h`.
  have hsucc : ∀ hh : Fin (shape ((a.site id right).advance a.hw).2).b,
      AdaptiveNativeClockWrap.clockPred (AdaptiveNativeDigitOrdinal.clockAdvance hh)
        = hh :=
    fun hh => (AdaptiveNativeClockWrap.eq_clockPred_of_clockAdvance_eq
      (i := hh) (h := AdaptiveNativeDigitOrdinal.clockAdvance hh) rfl).symm
  have hiff : ∀ hh' : Fin (shape ((a.site id right).advance a.hw).2).b,
      AdaptiveNativeClockWrap.clockPred hh' = h ↔
        hh' = AdaptiveNativeDigitOrdinal.clockAdvance h := by
    intro hh'
    constructor
    · intro hh'eq
      have h2 := congrArg AdaptiveNativeDigitOrdinal.clockAdvance hh'eq
      rw [AdaptiveNativeClockWrap.clockAdvance_clockPred] at h2
      exact h2
    · intro hh'eq
      rw [hh'eq]
      exact hsucc h
  funext k
  obtain ⟨p', h', r', hk, hkval⟩ :=
    tokAct_advance_apply (M := M) a id right w
      (Pi.single
        (Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p h r)) z) k
  rw [hkval, hk]
  by_cases hd : Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
        (idx p' h' r')
      = Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
          (idx p (AdaptiveNativeDigitOrdinal.clockAdvance h) r)
  · obtain ⟨hp, hh, rr⟩ := hinj hd
    rw [hp, hh, rr, hsucc h]
    simp
  · have hs : ¬ Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
          (idx p' (AdaptiveNativeClockWrap.clockPred h') r')
        = Fin.cast (shape_volume ((a.site id right).advance a.hw).2) (idx p h r) := by
      intro hs_eq
      apply hd
      obtain ⟨rfl, hh, rfl⟩ := hinj hs_eq
      rw [(hiff h').mp hh]
    simp [Pi.single_apply, hd, hs]

#print axioms tokAct_advance_apply
#print axioms tokAct_advance_single

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
