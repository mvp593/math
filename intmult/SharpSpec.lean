/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpRate
import OAI.Computability.NearSquareRoot.UniformWorstCase

/-! The explicit bound in the pinned integer multiplication machine model. -/

namespace OAI.Computability.NearSquareRoot

open IntegerMultiplication Filter

/-- One fixed machine, with the sharper runtime imposed on the actual
worst-case halting time. -/
def SharpWorstCaseSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (W n : ℝ) ≤ sharpTime C n) ∧
    (∀ n : ℕ, 0 < n → IsGreatest
      (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
        bitValue z = bitValue x * bitValue y ∧ VisitsAtMost m init t (S * n)

theorem SharpWorstCaseSpec.to_uniformWorstCase (h : SharpWorstCaseSpec) :
    UniformWorstCaseSpec := by
  obtain ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, inj,
    distinct, sep_ne, ⟨C, hC, htime⟩, greatest, run⟩ := h
  exact ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, inj,
    distinct, sep_ne, vanishingExponent_of_sharpTime hC htime, greatest, run⟩

private theorem greatest_below {E : Set ℕ} {T : ℕ}
    (hne : E.Nonempty) (bound : ∀ t ∈ E, t ≤ T) :
    ∃ w ≤ T, IsGreatest E w := by
  classical
  let L := (Finset.range (T + 1)).filter (· ∈ E)
  have hmem (t : ℕ) : t ∈ L ↔ t ∈ E := by
    simp only [L, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun ht => ⟨Nat.lt_succ_of_le (bound t ht), ht⟩⟩
  obtain ⟨t, ht⟩ := hne
  have hL : L.Nonempty := ⟨t, (hmem t).2 ht⟩
  have hw := (hmem _).1 (L.max'_mem hL)
  exact ⟨L.max' hL, bound _ hw, hw, fun u hu => L.le_max' u ((hmem u).2 hu)⟩

/-- A bounded execution for each input pair suffices. Determinism ensures
the resulting maximum bounds all actual halting traces of the same rule. -/
theorem sharpWorstCase_of_boundedRuns
    {A Q I : Type} [Finite A] [Finite Q] [Finite I]
    {bit : Bool → A} {sep blank : A} {inp out : I} {start : Q}
    {m : TM.Rule A Q I} {T : ℕ → ℕ} {S : ℕ} {C : ℝ}
    (inj : Function.Injective bit)
    (distinct : ∀ b, bit b ≠ sep ∧ bit b ≠ blank) (sep_ne : sep ≠ blank)
    (hC : 0 < C) (htime : ∀ᶠ n in atTop, (T n : ℝ) ≤ sharpTime C n)
    (run : ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
        bitValue z = bitValue x * bitValue y ∧ t ≤ T n ∧ VisitsAtMost m init t (S * n)) :
    SharpWorstCaseSpec := by
  classical
  let E n := haltingTimes m (initialConfig start inp bit sep blank) n
  have maximum (n : ℕ) (hn : 0 < n) : ∃ w ≤ T n, IsGreatest (E n) w := by
    apply greatest_below
    · let x := List.replicate n false
      have hx : x.length = n := List.length_replicate
      obtain ⟨t, c, _, htrace, hhalt, _⟩ := run n hn x x hx hx
      exact ⟨t, x, x, hx, hx, c, htrace, hhalt⟩
    · rintro t ⟨x, y, hx, hy, c, htrace, hhalt⟩
      obtain ⟨t', c', _, htrace', hhalt', _, _, _, ht', _⟩ := run n hn x y hx hy
      exact (halting_trace_unique htrace hhalt htrace' hhalt').1 ▸ ht'
  let W n := if hn : 0 < n then (maximum n hn).choose else 0
  refine ⟨A, Q, I, ‹_›, ‹_›, ‹_›, bit, sep, blank, inp, out, start, m, W, S, inj,
    distinct, sep_ne, ⟨C, hC, ?_⟩, ?_, ?_⟩
  · filter_upwards [htime, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hle : W n ≤ T n := by
      simpa [W, hnpos] using (maximum n hnpos).choose_spec.1
    exact (Nat.cast_le.mpr hle).trans hn
  · intro n hn
    simpa [W, hn] using (maximum n hn).choose_spec.2
  · intro n hn x y hx hy
    obtain ⟨t, c, z, htrace, hhalt, hword, hlen, hvalue, _, hspace⟩ := run n hn x y hx hy
    exact ⟨t, c, z, htrace, hhalt, hword, hlen, hvalue, hspace⟩

end OAI.Computability.NearSquareRoot

#print axioms OAI.Computability.NearSquareRoot.SharpWorstCaseSpec.to_uniformWorstCase
#print axioms OAI.Computability.NearSquareRoot.sharpWorstCase_of_boundedRuns
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
