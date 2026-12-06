/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ModularArithmeticMachine
import ToTuring.Lib.List3

namespace IntegerFactoring

open Groundwork

/-- One tick for each successive square, including the starting residue. -/
def exponentTicks (m : ℕ) : List Bool :=
  false :: m.bits.takeWhile (! ·)

def oddExponent (m : ℕ) : ℕ :=
  PolyT.bval (m.bits.dropWhile (! ·))

theorem exponent_decomposition (m : ℕ) :
    m = 2 ^ ((exponentTicks m).length - 1) * oddExponent m := by
  simpa [exponentTicks, oddExponent, littleEndianValue_eq_bval, PolyT.bval_bits] using
    exponentWord_decomposition m.bits

/-- Test a supplied base against a saturated exponent. A nonunit base first
gets a GCD check, then the residue of the odd power starts the square chain. -/
def splitAtBase (n m a : ℕ) : Option ℕ :=
  (properGcd n a).elim
    (squareFactor n (modularPower n a (oddExponent m)) (exponentTicks m)) some

theorem splitAtBase_sound {n m a d : ℕ} (h : splitAtBase n m a = some d) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  unfold splitAtBase at h
  cases he : properGcd n a with
  | none => exact squareFactor_sound (by simpa [he] using h)
  | some g =>
    have hg : g = d := by simpa [he] using h
    subst d
    exact properGcd_sound he

theorem splitAtBase_of_separation {n m a i p q : ℕ}
    (hn : 0 < n) (hi : i < (exponentTicks m).length)
    (hp : 2 ≤ p) (hpn : p ∣ n) (hqn : q ∣ n)
    (hpos : p ∣ a ^ (oddExponent m * 2 ^ i) % n - 1)
    (hneg : ¬ q ∣ a ^ (oddExponent m * 2 ^ i) % n - 1) :
    splitAtBase n m a ≠ none := by
  have hn' : n ≠ 0 := ne_of_gt hn
  unfold splitAtBase
  cases h : properGcd n a with
  | some d => simp
  | none =>
    change squareFactor n (modularPower n a (oddExponent m)) (exponentTicks m) ≠ none
    rw [modularPower_spec hn']
    exact squareFactor_complete_pow hn' hi (properGcd_exposes hn hp hpn hpos hqn hneg)

/-- Try the supplied base list in order and return its first successful split. -/
def splitFromExponent (n m : ℕ) (bases : List ℕ) : Option ℕ :=
  (bases.filterMap (splitAtBase n m)).head?

theorem splitFromExponent_sound {n m d : ℕ} {bases : List ℕ}
    (h : splitFromExponent n m bases = some d) : 2 ≤ d ∧ d < n ∧ d ∣ n := by
  induction bases with
  | nil => simp [splitFromExponent] at h
  | cons a rest ih =>
    cases ha : splitAtBase n m a with
    | none => exact ih (by simpa [splitFromExponent, ha] using h)
    | some g => exact splitAtBase_sound (a := a) (m := m) (by simpa [splitFromExponent, ha] using h)

theorem splitFromExponent_of_hit {n m a : ℕ} {bases : List ℕ}
    (ha : a ∈ bases) (hh : splitAtBase n m a ≠ none) :
    splitFromExponent n m bases ≠ none := by
  induction bases with
  | nil => simp at ha
  | cons b rest ih =>
    cases hb : splitAtBase n m b with
    | some d => simp [splitFromExponent, hb]
    | none =>
      rcases List.mem_cons.mp ha with rfl | hr
      · exact (hh hb).elim
      · simpa [splitFromExponent, hb] using ih hr

private theorem exponentTicks_polyT : PolyT exponentTicks :=
  PolyT.cons' (PolyT.const false)
    (PolyT.takeWhile (f := fun (_ : Nat) b => !b) (PolyT.not' (PolyT.snd PolyT.id')) (PolyT.bits PolyT.id'))

private theorem oddExponent_polyT : PolyT oddExponent :=
  PolyT.bval' (PolyT.dropWhile (f := fun (_ : Nat) b => !b)
    (PolyT.not' (PolyT.snd PolyT.id')) (PolyT.bits PolyT.id'))

theorem splitAtBase_polyT : PolyT (fun p : ℕ × ℕ × ℕ => splitAtBase p.1 p.2.1 p.2.2) := by
  let S := Nat × Nat × Nat
  have input := PolyT.id' (α := S)
  have number := PolyT.fst input
  have exponent := PolyT.fst (PolyT.snd input)
  have base := PolyT.snd (PolyT.snd input)
  have power := PolyT.comp modularPower_polyT (PolyT.prodMk number
    (PolyT.prodMk base (PolyT.comp oddExponent_polyT exponent)))
  have ticks := PolyT.comp exponentTicks_polyT exponent
  have squared := PolyT.comp squareFactor_polyT (PolyT.prodMk number (PolyT.prodMk power ticks))
  have gcd := PolyT.comp properGcd_polyT (PolyT.prodMk number base)
  exact PolyT.optionElim (f := fun (_ : S) d => some d) gcd squared (PolyT.some' (PolyT.snd PolyT.id'))

theorem splitFromExponent_polyT : PolyT (fun p : ℕ × ℕ × List ℕ =>
    splitFromExponent p.1 p.2.1 p.2.2) := by
  let S := Nat × Nat × List Nat
  have input := PolyT.id' (α := S × Nat)
  have context := PolyT.fst input
  have target : PolyT (fun p : S × Nat => splitAtBase p.1.1 p.1.2.1 p.2) :=
    PolyT.comp splitAtBase_polyT (PolyT.prodMk (PolyT.fst context)
      (PolyT.prodMk (PolyT.fst (PolyT.snd context)) (PolyT.snd input)))
  have bases := PolyT.snd (PolyT.snd (PolyT.id' (α := S)))
  exact PolyT.head? (PolyT.filterMap (f := fun p a => splitAtBase p.1 p.2.1 a) target bases)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
