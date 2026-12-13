/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftEntry

/-!
# Clock powers from an arbitrary figured clock function

For every positive `C : WidePacket cutoff → ℕ` that is a binary
`Carry.Figure` in `descRegime cutoff` and satisfies
`Nat.clog 2 (C i) ≤ (2 + interchangeArity parameter i.1.n)^89999`,
this module builds an actual `Clock (shiftGateCutoff parameter) parameter`
(the `Clock` structure of `AdaptiveNativeShiftEntry`).

The `coeff` field stores *only abstract lengths*: the shift list is
`List.replicate (shiftR parameter i.1.n) (false, [])` and the clock list
is `List.replicate (C i) (false, [])`.  No concrete emitted coefficient
table is produced; the exact dimensions are the replicate lengths.

It also proves the binary product-of-powers figure theorem: for a fixed
list of variable bases (each a `Carry.Figure`) and variable exponents
(each realized), the pointwise product of `base^exponent` over the list
is again a `Carry.Figure`, by `Carry.Figure.repeated` on each factor and
`Carry.Figure.multiplied` across the list.
-/

namespace AdaptiveTape.NativeLiveFrame

open OAI.Computability.IntegerMultiplication Code
open InterchangeFrameExec InterchangePivotHeader NativeShiftGuard NativeShiftFigure
open NativeRectFromDyadic

noncomputable section

/-!## The replicate-length coefficient tuple -/

/-- Dummy signed entry used only to give the replicate lists their
length; the content is irrelevant (only lengths are read downstream). -/
abbrev dummySigned : PackedSignedClock.Stream.Slot.Coefficients :=
  ((false, []), (false, []), (false, []), [], [])

/-- Coefficient tuple for packet `i` whose shift list has length
`shiftR parameter i.1.n` and whose clock list has length `C i`, both
via `List.replicate`. -/
def powerCoeff {cutoff : ℕ} (parameter : ℕ) (C : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) : PackedSignedClock.Stream.Slot.Coefficients :=
  ((false, []), (false, []), (false, []),
    List.replicate (shiftR parameter i.1.n) (false, []),
    List.replicate (C i) (false, []))

/-- **Exact shift dimension.** `dyadicShifts (powerCoeff parameter C i) = R`. -/
theorem powerCoeff_shifts {cutoff parameter : ℕ} (C : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) :
    dyadicShifts (powerCoeff parameter C i) = shiftR parameter i.1.n := by
  simp [powerCoeff, dyadicShifts]

/-- **Exact clock dimension / `C` equation.**
`dyadicClocks (powerCoeff parameter C i) = C i`. -/
theorem powerCoeff_clocks {cutoff parameter : ℕ} (C : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) :
    dyadicClocks (powerCoeff parameter C i) = C i := by
  simp [powerCoeff, dyadicClocks]

/-- **Exact product dimension.**
`dyadicShifts (powerCoeff parameter C i) * dyadicClocks (powerCoeff parameter C i) = R * C i`. -/
theorem powerCoeff_stride {cutoff parameter : ℕ} (C : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) :
    dyadicShifts (powerCoeff parameter C i) * dyadicClocks (powerCoeff parameter C i)
      = shiftR parameter i.1.n * C i := by
  rw [powerCoeff_shifts, powerCoeff_clocks]

/-- The shift lengths of `powerCoeff` form the shift figure:
`Carry.Figure (descRegime cutoff) R`, by `shiftR_figure`. -/
theorem powerCoeff_shifts_figure {cutoff parameter : ℕ}
    (C : WidePacket cutoff → ℕ) :
    Carry.Figure (descRegime cutoff)
      (fun i : WidePacket cutoff => dyadicShifts (powerCoeff parameter C i)) := by
  have h : (fun i : WidePacket cutoff => dyadicShifts (powerCoeff parameter C i))
      = (fun i : WidePacket cutoff => shiftR parameter i.1.n) :=
    funext (powerCoeff_shifts C)
  rw [h]
  exact shiftR_figure cutoff parameter

/-!## Product of a fixed list of realized bases to realized exponents -/

/-- Pointwise product, over a fixed list of `(base, exponent)` pairs,
of `base i ^ exponent i`. -/
def prodPowers {cutoff : ℕ}
    (factors : List ((WidePacket cutoff → ℕ) × (WidePacket cutoff → ℕ)))
    (i : WidePacket cutoff) : ℕ :=
  (factors.map (fun p => p.1 i ^ p.2 i)).prod

/-- **Binary repeated product figure.** For a fixed list of variable
bases, each a `Carry.Figure`, and variable exponents, each realized,
the product `∏ (base i)^(exponent i)` is a `Carry.Figure`:
`Carry.Figure.repeated` on every factor, `Carry.Figure.multiplied`
across the list, `Carry.Figure.natural 1` for the empty product. -/
theorem figure_prodPowers {cutoff : ℕ}
    (factors : List ((WidePacket cutoff → ℕ) × (WidePacket cutoff → ℕ)))
    (h : ∀ p ∈ factors,
      Carry.Figure (descRegime cutoff) p.1 ∧
        Staff.Realizes (descRegime cutoff) p.2) :
    Carry.Figure (descRegime cutoff) (fun i => prodPowers factors i) := by
  induction factors with
  | nil =>
      simpa [prodPowers] using
        (Carry.Figure.natural (r := descRegime cutoff) 1)
  | cons p ps ih =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps,
          Carry.Figure (descRegime cutoff) q.1 ∧
            Staff.Realizes (descRegime cutoff) q.2 :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      have hrep : Carry.Figure (descRegime cutoff)
          (fun i => p.1 i ^ p.2 i) := hp.1.repeated hp.2
      have hrest : Carry.Figure (descRegime cutoff)
          (fun i => prodPowers ps i) := ih hps
      have hmul := hrep.multiplied hrest
      simpa [prodPowers] using hmul

/-- Positivity of a product of powers of positive bases. -/
theorem prodPowers_pos {cutoff : ℕ}
    (factors : List ((WidePacket cutoff → ℕ) × (WidePacket cutoff → ℕ)))
    (h : ∀ p ∈ factors, ∀ i, 0 < p.1 i) (i : WidePacket cutoff) :
    0 < prodPowers factors i := by
  induction factors with
  | nil => simp [prodPowers]
  | cons p ps ih =>
      have hps : ∀ q ∈ ps, ∀ j, 0 < q.1 j :=
        fun q hq j => h q (List.mem_cons_of_mem p hq) j
      have hp : 0 < p.1 i ^ p.2 i :=
        pow_pos (h p (by simp) i) _
      have hr : 0 < prodPowers ps i := ih hps
      simp only [prodPowers, List.map_cons, List.prod_cons]
      exact Nat.mul_pos hp hr

/-!## The Clock family at the gate cutoff -/

/-- **Actual Clock family.** For arbitrary `C` with a binary
`Carry.Figure`, positivity, and
`Nat.clog 2 (C i) ≤ (2 + interchangeArity parameter i.1.n)^89999`,
the `Clock` at cutoff `shiftGateCutoff parameter` (with
`parameter ≥ 40000`), whose coefficient lists are replicate-length
lists of lengths `R = shiftR parameter i.1.n` and `C i`. -/
def clockOfFigure {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999) :
    Clock (shiftGateCutoff parameter) parameter where
  gate := le_refl _
  large := hpar
  coeff := powerCoeff parameter C
  count := fun i => powerCoeff_shifts C i
  figure := by
    have h : (fun i : WidePacket (shiftGateCutoff parameter) =>
        dyadicClocks (powerCoeff parameter C i)) = C :=
      funext (powerCoeff_clocks C)
    rw [h]
    exact hFig
  pos := fun i => by
    rw [powerCoeff_clocks]
    exact hPos i
  bits := Or.inl fun i => by
    rw [powerCoeff_clocks]
    exact hSmall i

/-- The clock dimension of the constructed `Clock` is exactly `C`:
`dyadicClocks ((clockOfFigure …).coeff i) = C i`. -/
theorem clockOfFigure_clocks {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999)
    (i : WidePacket (shiftGateCutoff parameter)) :
    dyadicClocks ((clockOfFigure hpar C hFig hPos hSmall).coeff i) = C i :=
  powerCoeff_clocks C i

/-- The shift dimension of the constructed `Clock` is exactly `R`. -/
theorem clockOfFigure_shifts {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999)
    (i : WidePacket (shiftGateCutoff parameter)) :
    dyadicShifts ((clockOfFigure hpar C hFig hPos hSmall).coeff i)
      = shiftR parameter i.1.n :=
  powerCoeff_shifts C i

/-- Existential form: a cutoff (namely `shiftGateCutoff parameter`)
and a `Clock` there realizing arbitrary figured `C`. -/
theorem exists_clockOfFigure {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999) :
    ∃ _cl : Clock (shiftGateCutoff parameter) parameter,
      (∀ i : WidePacket (shiftGateCutoff parameter),
        dyadicClocks (_cl.coeff i) = C i) ∧
      (∀ i : WidePacket (shiftGateCutoff parameter),
        dyadicShifts (_cl.coeff i) = shiftR parameter i.1.n) :=
  ⟨clockOfFigure hpar C hFig hPos hSmall,
   fun i => clockOfFigure_clocks hpar C hFig hPos hSmall i,
   fun i => clockOfFigure_shifts hpar C hFig hPos hSmall i⟩

/-- Specialization: `C` itself a product of a fixed list of powers of
realized variable bases to realized exponents.  The figure hypothesis
is discharged by `figure_prodPowers`; positivity by `prodPowers_pos`. -/
def clockOfProdPowers {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (factors : List ((WidePacket (shiftGateCutoff parameter) → ℕ) ×
      (WidePacket (shiftGateCutoff parameter) → ℕ)))
    (hFig : ∀ p ∈ factors,
      Carry.Figure (descRegime (shiftGateCutoff parameter)) p.1 ∧
        Staff.Realizes (descRegime (shiftGateCutoff parameter)) p.2)
    (hBasePos : ∀ p ∈ factors,
      ∀ i : WidePacket (shiftGateCutoff parameter), 0 < p.1 i)
    (hSmall : ∀ i, Nat.clog 2 (prodPowers factors i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999) :
    Clock (shiftGateCutoff parameter) parameter :=
  clockOfFigure hpar (prodPowers factors)
    (figure_prodPowers factors hFig)
    (fun i => prodPowers_pos factors hBasePos i) hSmall

/-- For a product-of-powers clock, the clock dimension is exactly the
product: `dyadicClocks = ∏ base^exponent`. -/
theorem clockOfProdPowers_clocks {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (factors : List ((WidePacket (shiftGateCutoff parameter) → ℕ) ×
      (WidePacket (shiftGateCutoff parameter) → ℕ)))
    (hFig : ∀ p ∈ factors,
      Carry.Figure (descRegime (shiftGateCutoff parameter)) p.1 ∧
        Staff.Realizes (descRegime (shiftGateCutoff parameter)) p.2)
    (hBasePos : ∀ p ∈ factors,
      ∀ i : WidePacket (shiftGateCutoff parameter), 0 < p.1 i)
    (hSmall : ∀ i, Nat.clog 2 (prodPowers factors i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999)
    (i : WidePacket (shiftGateCutoff parameter)) :
    dyadicClocks ((clockOfProdPowers hpar factors hFig hBasePos hSmall).coeff i)
      = prodPowers factors i :=
  clockOfFigure_clocks hpar _ _ _ _ i

/-- `shiftR_figure` restated for the constructed clocks' shift lengths
(the `shifts` figure field of the associated `Radices`). -/
theorem clockOfFigure_shifts_figure {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999) :
    Carry.Figure (descRegime (shiftGateCutoff parameter))
      (fun i => dyadicShifts
        ((clockOfFigure hpar C hFig hPos hSmall).coeff i)) :=
  powerCoeff_shifts_figure C

/-- The product bound at the gate: for the constructed clock,
`Nat.clog 2 (R * C) ≤ (2 + m)^90000` (the `small` shape), via
`shiftGate_of_wide` at the `shiftGateCutoff` gate. -/
theorem clockOfFigure_small {parameter : ℕ} (hpar : 40000 ≤ parameter)
    (C : WidePacket (shiftGateCutoff parameter) → ℕ)
    (hFig : Carry.Figure (descRegime (shiftGateCutoff parameter)) C)
    (hPos : ∀ i, 0 < C i)
    (hSmall : ∀ i, Nat.clog 2 (C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 89999)
    (i : WidePacket (shiftGateCutoff parameter)) :
    Nat.clog 2 (shiftR parameter i.1.n * C i) ≤
      (2 + interchangeArity parameter i.1.n) ^ 90000 := by
  have hgate : shiftGateCutoff parameter < i.1.n := i.2
  have hR : shiftR parameter i.1.n
      = 2 ^ (6 * Nat.clog 2 (interchangeArity parameter i.1.n)
          * Nat.clog 2 (interchangeArity parameter i.1.n)) := by
    unfold shiftR shiftV clogD arityM
    congr 1
    ring
  rw [hR]
  exact shiftGate_of_wide hgate (hPos i) (hSmall i)

#print axioms powerCoeff_shifts
#print axioms powerCoeff_clocks
#print axioms powerCoeff_stride
#print axioms powerCoeff_shifts_figure
#print axioms figure_prodPowers
#print axioms prodPowers_pos
#print axioms clockOfFigure
#print axioms clockOfFigure_clocks
#print axioms clockOfFigure_shifts
#print axioms clockOfProdPowers
#print axioms clockOfProdPowers_clocks
#print axioms clockOfFigure_shifts_figure
#print axioms clockOfFigure_small

end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
