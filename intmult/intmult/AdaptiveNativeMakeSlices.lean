/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairSpectrum

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

/-- Spectral model for manufacturing slices of a `Repair.Data` packet.

Here `P` is a linear predictor operator on lifted packets
`Fin bs.length → K`, and `T j` is a faithful family of linear spectral
readouts indexed by `j : A`.  Each readout index carries a
`Repair.Data.Slice K R` whose frequency multiplier is `pred`, whose sign is
`sign`, and whose packed vectors are `x`, `z`, `fz`.  The model says that
`T j` intertwines `P` with pointwise multiplication by `pred`, that the
base vectors `x`, `z`, `fz` read out as the slice vectors, and that the
lifted banks of `a` are exactly `P x`, `P (P (P x))`, `P z` and `fz`.
All names are fully qualified where a shorter name exists in this
namespace, to avoid capture. -/
structure SpectralModel {K : Type} [Field K] {R : ℕ} {A : Type}
    (a : AdaptiveTape.NativeLabelWire.Repair.Data) (bs : List Bool)
    (ι : ZMod (OAI.Computability.IntegerMultiplication.Bits.value a.p) →+* K) where
  /-- Linear predictor operator on lifted packets. -/
  P : (Fin bs.length → K) →ₗ[K] (Fin bs.length → K)
  /-- Faithful family of spectral readouts. -/
  T : A → (Fin bs.length → K) →ₗ[K] (Fin R → K)
  faithful : ∀ u v : Fin bs.length → K, (∀ j, T j u = T j v) → u = v
  /-- The slice observable at each readout index. -/
  slice : A → AdaptiveTape.NativeLabelWire.Repair.Data.Slice K R
  /-- Spectral base vector, predictor-weighted bank source. -/
  x : Fin bs.length → K
  /-- Spectral correction vector. -/
  z : Fin bs.length → K
  /-- Spectral return vector. -/
  fz : Fin bs.length → K
  hP : ∀ (j : A) (y : Fin bs.length → K) (i : Fin R),
      T j (P y) i = (slice j).pred i * T j y i
  hx : ∀ j : A, T j x = (slice j).x
  hz : ∀ j : A, T j z = (slice j).z
  hfzs : ∀ j : A, T j fz = (slice j).fz
  hpx : a.lifted bs ι a.px = P x
  hcube : a.lifted bs ι a.cube = P (P (P x))
  hpz : a.lifted bs ι a.pz = P z
  hfz : a.lifted bs ι a.fz = fz
  htarget : ∀ (j : A) (i : Fin R),
      T j (a.target bs ι) i = (slice j).sign * (slice j).x i
  hlen : a.px.length = bs.length
  hinj : Function.Injective ι

variable {K : Type} [Field K] {R : ℕ} {A : Type}
  {a : AdaptiveTape.NativeLabelWire.Repair.Data} {bs : List Bool}
  {ι : ZMod (OAI.Computability.IntegerMultiplication.Bits.value a.p) →+* K}

/-- A spectral model manufactures the slice equations required by
`Repair.Data.represents_of_slices`, hence `a.Represents bs`.

The predictor identity `T (P y) = pred * T y` is iterated three times for
the cube bank; the base, correction and return banks read out through
`hx`, `hz` and `hfzs`; the target reads out as `sign * slice.x`. -/
theorem SpectralModel.represents (m : SpectralModel a bs ι (A := A) (R := R)) :
    a.Represents bs := by
  refine AdaptiveTape.NativeLabelWire.Repair.Data.represents_of_slices
    a bs ι m.hinj m.hlen m.T m.faithful m.slice ?_ ?_ ?_ ?_ ?_
  · intro j i
    rw [m.hpx, m.hP j m.x i, m.hx j]
  · intro j i
    rw [m.hcube, m.hP j (m.P (m.P m.x)) i, m.hP j (m.P m.x) i, m.hP j m.x i, m.hx j]
    ring
  · intro j i
    rw [m.hpz, m.hP j m.z i, m.hz j]
  · intro j i
    rw [m.hfz, m.hfzs j]
  · intro j i
    exact m.htarget j i

#print axioms SpectralModel.represents

end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
