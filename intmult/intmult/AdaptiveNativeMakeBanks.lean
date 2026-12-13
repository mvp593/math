/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStageResidue
import AdaptiveNativeStageMint

/-! # Nonempty actual `Repair.Data` banks from four residue functions

For a wide packet `i` and arbitrary `n`, four functions
`x1 x2 x3 x4 : Fin n → ZMod (value (stagePrimeWord parameter i.val.n))`
are placed, via `residueBuffer`, into the four buffer fields
`px cube pz fz` of a genuine `AdaptiveTape.NativeLabelWire.Repair.Data`,
with the actual stage prime/half pair and width `stageMintWidth`
from `stageMint_modulus_half`.  Unlike `stageMintData`, no buffer is
empty when `n > 0` (each has length exactly `n`).  The word-length
obligation `short` is supplied by the explicit hypothesis `hwidth`. -/

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec
open AdaptiveTape.NativeFieldZmod

noncomputable section

/-- The stage-prime modulus is nonzero (in fact prime and `> 2`),
so `residueBuffer` can be formed over `ZMod (value (stagePrimeWord …))`. -/
instance stagePrimeWord_value_neZero (parameter n : ℕ) :
    NeZero (value (AdaptiveNativeStagePrime.stagePrimeWord parameter n)) :=
  ⟨by
    rw [AdaptiveNativeStagePrime.value_stagePrimeWord]
    exact (AdaptiveNativeStagePrime.framePrime_prime_gt_two parameter n).1.pos.ne'⟩

/-- Build a nonempty actual `Repair.Data` whose four banks are the
`residueBuffer`s of `x1 x2 x3 x4`, using the actual stage prime/half
mint (`stageMint_modulus_half`) and the explicit width hypothesis
`hwidth` for the `short` field. -/
def buildBanks {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) :
    Repair.Data where
  p := AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n
  half := AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n
  px := residueBuffer x1
  cube := residueBuffer x2
  pz := residueBuffer x3
  fz := residueBuffer x4
  w := stageMintWidth parameter i.val.n
  prime := (stageMint_modulus_half i hparameter hA).1
  inv := (stageMint_modulus_half i hparameter hA).2.1
  hw := (stageMint_modulus_half i hparameter hA).2.2.1
  hp := (stageMint_modulus_half i hparameter hA).2.2.2.1
  hh := (stageMint_modulus_half i hparameter hA).2.2.2.2.1
  len := ⟨by simp [residueBuffer_length], by simp [residueBuffer_length],
    by simp [residueBuffer_length]⟩
  one := by
    intro b hb r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact residueBuffer_record_length _ hr
  short := by
    intro b hb r hr z hz
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact hwidth _ r hr z hz

/-- Length of the `px` bank: exactly `n` (not an empty placeholder). -/
theorem buildBanks_px_length {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).px.length = n :=
  residueBuffer_length x1

/-- Lengths of the remaining banks: each is exactly `n`. -/
theorem buildBanks_cube_length {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).cube.length = n :=
  residueBuffer_length x2

theorem buildBanks_pz_length {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).pz.length = n :=
  residueBuffer_length x3

theorem buildBanks_fz_length {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).fz.length = n :=
  residueBuffer_length x4

/-- The `px` bank is nonempty whenever `n > 0`: `buildBanks` never
uses an empty-placeholder bank for a positive-length input. -/
theorem buildBanks_px_ne_nil {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) (hn : 0 < n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).px ≠ [] := by
  intro hnil
  have hl := buildBanks_px_length i hparameter hA x1 x2 x3 x4 hwidth
  rw [hnil] at hl
  simp at hl
  omega

/-- `atZ` readback of the `px` bank is exactly `x1`. -/
theorem buildBanks_atZ_px {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) (j : Fin n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).atZ
        (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).px j.val = x1 j :=
  residueBuffer_read x1 j

/-- `atZ` readback of the `cube` bank is exactly `x2`. -/
theorem buildBanks_atZ_cube {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) (j : Fin n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).atZ
        (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).cube j.val = x2 j :=
  residueBuffer_read x2 j

/-- `atZ` readback of the `pz` bank is exactly `x3`. -/
theorem buildBanks_atZ_pz {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) (j : Fin n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).atZ
        (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).pz j.val = x3 j :=
  residueBuffer_read x3 j

/-- `atZ` readback of the `fz` bank is exactly `x4`. -/
theorem buildBanks_atZ_fz {cutoff parameter n : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n)
    (x1 x2 x3 x4 : Fin n →
      ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
    (hwidth : ∀ x : Fin n →
        ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)),
      ∀ r ∈ residueBuffer x, ∀ z ∈ r,
        z.length ≤ stageMintWidth parameter i.val.n) (j : Fin n) :
    (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).atZ
        (buildBanks i hparameter hA x1 x2 x3 x4 hwidth).fz j.val = x4 j :=
  residueBuffer_read x4 j

#print axioms buildBanks_px_length
#print axioms buildBanks_px_ne_nil
#print axioms buildBanks_atZ_px
#print axioms buildBanks_atZ_cube
#print axioms buildBanks_atZ_pz
#print axioms buildBanks_atZ_fz

end

end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
