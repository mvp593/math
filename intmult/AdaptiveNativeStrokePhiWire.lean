/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePre
import AdaptiveNativeStrokeWeightSpike
import AdaptiveNativeStrokeRingFields

/-! # Coded `StrokePre.phi` (and off-anchor `psi`/`chi`) spike coefficient

Per chapters 03–04 of `intmult-handoff/completion-proof` (reductions mod
`n` after every scalar operation, actual `Pin.prepare`/`delta` code), for
arbitrary `p k n` with `0 < p`, `0 < n` (no hardcoded `m`,`p`; `n` arbitrary
positive, composite included), pin `b`, point `i`, coefficient `c : ZMod n`
and axis `a`:

`StrokePre.phi b i c = b.delta i c = (-2*c) • (weight i.lab - weight b.ref.lab)`,
and (the `ZMod n` form of `StrokeWeightSpike.weight_spike`, whose file
states it for `ZMod (2^f)`)
`weight v (spike a) = if hammingDist (v a.1) a.2 = p then 1 else 0`.

Hence `phi b i c (spike a) = (-2*c) * (ind ownWeight - ind refWeight)` in
`ZMod n`, where `ownWeight = decide (hammingDist (i.lab a.1) a.2 = p)` and
`refWeight = decide (hammingDist (b.ref.lab a.1) a.2 = p)`.

The `Poly` wire `phiWire` on `(tally n, tally c.val, ownWeight, refWeight)`
(composition of the `StrokeRingFields`/`FieldWire` tally leaves
`indGateT`, `subFieldT`, `mulFieldT`, `negFieldT`, `modTally` from
`AdaptiveNativePolyMul`/`NativePrice`) outputs exactly
`tally (phi b i c (spike a)).val`.  Off the anchor `a ≠ b.z` (i.e.
`a ≠ StrokePre.anchor b`), `psi` and `chi` agree with `phi` on `spike a`,
since both only add a multiple of `(spike a) (anchor b) = 0`; so the same
`phiWire` tally is also `tally (psi … (spike a)).val` and
`tally (chi … (spike a)).val`.  No coded-word/joining test is used.

Namespace `AdaptiveTape.StrokeMinor.StrokePhiWireSlim41` (unique suffix).
No downstream imports; no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.StrokePhiWireSlim41

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativePrice
open AdaptiveTape.StrokeMinor.FieldWire
open AdaptiveTape.StrokeMinor.RingFields38
open AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.Interchange

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k n : ℕ} {hp : 0 < p} {r : Key k hp}

/-- Indicator in `ZMod n`. -/
def indZ {n : ℕ} (b : Bool) : ZMod n := if b then 1 else 0

theorem indZ_decide {n : ℕ} (P : Prop) [Decidable P] :
    indZ (n := n) (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [indZ, h]

/-! ## Weight of a spike in an arbitrary commutative ring (here `ZMod n`)

This is the proof of `StrokeWeightSpike.weight_spike`
(namespace `AdaptiveTape.StrokeMinor.WeightSpikeS38`, stated there for
`ZMod (2^f)`), run for a general `[CommRing R]` so it applies at
arbitrary positive `n`. -/

theorem weight_spike_gen {R : Type} [CommRing R] (v : Lbl p k) (a : Axis p k) :
    weight v (AstraPivot.spike a : Outer p k R) =
      if hammingDist (v a.1) a.2 = p then 1 else 0 := by
  have hterm : ∀ i : Fin (2 * p - 1), ∀ u : Word p (2 ^ k),
      (if hammingDist (v i) u = p then (AstraPivot.spike a : Outer p k R) (i, u) else 0) =
        if hammingDist (v i) u = p ∧ (i, u) = a then (1 : R) else 0 := by
    intro i u
    by_cases h1 : hammingDist (v i) u = p <;> by_cases h2 : (i, u) = a <;>
      simp [AstraPivot.spike, h1, h2]
  change (∑ i, ∑ u, if hammingDist (v i) u = p then
      (AstraPivot.spike a : Outer p k R) (i, u) else 0) = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single a.2]
    · simp
    · intro u _ hu
      have hne : (a.1, u) ≠ a := by
        intro h
        apply hu
        exact congrArg Prod.snd h
      simp [hne]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro u _
    have hne : (i, u) ≠ a := by
      intro h
      apply hi
      rw [← congrArg Prod.fst h]
    simp [hne]
  · simp

/-! ## Exact `phi` (and off-anchor `psi`/`chi`) spike coefficients -/

/-- `phi b i c (spike a) = (-2*c) * (ind ownWeight - ind refWeight)`. -/
theorem phi_spike (b : Pin r) (i : Pt r) (c : ZMod n) (a : Axis p k) :
    AdaptiveTape.NativeSite.AstraMint.StrokePre.phi b i c
        (AstraPivot.spike a : Reserve p k n) =
      (-2 * c) * (indZ (decide (hammingDist (i.lab a.1) a.2 = p)) -
        indZ (decide (hammingDist (b.ref.lab a.1) a.2 = p))) := by
  show b.delta i c (AstraPivot.spike a : Reserve p k n) = _
  rw [Pin.delta]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    weight_spike_gen i.lab a, weight_spike_gen b.ref.lab a,
    indZ_decide]

/-- The spike at an off-anchor axis vanishes at the anchor. -/
theorem spike_anchor_of_ne {a : Axis p k} (b : Pin r)
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    (AstraPivot.spike a : Reserve p k n)
        (AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) = 0 := by
  simp [AstraPivot.spike, Ne.symm ha]

/-- Off anchor, `psi` agrees with `phi` on `spike a`. -/
theorem psi_spike_of_ne (b : Pin r) (i : Pt r) (c : ZMod n) {a : Axis p k}
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    AdaptiveTape.NativeSite.AstraMint.StrokePre.psi b i c
        (AstraPivot.spike a : Reserve p k n) =
      AdaptiveTape.NativeSite.AstraMint.StrokePre.phi b i c
        (AstraPivot.spike a : Reserve p k n) := by
  rw [AdaptiveTape.NativeSite.AstraMint.StrokePre.psi_apply,
    spike_anchor_of_ne b ha, mul_zero, add_zero]

/-- Off anchor, `chi` agrees with `phi` on `spike a`. -/
theorem chi_spike_of_ne (b : Pin r) (i : Pt r) (c : ZMod n) {a : Axis p k}
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    AdaptiveTape.NativeSite.AstraMint.StrokePre.chi b i c
        (AstraPivot.spike a : Reserve p k n) =
      AdaptiveTape.NativeSite.AstraMint.StrokePre.phi b i c
        (AstraPivot.spike a : Reserve p k n) := by
  rw [AdaptiveTape.NativeSite.AstraMint.StrokePre.chi_apply,
    psi_spike_of_ne b i c ha, spike_anchor_of_ne b ha, mul_zero, add_zero]

/-! ## The `Poly` tally wire `phiWire` -/

/-- Physical input: `(tally n, tally c.val, ownWeight, refWeight)`. -/
abbrev PhiIn := Tally × Tally × Bool × Bool

/-- Own-weight indicator tally `tally ((indZ own).val)`. -/
def ownIndT (q : PhiIn) : Tally := indGateT (q.1, q.2.2.1)

/-- Reference-weight indicator tally `tally ((indZ ref).val)`. -/
def refIndT (q : PhiIn) : Tally := indGateT (q.1, q.2.2.2)

/-- Difference of the two indicators, `tally ((indZ own - indZ ref).val)`. -/
def diffHT (q : PhiIn) : Tally := subFieldT (q.1, ownIndT q, refIndT q)

/-- Tally of `(2 : ZMod n).val`, as `2 % n` computed from the modulus tally. -/
def twoValT (q : PhiIn) : Tally := modTally (tally 2, q.1)

/-- Tally of `2 * c`. -/
def twoCT (q : PhiIn) : Tally := mulFieldT (q.1, twoValT q, q.2.1)

/-- Tally of `-2 * c`. -/
def negTwoCT (q : PhiIn) : Tally := negFieldT (q.1, twoCT q)

/-- **The phi coefficient wire**: on `(tally n, tally c.val, own, ref)` it
outputs `tally ((-2*c) * (indZ own - indZ ref)).val`. -/
def phiWire (q : PhiIn) : Tally := mulFieldT (q.1, negTwoCT q, diffHT q)

@[fun_prop]
theorem ownIndT_poly : Poly ownIndT := by
  have hprep : Poly (fun q : PhiIn => ((q.1, q.2.2.1) : Tally × Bool)) := by fun_prop
  exact hprep.compose indGateT_poly

@[fun_prop]
theorem refIndT_poly : Poly refIndT := by
  have hprep : Poly (fun q : PhiIn => ((q.1, q.2.2.2) : Tally × Bool)) := by fun_prop
  exact hprep.compose indGateT_poly

@[fun_prop]
theorem diffHT_poly : Poly diffHT := by
  unfold diffHT
  fun_prop

@[fun_prop]
theorem twoValT_poly : Poly twoValT := by
  unfold twoValT
  fun_prop

@[fun_prop]
theorem twoCT_poly : Poly twoCT := by
  unfold twoCT
  fun_prop

@[fun_prop]
theorem negTwoCT_poly : Poly negTwoCT := by
  unfold negTwoCT
  fun_prop

/-- **`phiWire` is `Poly`** on `(tally n, tally c.val, ownWeight, refWeight)`,
uniformly for all (varying) `n`, `c`, booleans. -/
@[fun_prop]
theorem phiWire_poly : Poly phiWire := by
  unfold phiWire
  fun_prop

/-! ## Exact tally semantics of `phiWire` -/

theorem twoValT_tally [NeZero n] (cT : Tally) (own ref : Bool) :
    twoValT (tally n, cT, own, ref) = tally ((2 : ZMod n).val) := by
  unfold twoValT
  rw [modTally_tally]
  congr 1
  symm
  apply val_eq_mod_of_cast_eq (n := n)
  push_cast
  rfl

/-- **Exact `phiWire` value**: for `[NeZero n]` (i.e. every positive `n`),
every `c : ZMod n` and booleans `own ref`,
`phiWire (tally n, tally c.val, own, ref) =
  tally ((-2*c) * (indZ own - indZ ref)).val`. -/
theorem phiWire_tally [NeZero n] (c : ZMod n) (own ref : Bool) :
    phiWire (tally n, tally c.val, own, ref) =
      tally ((-2 * c) * (indZ own - indZ ref)).val := by
  have hown : ownIndT (tally n, tally c.val, own, ref) =
      tally ((indZ (n := n) own).val) := by
    unfold ownIndT indZ
    exact indGateT_tally own
  have href : refIndT (tally n, tally c.val, own, ref) =
      tally ((indZ (n := n) ref).val) := by
    unfold refIndT indZ
    exact indGateT_tally ref
  have hdiff : diffHT (tally n, tally c.val, own, ref) =
      tally ((indZ (n := n) own - indZ (n := n) ref).val) := by
    unfold diffHT
    rw [hown, href]
    exact subFieldT_tally_val_ring _ _
  have htwo : twoCT (tally n, tally c.val, own, ref) =
      tally ((2 * c : ZMod n).val) := by
    unfold twoCT
    rw [twoValT_tally]
    exact mulFieldT_tally_val_ring _ _
  have hneg : negTwoCT (tally n, tally c.val, own, ref) =
      tally ((-2 * c : ZMod n).val) := by
    unfold negTwoCT
    rw [htwo, negFieldT_tally_val_ring]
    congr 1
    ring
  unfold phiWire
  rw [hneg, hdiff, mulFieldT_tally_val_ring]

/-- The output length is the `.val` above, hence `< n`. -/
theorem phiWire_tally_length_lt [NeZero n] (c : ZMod n) (own ref : Bool) :
    (phiWire (tally n, tally c.val, own, ref)).length =
        ((-2 * c) * (indZ own - indZ ref)).val ∧
      (phiWire (tally n, tally c.val, own, ref)).length < n := by
  rw [phiWire_tally, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-! ## Main wire theorems: `phiWire` is the `phi`/`psi`/`chi` spike tally -/

/-- **Main theorem**: for every `0 < n` (arbitrary positive, composite
included), every pin `b`, point `i`, `c : ZMod n` and axis `a`, the `Poly`
wire `phiWire` on `(tally n, tally c.val, ownWeight, refWeight)` — with the
booleans exactly `decide (hammingDist (word, axisword) = p)` for the own
point `i.lab` and the reference `b.ref.lab` at `a` — outputs exactly
`tally (StrokePre.phi b i c (spike a)).val`. -/
theorem phiWire_eq_phi_spike (hn : 0 < n) (b : Pin r) (i : Pt r) (c : ZMod n)
    (a : Axis p k) :
    phiWire (tally n, tally c.val,
        decide (hammingDist (i.lab a.1) a.2 = p),
        decide (hammingDist (b.ref.lab a.1) a.2 = p)) =
      tally (AdaptiveTape.NativeSite.AstraMint.StrokePre.phi b i c
        (AstraPivot.spike a : Reserve p k n)).val := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [phiWire_tally, phi_spike]

/-- Off anchor (`a ≠ b.z`), the same `phiWire` tally is also the `psi`
spike coefficient tally. -/
theorem phiWire_eq_psi_spike_of_ne (hn : 0 < n) (b : Pin r) (i : Pt r)
    (c : ZMod n) {a : Axis p k}
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    phiWire (tally n, tally c.val,
        decide (hammingDist (i.lab a.1) a.2 = p),
        decide (hammingDist (b.ref.lab a.1) a.2 = p)) =
      tally (AdaptiveTape.NativeSite.AstraMint.StrokePre.psi b i c
        (AstraPivot.spike a : Reserve p k n)).val := by
  rw [phiWire_eq_phi_spike hn b i c a, psi_spike_of_ne b i c ha]

/-- Off anchor (`a ≠ b.z`), the same `phiWire` tally is also the `chi`
spike coefficient tally; hence `psi` and `chi` give the same coefficient
off anchor. -/
theorem phiWire_eq_chi_spike_of_ne (hn : 0 < n) (b : Pin r) (i : Pt r)
    (c : ZMod n) {a : Axis p k}
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    phiWire (tally n, tally c.val,
        decide (hammingDist (i.lab a.1) a.2 = p),
        decide (hammingDist (b.ref.lab a.1) a.2 = p)) =
      tally (AdaptiveTape.NativeSite.AstraMint.StrokePre.chi b i c
        (AstraPivot.spike a : Reserve p k n)).val := by
  rw [phiWire_eq_phi_spike hn b i c a, chi_spike_of_ne b i c ha]

/-- Off-anchor agreement as a pure coefficient equality (no wire):
`psi` and `chi` both equal `phi` on `spike a`, hence each other. -/
theorem psi_chi_spike_eq_of_ne (b : Pin r) (i : Pt r) (c : ZMod n) {a : Axis p k}
    (ha : a ≠ AdaptiveTape.NativeSite.AstraMint.StrokePre.anchor b) :
    AdaptiveTape.NativeSite.AstraMint.StrokePre.psi b i c
        (AstraPivot.spike a : Reserve p k n) =
      AdaptiveTape.NativeSite.AstraMint.StrokePre.chi b i c
        (AstraPivot.spike a : Reserve p k n) := by
  rw [psi_spike_of_ne b i c ha, chi_spike_of_ne b i c ha]

#print axioms weight_spike_gen
#print axioms phi_spike
#print axioms psi_spike_of_ne
#print axioms chi_spike_of_ne
#print axioms phiWire_poly
#print axioms phiWire_tally
#print axioms phiWire_eq_phi_spike
#print axioms phiWire_eq_psi_spike_of_ne
#print axioms phiWire_eq_chi_spike_of_ne
#print axioms psi_chi_spike_eq_of_ne

end
end AdaptiveTape.StrokeMinor.StrokePhiWireSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
