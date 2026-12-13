/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingForward

/-! One tape command for a rational diagonal coefficient on a power-of-two slot. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- A coefficient with coprime numerator and denominator and admissible
row heights for their two scaling commands. -/
structure ScalingRatioSource (A : Type*) where
  numerator : ScalingSource A
  width : ℕ
  modulus_eq : numerator.modulus = 2 ^ width
  numeratorWidth : 2 * numerator.height ≤ width
  numeratorTight : 2 ^ numerator.height ≤ 2 * numerator.multiplier
  denominator : ℕ
  denominatorHeight : ℕ
  denominatorPositive : 0 < denominator
  denominatorFits : denominator ≤ 2 ^ denominatorHeight
  denominatorCoprime : numerator.modulus.Coprime denominator
  denominatorWidth : 2 * denominatorHeight ≤ width
  denominatorTight : 2 ^ denominatorHeight ≤ 2 * denominator
  denominatorDummy : A

private noncomputable def ScalingRatioSource.inverse (p : ScalingRatioSource A) :
    InverseScalingSource A where
  modulus := p.numerator.modulus
  multiplier := p.denominator
  height := p.denominatorHeight
  positive := p.denominatorPositive
  fits := p.denominatorFits
  coprime := p.denominatorCoprime
  dest := p.numerator.records ∘ (scaledAddressEquiv p.numerator.coprime).symm
  dummy := p.denominatorDummy

private def ScalingRatioSource.inverseHeader (p : ScalingRatioSource A) :
    (Word × Word × Tally) × A :=
  ((phrase (p.numerator.modulus.log2 + 1) p.numerator.modulus,
    phrase (p.denominator.log2 + 1) p.denominator, tally p.denominatorHeight), p.denominatorDummy)

/-- Input for the two passes, with the denominator parameters parked during
the numerator pass. -/
def ScalingRatioSource.encoded (p : ScalingRatioSource A) :=
  (p.numerator.binaryEncoded, p.inverseHeader)

/-- The source at output address j is the product of the denominator
with j followed by the inverse of the numerator permutation. -/
noncomputable def ScalingRatioSource.output (p : ScalingRatioSource A) : List A :=
  (List.finRange p.numerator.modulus).map
    (p.numerator.records ∘ (scaledAddressEquiv p.numerator.coprime).symm ∘
      scaledAddressEquiv p.denominatorCoprime)

/-- Output address `j` reads the unique source address `i` satisfying
the modular equation for the rational diagonal. -/
theorem ScalingRatioSource.output_eq [Inhabited A] (p : ScalingRatioSource A)
    (i j : Fin p.numerator.modulus)
    (address : p.numerator.multiplier * i.val % p.numerator.modulus =
      p.denominator * j.val % p.numerator.modulus) :
    p.output[j.val]! = p.numerator.records i := by
  have eq : scaledAddressEquiv p.numerator.coprime i =
      scaledAddressEquiv p.denominatorCoprime j := Fin.ext address
  have source : (scaledAddressEquiv p.numerator.coprime).symm
      (scaledAddressEquiv p.denominatorCoprime j) = i :=
    (Equiv.symm_apply_eq _).2 eq.symm
  have valid : j.val < p.output.length := by
    simp [ScalingRatioSource.output]
  rw [getElem!_pos p.output j.val valid]
  simp [ScalingRatioSource.output, Function.comp_apply, source]

private def payloadCharge [Codec A] {M : ℕ} (records : Fin M → A) (dummy : A) : ℕ :=
  size ((List.finRange M).map records) + 25 * ((M + 1) * (size dummy + 8))

private theorem payload_size_perm [Codec A] {M : ℕ} (records : Fin M → A)
    (order : Equiv.Perm (Fin M)) :
    size ((List.finRange M).map (records ∘ order)) = size ((List.finRange M).map records) := by
  have perm : ((List.finRange M).map (records ∘ order)).Perm ((List.finRange M).map records) := by
    simpa only [List.ofFn_eq_map] using Equiv.Perm.ofFn_comp_perm order records
  have sizeEq (l r : List A) (h : l.Perm r) : size l = size r := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [size_cons, ih]
    | swap => simp only [size_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact sizeEq _ _ perm

@[simp] theorem ScalingRatioSource.output_length (p : ScalingRatioSource A) :
    p.output.length = p.numerator.modulus := by simp [ScalingRatioSource.output]

theorem ScalingRatioSource.output_size [Codec A] (p : ScalingRatioSource A) :
    size p.output = size ((List.finRange p.numerator.modulus).map p.numerator.records) :=
  payload_size_perm p.numerator.records
    (p.denominatorCoprime |> scaledAddressEquiv |>.trans (scaledAddressEquiv p.numerator.coprime).symm)

/-- Common workspace for the two passes, including the parked denominator header. -/
def ScalingRatioSource.volume [Codec A] (p : ScalingRatioSource A) : ℕ :=
  max (payloadCharge p.numerator.records p.numerator.dummy)
    (8 * payloadCharge p.numerator.records p.denominatorDummy) + size p.inverseHeader

def ScalingRatioSource.time [Codec A] (p : ScalingRatioSource A) : ℕ :=
  (p.numerator.height + p.denominatorHeight + 2) * (p.volume + 1)

theorem ScalingRatioSource.output_size_le [Codec A] (p : ScalingRatioSource A) :
    size p.output ≤ p.volume := by
  rw [p.output_size]
  exact (Nat.le_add_right _ _).trans
    ((Nat.le_max_left _ _).trans (Nat.le_add_right _ _))

/-- A single bounded tape command implements the diagonal action of the
numerator divided by the denominator, using record-sized workspace. -/
theorem canonicalScalingRatio_bounded [Codec A] (seed : A) :
    BoundedTask ScalingRatioSource.time ScalingRatioSource.volume
      (fun p : ScalingRatioSource A => send p.encoded) (fun p => send p.output) := by
  let J := ScalingRatioSource A
  let forwardData (p : J) := (List.finRange p.numerator.modulus).map p.inverse.dest
  let middle (p : J) := (forwardData p, p.inverseHeader)
  let charge1 (p : J) := payloadCharge p.numerator.records p.numerator.dummy
  let charge2 (p : J) := 8 * payloadCharge p.inverse.dest p.denominatorDummy
  have same (p : J) :
      payloadCharge p.inverse.dest p.denominatorDummy =
        payloadCharge p.numerator.records p.denominatorDummy := by
    exact congrArg (fun n => n + 25 * ((p.numerator.modulus + 1) *
      (size p.denominatorDummy + 8)))
      (payload_size_perm p.numerator.records (scaledAddressEquiv p.numerator.coprime).symm)
  have room1 (p : J) : charge1 p + size p.inverseHeader ≤ p.volume :=
    Nat.add_le_add_right (Nat.le_max_left _ _) _
  have room2 (p : J) : charge2 p + size p.inverseHeader ≤ p.volume := by
    dsimp only [charge2, ScalingRatioSource.volume]
    rw [same]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _
  have clock1 (p : J) : (p.numerator.height + 1) * (charge1 p + 1) ≤ p.time := by
    exact Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (room1 p)) 1)
  have clock2 (p : J) : (p.denominatorHeight + 1) * (charge2 p + 1) ≤ p.time := by
    exact Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (room2 p)) 1)
  have first := (canonicalScaling_slot_payload_bounded seed).on (fun p : J =>
    ⟨(p.numerator, p.width), ⟨p.modulus_eq, p.numeratorWidth⟩, p.numeratorTight⟩)
  have second := (canonicalInverseScaling_slot_payload_bounded (A := A)).on (fun p : J =>
    ⟨(p.inverse, p.width), ⟨p.modulus_eq, p.denominatorWidth⟩, p.denominatorTight⟩)
  have runFirst : BoundedTask ScalingRatioSource.time ScalingRatioSource.volume
      (fun p : J => send p.encoded) (fun p => send (middle p)) :=
    (boundedTask_left first (fun p => send p.inverseHeader)).mono clock1 room1
  have runSecond : BoundedTask ScalingRatioSource.time ScalingRatioSource.volume
      (fun p : J => send p.inverse.toInversePaddingSource.binaryEncoded) (fun p => send p.output) :=
    second.mono clock2 (fun p => (Nat.le_add_right _ _).trans (room2 p))
  have arrange : Easy (fun x : List A × (Word × Word × Tally) × A =>
      (x.2.1, x.2.2, x.1)) := by fun_prop
  have middleSize (p : J) : size (middle p) ≤ p.volume + 1 := by
    have room := room2 p
    have width : size (forwardData p) ≤ charge2 p := by
      change size (forwardData p) ≤ 8 * (size (forwardData p) + _)
      omega
    change size (forwardData p, p.inverseHeader) ≤ _
    rw [size_prod]
    change size (forwardData p) + size p.inverseHeader + 1 ≤ _
    omega
  have reorder : BoundedTask ScalingRatioSource.time ScalingRatioSource.volume
      (fun p : J => send (middle p))
      (fun p => send p.inverse.toInversePaddingSource.binaryEncoded) := by
    exact ((BoundedTask.of_time (arrange.on middle)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).bound 2 3
      (fun p => by
        have h := middleSize p
        have t : p.volume + 1 ≤ p.time := Nat.le_mul_of_pos_left _ (by omega)
        change size (middle p) + 1 ≤ _
        omega)
      (fun p => by
        have h := middleSize p
        change size (middle p) + size (middle p) + 1 ≤ _
        omega)
  refine ((runFirst.compose reorder).compose runSecond).bound 3 1 ?_ ?_
  · intro p
    omega
  · intro p
    simp

#print axioms canonicalScalingRatio_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
