/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingRatio
import OAI.Computability.IntegerMultiplication.Carry.Wide

/-! Data-dependent cyclic translations of a complete address slot. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- A left rotation controlled by the value of a binary word. -/
def translateSlot (p : Word × List A) : List A :=
  p.2.drop (value p.1) ++ p.2.take (value p.1)

private def unaryTranslation (p : Tally × List A) : List A :=
  (cutLists p).2 ++ (cutLists p).1

private theorem unaryTranslation_easy [Codec A] : Easy (unaryTranslation (A := A)) := by
  have cut := easy_cut (Easy.identity (X := Tally × List A))
  exact easy_append (cut.compose Easy.snd) (cut.compose Easy.fst)

/-- A single fixed command rotates a row by a binary offset up to its
length. Decoding the unary cut count is paid for by the live row. -/
theorem translateSlot_bounded [Codec A] :
    BoundedTask
      (fun p : { p : Word × List A // value p.1 ≤ p.2.length } => size p.val)
      (fun p => size p.val) (fun p => send p.val) (fun p => send (translateSlot p.val)) := by
  let J := { p : Word × List A // value p.1 ≤ p.2.length }
  let cut (p : J) := (tally (value p.val.1), p.val.2)
  have length_le_size (l : List A) : l.length ≤ size l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, size_cons]
      omega
  have offset (p : J) : value p.val.1 ≤ size p.val.2 :=
    p.property.trans (length_le_size p.val.2)
  have input (p : J) : size p.val = size p.val.1 + size p.val.2 + 1 := size_prod ..
  have cutSize (p : J) : size (cut p) ≤ 3 * (size p.val + 1) := by
    change size (tally (value p.val.1), p.val.2) ≤ _
    rw [size_prod]
    change size (tally (value p.val.1)) + size p.val.2 + 1 ≤ _
    rw [size_tally, tally_length, input]
    have := offset p
    omega
  have decode := (OAI.Computability.IntegerMultiplication.Carry.rice.on
    (fun p : J => p.val.1)).left (fun p => send p.val.2)
  have runDecode : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (cut p)) := by
    refine (BoundedTask.of_time decode).bound 1 2 ?_ ?_
    · intro p
      rw [input]
      have := offset p
      omega
    · intro p
      change size p.val + (size p.val.1 + value p.val.1) + 1 ≤ _
      have := offset p
      have := input p
      omega
  have rotate : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send (cut p)) (fun p => send (translateSlot p.val)) := by
    refine ((BoundedTask.of_time (unaryTranslation_easy.on cut)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound 4 7 ?_ ?_
    · change send (p.val.2.drop (tally (value p.val.1)).length ++
        p.val.2.take (tally (value p.val.1)).length) = _
      rw [tally_length]
      rfl
    · intro p
      have := cutSize p
      change size (cut p) + 1 ≤ _
      omega
    · intro p
      have := cutSize p
      change size (cut p) + size (cut p) + 1 ≤ _
      omega
  refine (runDecode.compose rotate).bound 2 1 ?_ ?_
  · intro p
    omega
  · intro p
    simp

/-- Rotation of a complete slot reads source address `j+c` modulo its
length at destination address `j`. -/
theorem translateSlot_address [Inhabited A] {M : ℕ} (records : Fin M → A) (shift : Word)
    (fits : value shift ≤ M) (j : Fin M) :
    (translateSlot (shift, (List.finRange M).map records))[j.val]! =
      records ⟨(j.val + value shift) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by
  let l := (List.finRange M).map records
  let c := value shift
  have len : l.length = M := by simp [l]
  have valid : j.val < (l.drop c ++ l.take c).length := by
    rw [List.length_append, List.length_drop, List.length_take, len, Nat.min_eq_left fits]
    omega
  change (l.drop c ++ l.take c)[j.val]! = _
  rw [getElem!_pos (l.drop c ++ l.take c) j.val valid]
  by_cases first : j.val < M - c
  · have hd : j.val < (l.drop c).length := by simpa [len] using first
    rw [List.getElem_append_left hd, List.getElem_drop]
    have noWrap : j.val + c < M := by omega
    simp only [l, List.getElem_map, List.getElem_finRange]
    apply congrArg records
    apply Fin.ext
    exact (Nat.add_comm _ _).trans (Nat.mod_eq_of_lt noWrap).symm
  · have hd : (l.drop c).length ≤ j.val := by simpa [len] using Nat.le_of_not_gt first
    rw [List.getElem_append_right hd, List.getElem_take]
    have wrap : M ≤ j.val + c := by omega
    have once : j.val + c - M < M := by omega
    have index : j.val - (l.drop c).length = j.val + c - M := by
      rw [List.length_drop, len]
      omega
    simp only [l, List.getElem_map, List.getElem_finRange]
    apply congrArg records
    apply Fin.ext
    exact index.trans ((Nat.mod_eq_sub_mod wrap).trans (Nat.mod_eq_of_lt once)).symm

/-- A rational diagonal followed by a cyclic translation on the same slot. -/
structure AffineSlotSource (A : Type*) where
  diagonal : ScalingRatioSource A
  shift : Word
  shiftFits : value shift ≤ diagonal.numerator.modulus

def AffineSlotSource.encoded (p : AffineSlotSource A) := (p.diagonal.encoded, p.shift)

noncomputable def AffineSlotSource.output (p : AffineSlotSource A) :=
  translateSlot (p.shift, p.diagonal.output)

def AffineSlotSource.volume [Codec A] (p : AffineSlotSource A) : ℕ :=
  p.diagonal.volume + size p.shift

def AffineSlotSource.time [Codec A] (p : AffineSlotSource A) : ℕ :=
  (p.diagonal.numerator.height + p.diagonal.denominatorHeight + 2) * (p.volume + 1)

theorem affineSlot_bounded [Codec A] (seed : A) :
    BoundedTask AffineSlotSource.time AffineSlotSource.volume
      (fun p : AffineSlotSource A => send p.encoded) (fun p => send p.output) := by
  let I := AffineSlotSource A
  let middle (p : I) := (p.diagonal.output, p.shift)
  let shifted (p : I) := (p.shift, p.diagonal.output)
  have diagonal : BoundedTask AffineSlotSource.time AffineSlotSource.volume
      (fun p : I => send p.encoded) (fun p => send (middle p)) := by
    refine (boundedTask_left ((canonicalScalingRatio_bounded seed).on AffineSlotSource.diagonal)
      (fun p => send p.shift)).mono ?_ (fun _ => le_rfl)
    intro p
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have enough (p : I) : p.volume + 1 ≤ p.time :=
    Nat.le_mul_of_pos_left _ (by omega)
  have midSize (p : I) : size (middle p) ≤ p.volume + 1 := by
    have bound := p.diagonal.output_size_le
    change size (p.diagonal.output, p.shift) ≤ p.diagonal.volume + size p.shift + 1
    exact (size_prod ..).le.trans (Nat.add_le_add_right (Nat.add_le_add_right bound _) 1)
  have swappedSize (p : I) : size (shifted p) ≤ p.volume + 1 := by
    change size (p.shift, p.diagonal.output) ≤ _
    have h := midSize p
    change size (p.diagonal.output, p.shift) ≤ _ at h
    simpa only [size_prod, Nat.add_comm (size p.shift)] using h
  have swap : Easy (fun x : List A × Word => (x.2, x.1)) := by fun_prop
  have arrange : BoundedTask AffineSlotSource.time AffineSlotSource.volume
      (fun p : I => send (middle p)) (fun p => send (shifted p)) := by
    exact (BoundedTask.of_time (swap.on middle)).bound 2 3
      (fun p => by have := midSize p; have := enough p; omega)
      (fun p => by
        have := midSize p
        change size (middle p) + size (middle p) + 1 ≤ _
        omega)
  have rotate : BoundedTask AffineSlotSource.time AffineSlotSource.volume
      (fun p : I => send (shifted p)) (fun p => send p.output) := by
    refine (translateSlot_bounded.on (fun p : I => ⟨shifted p, ?_⟩)).bound 2 2 ?_ ?_
    · change value p.shift ≤ p.diagonal.output.length
      rw [ScalingRatioSource.output_length]
      exact p.shiftFits
    · intro p
      have := swappedSize p
      have := enough p
      change size (shifted p) + 1 ≤ _
      omega
    · intro p
      have := swappedSize p
      change size (shifted p) + 1 ≤ _
      omega
  refine ((diagonal.compose arrange).compose rotate).bound 3 1 (fun _ => by omega) ?_
  intro p
  simp

/-- The rotated destination is interpreted in the same power-of-two
slot before applying the rational address equation. -/
theorem AffineSlotSource.output_eq [Inhabited A] (p : AffineSlotSource A)
    (i j : Fin p.diagonal.numerator.modulus)
    (address : p.diagonal.numerator.multiplier * i.val % p.diagonal.numerator.modulus =
      p.diagonal.denominator * (j.val + value p.shift) % p.diagonal.numerator.modulus) :
    p.output[j.val]! = p.diagonal.numerator.records i := by
  let M := p.diagonal.numerator.modulus
  let k : Fin M := ⟨(j.val + value p.shift) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  let input := p.diagonal.numerator.records ∘
    (scaledAddressEquiv p.diagonal.numerator.coprime).symm ∘
    scaledAddressEquiv p.diagonal.denominatorCoprime
  have translated : p.output[j.val]! = input k :=
    translateSlot_address input p.shift p.shiftFits j
  have kAddress : p.diagonal.numerator.multiplier * i.val % M =
      p.diagonal.denominator * k.val % M := by
    change _ = p.diagonal.denominator * ((j.val + value p.shift) % M) % M
    calc
      _ = p.diagonal.denominator * (j.val + value p.shift) % M := address
      _ = _ := by rw [Nat.mul_mod, Nat.mul_mod (a := p.diagonal.denominator)
        (b := (j.val + value p.shift) % M), Nat.mod_mod]
  have lookup : p.diagonal.output[k.val]! = input k := by
    change ((List.finRange M).map input)[k.val]! = input k
    have valid : k.val < ((List.finRange M).map input).length := by simp
    rw [getElem!_pos ((List.finRange M).map input) k.val valid]
    simp only [List.getElem_map, List.getElem_finRange]
    exact congrArg input (Fin.ext rfl)
  rw [translated, ← lookup]
  exact p.diagonal.output_eq i k kAddress

#print axioms affineSlot_bounded
#print axioms AffineSlotSource.output_eq

#print axioms translateSlot_bounded
#print axioms translateSlot_address

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
