/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketSlice
import OAI.Computability.NearSquareRoot.InterchangeOuterReserves

/-! The main-slot permutation in the original binary digit coordinates. -/

namespace OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows

open IntegerMultiplication Code Strip Strip.Dims Adic Loom InterchangeROMBinary
open AdaptivePacketSlice

noncomputable section

private abbrev flattenSlots (f n : ℕ) := Packed.wound 2 f (line 2 f) (Adopt.same _) n

private theorem flatten_digit {n f : ℕ} (slots : Fin n → Block 2 f) (i : Fin n)
    (j : ℕ) (inside : j < f) :
    (Adic.most ((flattenSlots f n).cast slots))[i.val*f+j]? = (Adic.most (slots i))[j]? := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Packed.weave_step, List.getElem?_append, inside] <;> rfl
    · have low : ¬ (k.val+1)*f+j < f := by rw [Nat.add_mul,Nat.one_mul]; omega
      have offset : (k.val+1)*f+j-f = k.val*f+j := by rw [Nat.add_mul,Nat.one_mul]; omega
      simp only [Packed.weave_step, Adopt.same, Equiv.refl_apply, List.getElem?_append,
        Adic.length, Fin.val_succ, low, if_false, offset]
      exact ih (fun l : Fin n => slots l.succ) k

private theorem digit_mask {a m f : ℕ}
    (u v : OuterReserves.Slots a m → Block 2 f) (j : ℕ) :
    let out := fun i => if i ∈ Set.range (OuterReserves.main a m) then v i else u i
    (Adic.most ((flattenSlots f _).cast out))[j]? =
      if decide (a*f ≤ j ∧ j < (a+m)*f) then
        (Adic.most ((flattenSlots f _).cast v))[j]? else (Adic.most ((flattenSlots f _).cast u))[j]? := by
  classical
  intro out
  by_cases valid : j < (a+m+a)*f
  · have positive : 0 < f := Nat.pos_of_ne_zero (by intro hf; simp [hf] at valid)
    let i : OuterReserves.Slots a m := ⟨j/f, (Nat.div_lt_iff_lt_mul positive).mpr valid⟩
    have offset : i.val*f+j%f = j := by simpa [i,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div j f
    have within := Nat.mod_lt j positive
    have atDigit (w : OuterReserves.Slots a m → Block 2 f) :
        (Adic.most ((flattenSlots f _).cast w))[j]? = (Adic.most (w i))[j%f]? :=
      (congrArg (fun k => (Adic.most ((flattenSlots f _).cast w))[k]?) offset).symm.trans
        (flatten_digit w i (j%f) within)
    have main : i ∈ Set.range (OuterReserves.main a m) ↔ a*f ≤ j ∧ j < (a+m)*f := by
      rw [OuterReserves.mem_main]
      change a ≤ j/f ∧ j/f < a+m ↔ _
      rw [Nat.le_div_iff_mul_le positive,Nat.div_lt_iff_lt_mul positive]
    rw [atDigit out, atDigit v, atDigit u]
    by_cases hit : a*f ≤ j ∧ j < (a+m)*f
    · have chosen : out i = v i := if_pos (main.mpr hit)
      simp [chosen,hit]
    · have unchanged : out i = u i := if_neg (fun hi => hit (main.mp hi))
      simp [unchanged,hit]
  · have noneAt (w : OuterReserves.Slots a m → Block 2 f) :
        (Adic.most ((flattenSlots f _).cast w))[j]? = none :=
      List.getElem?_eq_none (by simpa only [Adic.length] using Nat.le_of_not_gt valid)
    rw [noneAt out,noneAt v,noneAt u]
    split <;> rfl

private def slotLine {f n w : ℕ} (width : n*f = w) :
    Adopt (threads (line 2 f) (Equiv.refl (Fin n))) (line 2 w) :=
  ((pullback (line 2 f) (Equiv.refl (Fin n))).thenDo (flattenSlots f n)).thenDo
    (Packed.castN 2 _ _ width)

private theorem slotLine_most {f n w : ℕ} (width : n*f = w) (x : Fin n → Block 2 f) :
    Adic.most ((slotLine width).cast x) = Adic.most ((flattenSlots f n).cast x) := by
  rw [slotLine]
  change Adic.most ((Packed.castN 2 _ _ width).cast ((flattenSlots f n).cast x)) = _
  exact Packed.castN_most _ width

/-- View the active words as ordered slots while retaining the physical
row order of the binary packet. -/
def slotRows (p : Packet) (a m f : ℕ) (width : (a+m+a)*f = p.n) :
    Adopt (arrays (Equiv.refl (OuterReserves.Slots a m)) (line 2 f) p.P p.G p.B) p.rows :=
  let lanes := slotLine width
  (Adopt.same _).split (lanes.split ((Adopt.same _).split (lanes.split (Adopt.same _))))

/-- Interpret the pinned main-slot permutation on a binary packet. -/
def mainRead (p : Packet) (a m f : ℕ) (width : (a+m+a)*f = p.n) :
    PacketAddress p → PacketAddress p :=
  let view := (slotRows p a m f width).cast
  view ∘ InterchangeSpectralFibre.swapMain (OuterReserves.main a m) ∘ view.symm

/-- The grouped result, after unbanking into slot order, has the exact
serialized reply of the corresponding binary packet. -/
theorem mainRead_stripe (p : Packet) (a m f : ℕ) (width : (a+m+a)*f = p.n)
    (value : PacketAddress p → Tree) :
    stripe (arrays (Equiv.refl (OuterReserves.Slots a m)) (line 2 f) p.P p.G p.B)
      (value ∘ (slotRows p a m f width).cast ∘
        InterchangeSpectralFibre.swapMain (OuterReserves.main a m)) =
    stripe p.rows (value ∘ mainRead p a m f width) := by
  rw [(slotRows p a m f width).packet]
  apply congrArg (stripe _)
  funext z
  simp only [Function.comp_apply,mainRead,Equiv.symm_apply_apply]

theorem mainRead_address (p : Packet) (a m f : ℕ) (width : (a+m+a)*f = p.n)
    (key : PacketAddress p) :
    AddressSwap (p := p) (q := p) (fun j => decide (a*f ≤ j ∧ j < (a+m)*f))
      key (mainRead p a m f width key) := by
  classical
  obtain ⟨⟨front,u,gap,v,tail⟩,rfl⟩ := (slotRows p a m f width).cast.surjective key
  simp only [mainRead,Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨HEq.rfl,HEq.rfl,HEq.rfl,?_,?_⟩
  · intro j
    change (Adic.most ((slotLine width).cast
      (fun i => if i ∈ Set.range (OuterReserves.main a m) then v i else u i)))[j]? =
      if decide (a*f ≤ j ∧ j < (a+m)*f) then (Adic.most ((slotLine width).cast v))[j]?
        else (Adic.most ((slotLine width).cast u))[j]?
    simp only [slotLine_most]
    exact digit_mask u v j
  · intro j
    change (Adic.most ((slotLine width).cast
      (fun i => if i ∈ Set.range (OuterReserves.main a m) then u i else v i)))[j]? =
      if decide (a*f ≤ j ∧ j < (a+m)*f) then (Adic.most ((slotLine width).cast u))[j]?
        else (Adic.most ((slotLine width).cast v))[j]?
    simp only [slotLine_most]
    exact digit_mask v u j

#print axioms mainRead_address
#print axioms mainRead_stripe

end

end OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
