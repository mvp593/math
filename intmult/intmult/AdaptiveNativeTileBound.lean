/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDigitTile
import AdaptiveNativeTileSizes

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace AdaptiveTape.NativeTileBound

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeTileSizes
open AdaptiveTape.NativeDigitTile

/-- One source tile (exact length `b`, every block exact length `S`)
satisfying `TileBound` maps to a tile satisfying `TileBound`. -/
theorem tileBound_tile {b S k w : ℕ} {h1 h2 : Fin b}
    {t : List (List (List Word))}
    (htlen : t.length = b) (hblk : ∀ d ∈ t, d.length = S)
    (ht : TileBound b S k w t) :
    TileBound b S k w
      (tile ((tally h1.val, tally h2.val), t)) := by
  have hSblk : ∀ i (hi : i < b),
      (t[i]'(by rw [htlen]; exact hi)).length = S := by
    intro i hi
    exact hblk _ (List.getElem_mem (by rw [htlen]; exact hi))
  have h1b : h1.val < b := h1.isLt
  have h2b : h2.val < b := h2.isLt
  have htlen_out :
      (tile ((tally h1.val, tally h2.val), t)).length = b :=
    tile_length (h1 := h1.val) (h2 := h2.val) (src := t) htlen h2b
  refine ⟨by rw [htlen_out], ?_⟩
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hib : i < b := by rwa [htlen_out] at hi
  have hget := List.getElem?_eq_getElem
    (l := tile ((tally h1.val, tally h2.val), t)) hi
  by_cases hchoose : i = h2.val
  · subst hchoose
    rw [tile_getElem?_chosen (h1 := h1.val) (h2 := h2.val) (src := t)
      htlen hSblk h1b h2b] at hget
    have h1' : h1.val < t.length := by rw [htlen]; exact h1b
    rw [List.getElem?_eq_getElem h1'] at hget
    have heq : (tile ((tally h1.val, tally h2.val), t))[h2.val]'hi = t[h1.val]'h1' :=
      Option.some.inj hget.symm
    rw [heq]
    have hmem : t[h1.val]'h1' ∈ t := List.getElem_mem h1'
    have hdig := ht.2 _ hmem
    exact ⟨le_of_eq (hblk _ hmem), hdig.2⟩
  · rw [tile_getElem?_other (h1 := h1.val) (h2 := h2.val) (src := t)
      htlen hSblk i hib h2b hchoose] at hget
    have heq : (tile ((tally h1.val, tally h2.val), t))[i]'hi
        = List.replicate S [] := Option.some.inj hget.symm
    rw [heq]
    have hSpos_ne : S ≠ 0 ∨ True := Or.inr trivial
    refine ⟨by simp, fun r hr => ?_⟩
    by_cases hS0 : S = 0
    · subst hS0; simp at hr
    · have hr0 : r = [] := (List.mem_replicate.mp hr).2
      subst hr0
      exact ⟨Nat.zero_le _, fun wd hwd => False.elim (List.not_mem_nil hwd)⟩

/-- **Mapped bank preserves bounds, records, and the size budget.**
For `h1 h2 : Fin b`, `S > 0`, a bank `tiles` with `BankBound P b S k w`,
every tile of exact length `b`, and every block of exact length `S`:
the mapped bank `tiles.map (fun t => tile ((tally h1, tally h2), t))`
satisfies `BankBound P b S k w`; every record in its flattened form
satisfies `RecordBound k w`; and
`size tiles + (tiles.length + 1) * size (tally h1.val, tally h2.val) + 1
 ≤ 50 * (P * b * S + 1) * (b + k + w + 2)^2`. -/
theorem tile_bankBound_and_budget {P b S k w : ℕ} {h1 h2 : Fin b}
    {tiles : List (List (List (List Word)))}
    (hS : 0 < S) (hbank : BankBound P b S k w tiles)
    (hlen : ∀ t ∈ tiles, t.length = b)
    (hblk : ∀ t ∈ tiles, ∀ d ∈ t, d.length = S) :
    BankBound P b S k w
        (tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))) ∧
      (∀ r ∈ ((tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten.flatten), RecordBound k w r) ∧
      size tiles + (tiles.length + 1) * size (tally h1.val, tally h2.val) + 1
        ≤ 50 * (P * b * S + 1) * (b + k + w + 2) ^ 2 := by
  have hb : 0 < b := by have := h2.isLt; omega
  have hbank' : BankBound P b S k w
      (tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))) := by
    refine ⟨by rw [List.length_map]; exact hbank.1, ?_⟩
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact tileBound_tile (hlen t ht) (hblk t ht) (hbank.2 t ht)
  refine ⟨hbank', fun r hr => recordBound_of_mem_flatten_flatten hbank' hr, ?_⟩
  -- Size budget.
  set A := P * b * S + 1 with hA
  set Q := (b + k + w + 2) ^ 2 with hQdef
  have hQ1 : (k + w + 2) ^ 2 ≤ Q := by
    apply Nat.pow_le_pow_left
    omega
  have hsize_tiles : size tiles ≤ 20 * A * Q := by
    calc size tiles ≤ 20 * (P * b * S + 1) * (k + w + 2) ^ 2 :=
          bank_size_le hb hS hbank
      _ ≤ 20 * A * Q := by
          exact Nat.mul_le_mul le_rfl hQ1
  have hpair : size (tally h1.val, tally h2.val) ≤ 4 * b :=
    distributing_pair_size_le h1.isLt h2.isLt
  have htail : (tiles.length + 1) * size (tally h1.val, tally h2.val) + 1
      ≤ 30 * A * Q := by
    have hstep1 : (tiles.length + 1) * size (tally h1.val, tally h2.val)
        ≤ (P + 1) * (4 * b) :=
      Nat.mul_le_mul (Nat.add_le_add_right hbank.1 1) hpair
    have hPbS : P * b ≤ P * b * S := by
      calc P * b = (P * b) * 1 := (mul_one _).symm
        _ ≤ (P * b) * S :=
            Nat.mul_le_mul_left _ (by omega : 1 ≤ S)
    have hmid : (P + 1) * (4 * b) + 1 ≤ 5 * A * b := by
      have hexp : (P + 1) * (4 * b) = 4 * (P * b) + 4 * b := by ring
      rw [hexp]
      have hA' : A = P * b * S + 1 := rfl
      rw [hA']
      have hmulb : (P * b) * b ≤ (P * b * S) * b := by
        exact Nat.mul_le_mul_right b hPbS
      have hmb : P * b ≤ (P * b) * b := by
        calc P * b = (P * b) * 1 := (mul_one _).symm
          _ ≤ (P * b) * b := Nat.mul_le_mul_left _ hb
      have hexp2 : 5 * (P * b * S + 1) * b = 5 * ((P * b * S) * b) + 5 * b := by ring
      rw [hexp2]
      omega
    have hbQ : b ≤ Q := by
      have hx : b + k + w + 2 ≤ (b + k + w + 2) ^ 2 := by
        calc b + k + w + 2 = (b + k + w + 2) * 1 := (mul_one _).symm
          _ ≤ (b + k + w + 2) * (b + k + w + 2) := by
              apply Nat.mul_le_mul_left; omega
          _ = (b + k + w + 2) ^ 2 := by ring
      exact le_trans (by omega) hx
    calc (tiles.length + 1) * size (tally h1.val, tally h2.val) + 1
        ≤ (P + 1) * (4 * b) + 1 := Nat.add_le_add_right hstep1 1
      _ ≤ 5 * A * b := hmid
      _ ≤ 5 * A * Q :=
          Nat.mul_le_mul_left _ hbQ
      _ ≤ 30 * A * Q := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          omega
  calc size tiles + (tiles.length + 1) * size (tally h1.val, tally h2.val) + 1
      = size tiles + ((tiles.length + 1) * size (tally h1.val, tally h2.val) + 1) := by ring
    _ ≤ 20 * A * Q + 30 * A * Q := Nat.add_le_add hsize_tiles htail
    _ = 50 * (P * b * S + 1) * (b + k + w + 2) ^ 2 := by ring

#print axioms tileBound_tile
#print axioms tile_bankBound_and_budget

end AdaptiveTape.NativeTileBound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
