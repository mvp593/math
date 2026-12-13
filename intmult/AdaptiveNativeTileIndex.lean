/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeDigitTile
import AdaptiveNativeDigitOrdinal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Indexing the aligned tile bank

For `tiles : List (List Block)` of length `P`, every tile of length `b`
and every block of length `S`, and `h1 h2 : Fin b`, put

`aligned := (tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten.flatten`

(`tile` is `AdaptiveTape.NativeDigitTile.tile`, `idx` is
`AdaptiveNativeDigitOrdinal.idx`).  Then `aligned` and the original bank
`tiles.flatten.flatten` both have length `P*b*S`, and at the flat ordinal
`idx pr h r` the aligned bank reads back the source word at `(pr, h1, r)`
when `h = h2`, and `[]` otherwise: the aligned tile places `src[h1]` in
block `h2` of each prefix tile and zero blocks elsewhere, keeping every
`r` fixed (N1 gate, chapter 03).
-/

namespace AdaptiveNativeTileIndex

open AdaptiveTape.NativeDigitTile
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

/-- Sum of a constant-valued map over a list. -/
theorem sum_map_const {α : Type*} {f : α → ℕ} {c : ℕ} :
    ∀ {L : List α}, (∀ x ∈ L, f x = c) → (L.map f).sum = L.length * c := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
      intro h
      rw [List.map_cons, List.sum_cons, h x (List.mem_cons_self),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.length_cons]
      ring

/-- A tile of `S`-blocks flattens to `length * S` records. -/
theorem flatten_block_length {S : ℕ} {t : List Block}
    (h : ∀ blk ∈ t, blk.length = S) : t.flatten.length = t.length * S := by
  rw [List.length_flatten]
  exact sum_map_const h

/-- One tile flattened: record `(j, r)` sits at `j*S + r`. -/
theorem flatten_getElem? {S : ℕ} :
    ∀ {t : List Block}, (∀ blk ∈ t, blk.length = S) →
      ∀ (j : Fin t.length) (r : Fin S),
        t.flatten[j.val * S + r.val]?
          = (t[j.val]?).bind (fun blk => blk[r.val]?) := by
  intro t
  induction t with
  | nil =>
      intro _ j _
      exact absurd j.isLt (by simp)
  | cons blk t ih =>
      intro h j r
      have hhead : blk.length = S := h blk (List.mem_cons_self)
      have htail : ∀ b ∈ t, b.length = S :=
        fun b hb => h b (List.mem_cons_of_mem blk hb)
      obtain ⟨k, hk⟩ := j
      cases k with
      | zero =>
          have hidx : (0 * S + r.val) < blk.length := by
            rw [hhead]; simp [r.isLt]
          show ((blk :: t).flatten)[0 * S + r.val]? = _
          rw [List.flatten_cons, List.getElem?_append_left hidx]
          simp
      | succ k =>
          have hk' : k < t.length := by
            have := hk
            simp only [List.length_cons] at this
            omega
          have hidx : ((k + 1) * S + r.val) = S + (k * S + r.val) := by ring
          show ((blk :: t).flatten)[(k + 1) * S + r.val]? = _
          rw [List.flatten_cons, hidx,
            List.getElem?_append_right (by rw [hhead]; exact Nat.le_add_right _ _)]
          have hsub : S + (k * S + r.val) - blk.length = k * S + r.val := by
            rw [hhead]; exact Nat.add_sub_cancel_left _ _
          rw [hsub, ih htail ⟨k, hk'⟩ r]
          simp

/-- Two levels of flattening: `(pr, j, r)` sits at `(pr*b + j)*S + r`. -/
theorem flatten2_getElem? {b S : ℕ} :
    ∀ {L : List (List Block)}, (∀ t ∈ L, t.length = b) →
      (∀ blk ∈ L.flatten, blk.length = S) →
      ∀ (pr : Fin L.length) (j : Fin b) (r : Fin S),
        L.flatten.flatten[(pr.val * b + j.val) * S + r.val]?
          = (L[pr.val]?).bind (fun t => (t[j.val]?).bind (fun blk => blk[r.val]?)) := by
  intro L
  induction L with
  | nil =>
      intro _ _ pr _ _
      exact absurd pr.isLt (by simp)
  | cons t L ih =>
      intro htile hblk pr j r
      have hthead : t.length = b := htile t (List.mem_cons_self)
      have hheadblk : ∀ blk ∈ t, blk.length = S := fun blk hb =>
        hblk blk (List.mem_flatten.mpr ⟨t, List.mem_cons_self, hb⟩)
      have htflat : t.flatten.length = b * S := by
        rw [flatten_block_length hheadblk, hthead]
      have htailtile : ∀ t' ∈ L, t'.length = b :=
        fun t' ht' => htile t' (List.mem_cons_of_mem t ht')
      have htailblk : ∀ blk ∈ L.flatten, blk.length = S := by
        intro blk hb
        obtain ⟨l, hl, hb⟩ := List.mem_flatten.mp hb
        exact hblk blk (List.mem_flatten.mpr ⟨l, List.mem_cons_of_mem t hl, hb⟩)
      obtain ⟨k, hk⟩ := pr
      cases k with
      | zero =>
          have hlt : (0 * b + j.val) * S + r.val < t.flatten.length := by
            rw [htflat]
            calc (0 * b + j.val) * S + r.val = j.val * S + r.val := by ring
              _ < j.val * S + S := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 1) * S := by ring
              _ ≤ b * S := by
                  gcongr
                  exact Nat.succ_le_of_lt j.isLt
          show ((t :: L).flatten.flatten)[(0 * b + j.val) * S + r.val]? = _
          rw [List.flatten_cons, List.flatten_append,
            List.getElem?_append_left hlt]
          have hidx : (0 * b + j.val) * S + r.val = j.val * S + r.val := by ring
          have hjlt : j.val < t.length := by rw [hthead]; exact j.isLt
          rw [hidx, flatten_getElem? hheadblk ⟨j.val, hjlt⟩ r]
          simp [hthead]
      | succ k =>
          have hk' : k < L.length := by
            have := hk
            simp only [List.length_cons] at this
            omega
          have hidx : ((k + 1) * b + j.val) * S + r.val
              = b * S + ((k * b + j.val) * S + r.val) := by ring
          show ((t :: L).flatten.flatten)[((k + 1) * b + j.val) * S + r.val]? = _
          rw [List.flatten_cons, List.flatten_append, hidx,
            List.getElem?_append_right (by rw [htflat]; exact Nat.le_add_right _ _)]
          have hsub : b * S + ((k * b + j.val) * S + r.val) - t.flatten.length
              = (k * b + j.val) * S + r.val := by
            rw [htflat]; exact Nat.add_sub_cancel_left _ _
          rw [hsub, ih htailtile htailblk ⟨k, hk'⟩ j r]
          simp

variable {P b S : ℕ} {tiles : List (List Block)}

/-- The original bank `tiles.flatten.flatten` has length `P*b*S`. -/
theorem flatten_length (hlen : tiles.length = P)
    (htile : ∀ t ∈ tiles, t.length = b)
    (hblk : ∀ blk ∈ tiles.flatten, blk.length = S) :
    tiles.flatten.flatten.length = P * b * S := by
  induction tiles generalizing P with
  | nil =>
      simp at hlen
      subst hlen
      simp
  | cons t rest ih =>
      simp only [List.length_cons] at hlen
      obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
      have hlen' : rest.length = P' := by simp at hlen ⊢; omega
      have ht : t ∈ t :: rest := List.mem_cons_self
      have h1 : t.flatten.length = b * S := by
        rw [flatten_block_length (fun blk hb =>
          hblk blk (List.mem_flatten.mpr ⟨t, ht, hb⟩)), htile t ht]
      have htail : rest.flatten.flatten.length = P' * b * S :=
        ih hlen' (fun t' ht' => htile t' (List.mem_cons_of_mem t ht'))
          (by
            intro blk hb
            obtain ⟨l, hl, hb⟩ := List.mem_flatten.mp hb
            exact hblk blk (List.mem_flatten.mpr ⟨l, List.mem_cons_of_mem t hl, hb⟩))
      rw [List.flatten_cons, List.flatten_append, List.length_append, h1, htail]
      ring

/-- Block lengths inside one named tile. -/
theorem tile_S (htile : ∀ t ∈ tiles, t.length = b)
    (hblk : ∀ blk ∈ tiles.flatten, blk.length = S) {t : List Block} (ht : t ∈ tiles) :
    ∀ i (hi : i < b), (t[i]'(by rw [htile t ht]; exact hi)).length = S := by
  intro i hi
  have hi' : i < t.length := by rw [htile t ht]; exact hi
  exact hblk _ (List.mem_flatten.mpr ⟨t, ht, List.getElem_mem hi'⟩)

/-- The aligned bank has length `P*b*S`. -/
theorem aligned_length (hlen : tiles.length = P)
    (htile : ∀ t ∈ tiles, t.length = b)
    (hblk : ∀ blk ∈ tiles.flatten, blk.length = S)
    (h1 h2 : Fin b) :
    ((tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten.flatten).length
      = P * b * S := by
  have htile' : ∀ t' ∈ tiles.map (fun t => tile ((tally h1.val, tally h2.val), t)),
      t'.length = b := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    exact tile_length (htile t ht) h2.isLt
  have hblk' : ∀ blk ∈ (tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten,
      blk.length = S := by
    intro blk hmem
    obtain ⟨t', ht', hmem'⟩ := List.mem_flatten.mp hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    exact tile_block_length (htile t ht) (tile_S htile hblk ht) h1.isLt h2.isLt blk hmem'
  exact flatten_length (tiles := tiles.map (fun t => tile ((tally h1.val, tally h2.val), t)))
    (by simp [hlen]) htile' hblk'

/-- **Aligned readback**: at flat ordinal `idx pr h r`, the aligned bank
holds source word `(pr, h1, r)` when `h = h2`, and `[]` otherwise. -/
theorem aligned_getElem? (hlen : tiles.length = P)
    (htile : ∀ t ∈ tiles, t.length = b)
    (hblk : ∀ blk ∈ tiles.flatten, blk.length = S)
    (h1 h2 : Fin b) (pr : Fin P) (h : Fin b) (r : Fin S) :
    (((tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten.flatten[(AdaptiveNativeDigitOrdinal.idx pr h r).val]?).getD [])
      = if h = h2 then
          (tiles.flatten.flatten[(AdaptiveNativeDigitOrdinal.idx pr h1 r).val]?).getD []
        else [] := by
  have hpr : pr.val < tiles.length := by rw [hlen]; exact pr.isLt
  set tpr := tiles[pr.val]'hpr with htpr_def
  have htpr? : tiles[pr.val]? = some tpr := List.getElem?_eq_getElem hpr
  have htilepr : tpr.length = b := htile tpr (List.getElem_mem hpr)
  have hSblk := tile_S htile hblk (List.getElem_mem hpr)
  -- readback in the aligned bank
  have hA : ∀ t' ∈ tiles.map (fun t => tile ((tally h1.val, tally h2.val), t)),
      t'.length = b := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    exact tile_length (htile t ht) h2.isLt
  have hB : ∀ blk ∈ (tiles.map (fun t => tile ((tally h1.val, tally h2.val), t))).flatten,
      blk.length = S := by
    intro blk hmem
    obtain ⟨t', ht', hmem'⟩ := List.mem_flatten.mp hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    exact tile_block_length (htile t ht) (tile_S htile hblk ht) h1.isLt h2.isLt blk hmem'
  have hAget := flatten2_getElem? hA hB ⟨pr.val, by
      simp only [List.length_map, hlen]; exact pr.isLt⟩ h r
  have hTget := flatten2_getElem? htile hblk ⟨pr.val, hpr⟩ h1 r
  by_cases hh : h = h2
  · have hhv : h.val = h2.val := congrArg Fin.val hh
    rw [if_pos hh, AdaptiveNativeDigitOrdinal.idx_val,
      AdaptiveNativeDigitOrdinal.idx_val, hAget, hTget]
    simp only [List.getElem?_map, htpr?, Option.map_some, Option.bind_some]
    rw [hhv, tile_getElem?_chosen htilepr hSblk h1.isLt h2.isLt]
  · rw [if_neg hh, AdaptiveNativeDigitOrdinal.idx_val, hAget]
    simp only [List.getElem?_map, htpr?, Option.map_some, Option.bind_some]
    have hne : h.val ≠ h2.val := fun hv => hh (Fin.ext hv)
    rw [tile_getElem?_other htilepr hSblk h.val h.isLt h2.isLt hne]
    simp [List.getElem?_replicate, r.isLt]

#print axioms flatten_length
#print axioms aligned_length
#print axioms aligned_getElem?

end AdaptiveNativeTileIndex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
