/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire
import AdaptiveNativeLabelLengths
namespace AdaptiveTape.NativeLabelWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeTileInject
open AdaptiveTape.NativeStrideGather (strideLabels StrideStage)
open AdaptiveTape.NativeLabelControls (labelFullControls)
open AdaptiveTape.NativePaddedRead (strideLabels_pad_readback_live
  strideLabels_global_readback strideLabels_length strideLabels_snd_length_all
  stockOrdinal_lt)
open AdaptiveTape.NativeLiveFragment
  (Record prefixCount liveWidthStock)
open OAI.Computability.NearSquareRoot.InterchangeROMBinary (Packet)

/-- Uniform flatten readback, one level (local copy of
`OAI.Computability.VPVNP.RAMSort.getElem?_flatten_rect`, not in the wire
import closure). -/
theorem getElem?_flatten_uniform {α : Type*} {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

/-- Flattening a list whose rows all have width `w` has length
`(#rows) * w`. -/
theorem flatten_length_const {α : Type*} (rows : List (List α)) (w : ℕ)
    (hw : ∀ r ∈ rows, r.length = w) : rows.flatten.length = rows.length * w := by
  induction rows with
  | nil => simp
  | cons z zs ih =>
    have hz : z.length = w := hw z (by simp)
    have hzs : ∀ r ∈ zs, r.length = w :=
      fun r hr => hw r (List.mem_cons_of_mem z hr)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hz, ih hzs, Nat.add_comm]

/-- `(xs.map flatten).flatten = xs.flatten.flatten`. -/
theorem map_flatten_flatten {α : Type*} (xs : List (List (List α))) :
    (xs.map List.flatten).flatten = xs.flatten.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [List.flatten_append, ih]

/-- Two levels of uniform flatten: global index `(jj * L + r) * w + t`
reads row `r`, bit `t` of bundle `jj` in `xs : List (List (List α))`
(`xs.flatten.flatten`), given every bundle has `L` rows of width `w`. -/
theorem getElem?_flatten_uniform_two {α : Type*} (xs : List (List (List α)))
    (L w : ℕ) (hL : ∀ x ∈ xs, x.length = L) (hw : ∀ x ∈ xs, ∀ r ∈ x, r.length = w)
    (jj r t : ℕ) (hjj : jj < xs.length) (hr : r < L) (ht : t < w) :
    xs.flatten.flatten[(jj * L + r) * w + t]? =
      some (((xs[jj]'(hjj))[r]'(by
        rw [hL _ (List.getElem_mem hjj)]; exact hr))[t]'(by
        rw [hw _ (List.getElem_mem hjj) _ (List.getElem_mem (by
          rw [hL _ (List.getElem_mem hjj)]; exact hr))]; exact ht)) := by
  have hlen : (xs[jj]'hjj).length = L := hL _ (List.getElem_mem hjj)
  have hrows : ∀ y ∈ xs.map List.flatten, y.length = L * w := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [flatten_length_const x w (fun r hr => hw x hx r hr), hL x hx]
  have haddr : (jj * L + r) * w + t = jj * (L * w) + (r * w + t) := by ring
  have hbound : r * w + t < L * w := by
    have h1 : r * w + t < (r + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r + 1) * w ≤ L * w := Nat.mul_le_mul_right w hr
    omega
  rw [← map_flatten_flatten xs, haddr, getElem?_flatten_uniform (rows := xs.map List.flatten) hrows
    (by rw [List.length_map]; exact hjj) hbound,
    List.getElem?_eq_getElem (by
      have h1 : ((xs.map List.flatten)[jj]'(by rw [List.length_map]; exact hjj)).length = L * w :=
        hrows _ (List.getElem_mem _)
      rw [h1]; exact hbound)]
  congr 1
  simp only [List.getElem_map]
  have hrowlen : ∀ z ∈ (xs[jj]'hjj), z.length = w :=
    fun z hz => hw _ (List.getElem_mem hjj) z hz
  have hinner := getElem?_flatten_uniform hrowlen (v := r) (j := t) (by rw [hlen]; exact hr) ht
  rw [List.getElem?_eq_getElem (by
    rw [flatten_length_const _ w hrowlen, hlen]
    have h1 : r * w + t < (r + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r + 1) * w ≤ L * w := Nat.mul_le_mul_right w hr
    omega)] at hinner
  have hht : t < ((xs[jj]'hjj)[r]'(by rw [hlen]; exact hr)).length := by
    rw [hrowlen _ (List.getElem_mem (by rw [hlen]; exact hr))]; exact ht
  have hinner2 : ((xs[jj]'hjj)[r]'(by rw [hlen]; exact hr))[t]? =
      some (((xs[jj]'hjj)[r]'(by rw [hlen]; exact hr))[t]'hht) := by
    rw [List.getElem?_eq_getElem hht]
  rw [hinner2] at hinner
  exact Option.some.inj hinner

/-- **Generic wire bit readback.** For any label list `ls` whose every
bundle has `L` records and whose every record has width `w`, the
injected buffer at `(jj * L + r) * w + t` is `some [bitWord b]`, where
`b` is the actual bit `t` of record `r` of label `jj`. -/
theorem inject_bits_getElem?_eq (ls : List AdaptiveTape.NativePacketSignedStage.Label) (L w jj r t : ℕ)
    (hL : ∀ l ∈ ls, l.2.length = L) (hw : ∀ l ∈ ls, ∀ row ∈ l.2, row.length = w)
    (hjj : jj < ls.length) (hr : r < L) (ht : t < w) :
    (inject (bits ls))[(jj * L + r) * w + t]? =
      some [bitWord (((ls[jj]'hjj).2[r]'(by
        rw [hL _ (List.getElem_mem hjj)]; exact hr))[t]'(by
        rw [hw _ (List.getElem_mem hjj) _ (List.getElem_mem (by
          rw [hL _ (List.getElem_mem hjj)]; exact hr))]; exact ht))] := by
  have hLmap : ∀ x ∈ ls.map Prod.snd, x.length = L := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact hL l hl
  have hwmap : ∀ x ∈ ls.map Prod.snd, ∀ row ∈ x, row.length = w := by
    intro x hx row hrow
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact hw l hl row hrow
  have hbits : (bits ls)[(jj * L + r) * w + t]? =
      some (((ls[jj]'hjj).2[r]'(by
        rw [hL _ (List.getElem_mem hjj)]; exact hr))[t]'(by
        rw [hw _ (List.getElem_mem hjj) _ (List.getElem_mem (by
          rw [hL _ (List.getElem_mem hjj)]; exact hr))]; exact ht)) := by
    unfold bits
    rw [getElem?_flatten_uniform_two (ls.map Prod.snd) L w hLmap hwmap jj r t
      (by rw [List.length_map]; exact hjj) hr ht]
    simp only [List.getElem_map]
  unfold inject
  rw [List.getElem?_map]
  rw [hbits]
  rfl

/-! ## Specialization to `strideLabels j` with explicit parent bits -/
noncomputable section

set_option maxHeartbeats 1600000

variable {cutoff parameter : ℕ}

private theorem read_cons {r xs : List Bool} (h : r = false :: xs) {t : ℕ}
    (ht : t+1 < r.length) : r[t+1] = xs[t]?.getD false := by
  subst r
  have ht' : t < xs.length := by simpa using ht
  simp [List.getElem?_eq_getElem ht']

/-- Flat position of the injected bit on every live stride cell. -/
theorem inject_bits_live (j : StrideStage cutoff parameter) (p : Packet)
    (hpad : j.1.packet.1 = AdaptiveTape.NativePositivePacket.pad p)
    (jj pre i t : ℕ) (hjj : jj < (labelFullControls j.1).1.length)
    (hpre : pre < prefixCount j.1.packet.1) (hi : i < (labelFullControls j.1).2.1.length)
    (hinside : jj * (labelFullControls j.1).2.1.length + i <
      liveWidthStock j.1.packet.1 j.1.fragment) (ht : t < p.w)
    (k : Fin p.rows.count) (hk : k.val = pre * liveWidthStock j.1.packet.1 j.1.fragment +
      (jj * (labelFullControls j.1).2.1.length + i)) :
    (inject (bits (strideLabels j)))[(jj * (prefixCount j.1.packet.1 *
        (labelFullControls j.1).2.1.length) + (pre * (labelFullControls j.1).2.1.length + i)) *
      j.1.packet.1.w + (t + 1)]? =
    some [bitWord ((p.bits (p.rows.index.symm k))[t]?.getD false)] := by
  have he : k = (⟨_,stockOrdinal_lt j p hpad jj pre i hpre hinside⟩ : Fin p.rows.count) := Fin.ext hk
  rw [he]
  have hr : pre * (labelFullControls j.1).2.1.length + i <
      prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hpre)
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hi _
  have ht' : t+1 < j.1.packet.1.w := by rw [hpad]; exact Nat.succ_lt_succ ht
  rw [inject_bits_getElem?_eq _ _ _ _ _ _ (strideLabels_label_length j)
    (strideLabels_record_length j) (by rw [strideLabels_length]; exact hjj) hr ht']
  exact congrArg (fun b => some [bitWord b]) (read_cons
    (strideLabels_pad_readback_live j p hpad jj pre i hjj hpre hi hinside) _)

#print axioms inject_bits_live
end
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
