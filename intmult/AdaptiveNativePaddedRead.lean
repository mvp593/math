/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePositivePacket

/-! # Actual pointwise readback of `strideLabels` for a padded packet

Let `j` be an actual stride stage (`StrideStage cutoff parameter`, the
input index of the checked native gather stride) whose packet is the
positive-width padding of an original packet: `j.1.packet.1 = pad p`
(`AdaptiveTape.NativePositivePacket.pad` prepends `false` to every
record, width `p.w ↦ p.w + 1`, geometry `P, G, B, n` unchanged).

`strideLabels j = forwardLabels (pad p) b (labelFullControls j.1)` is
label-major: label `jj` is the flat bundle
`((tally P, tally u), (record intervals over the P stock chunks).flatten)`,
each interval of length `u`.  Hence the global flat output
`(strideLabels j).map Prod.snd |>.flatten` has the explicit
label-major address, for chunk `pre` and offset `i`,

  `addr = jj * (P * u) + (pre * u + i)`,

and the record there is read back pointwise:

* **live (interior) case** `jj * u + i < W` (`W = liveWidthStock (pad p) b`):
  the record is the padded parent record at stock ordinal
  `n = pre * W + (jj * u + i)` (the prefix stride offset), i.e.
  `false :: p.bits (p.rows.index.symm ⟨n, _⟩)` — the `false` head is
  exactly the pad bit, and the tail is the original `p.bits` record at
  the *same* stock key (padding does not move `p.rows`).
* **pad case** `jj * u ≤ W ≤ jj * u + i`: the record is the whole zero
  record of the padded packet, `false :: List.replicate p.w false`.

All steps reuse checked leaves: `forwardLabels_eq` (bundle shape),
`forwardLabels_length`/`labelFullControls_conform` (ordinal ranges),
`recordInterval_length` + a uniform-flatten ordinal lemma (label-major
address), `forward_label_readback_in`/`forward_label_readback_pad`
(record readback), and `flatRows`/`flat_ordinal`-family facts
(`flatRows_length`, `flatRow_index`) for the original `p.bits` address.
No chart ordinal appears. -/

namespace AdaptiveTape.NativePaddedRead

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLiveSignedJoin
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePositivePacket
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}

/-! ## §1. Uniform flatten ordinal (local copy; the stock copies are private) -/

private theorem flatten_uniform_length {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rw [hx, ih', Nat.add_comm]

private theorem flatten_uniform_getElem {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) (pre k : ℕ)
    (hpre : pre < xs.length) (hk : k < w) :
    xs.flatten[pre * w + k]'(by
      rw [flatten_uniform_length xs w h]
      have h1 : pre * w + k < (pre + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * w ≤ xs.length * w :=
        Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre)
      omega) =
      (xs[pre]'hpre)[k]'(by rw [h _ (List.getElem_mem hpre)]; exact hk) := by
  induction xs generalizing pre with
  | nil => simp at hpre
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have hunif : ∀ y ∈ xs, y.length = w :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    cases pre with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hx]; exact hk)]
    | succ pre =>
      have hpre' : pre < xs.length := by simpa using hpre
      have hlt : pre * w + k < xs.flatten.length := by
        rw [flatten_uniform_length xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hq : ((x ++ xs.flatten)[(pre + 1) * w + k]? ) =
          xs.flatten[pre * w + k]? := by
        have e2 : (pre + 1) * w + k = x.length + (pre * w + k) := by rw [hx]; ring
        rw [e2, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp
      have hmem : (pre + 1) * w + k < (x ++ xs.flatten).length := by
        simp only [List.length_append, hx]
        rw [flatten_uniform_length xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hmem2 : pre * w + w + k < (x ++ xs.flatten).length := by
        have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
        rw [e3]; exact hmem
      have h1 : (x ++ xs.flatten)[pre * w + w + k]? = xs.flatten[pre * w + k]? := by
        have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
        rw [e3]; exact hq
      rw [List.getElem?_eq_getElem hmem2, List.getElem?_eq_getElem hlt] at h1
      have hget : (x ++ xs.flatten)[pre * w + w + k]'hmem2 =
          xs.flatten[pre * w + k]'hlt := Option.some.inj h1
      simp only [Nat.succ_mul, List.flatten_cons, List.getElem_cons_succ]
      rw [hget]
      exact ih hunif pre hpre'

/-- Transport a `getElem` along a list equality (proof-irrelevant). -/
theorem getElem_transfer {α : Type*} {xs ys : List α} (h : xs = ys) (i : ℕ)
    (hx : i < xs.length) (hy : i < ys.length) : xs[i]'hx = ys[i]'hy := by
  subst h; rfl

/-! ## §2. What padding does to the flat rows / original `p.bits` address -/

/-- Padding prepends `false` to every flat row; the row series is the
same stock series (`pad` keeps `P, G, B, n`). -/
theorem flatRows_pad (p : Packet) :
    flatRows (pad p) = (flatRows p).map (fun row => false :: row) := by
  simp only [flatRows, Series.tab, pad, List.map_map, Function.comp_def]

/-- Pointwise: padded flat row `n` is `false` cons the original flat row `n`. -/
theorem flatRows_pad_getElem (p : Packet) (n : ℕ) (hn : n < p.rows.count)
    (hn' : n < (pad p).rows.count) :
    (flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn') =
      false :: (flatRows p)[n]'(by rw [flatRows_length]; exact hn) := by
  have h := getElem_transfer (flatRows_pad p) n
    (by rw [flatRows_length]; exact hn')
    (by simp only [List.length_map, flatRows_length]; exact hn)
  rw [List.getElem_map] at h
  exact h

/-- The padded flat row at stock ordinal `n` is `false :: p.bits` at the
same stock key `p.rows.index.symm ⟨n, _⟩`: the original `p.bits` address,
with the pad bit as head. -/
theorem flatRows_pad_bits (p : Packet) (n : ℕ) (hn : n < p.rows.count)
    (hn' : n < (pad p).rows.count) :
    (flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn') =
      false :: p.bits (p.rows.index.symm ⟨n, hn⟩) := by
  have h1 := flatRows_pad_getElem p n hn hn'
  have h2 := flatRow_index p n hn
  rw [h2] at h1; exact h1

/-- Bit-level form: bit `0` of a padded record is the pad `false`; bit
`k + 1` is bit `k` of the original `p.bits` record at the same key. -/
theorem flatRows_pad_bit_zero (p : Packet) (n : ℕ) (hn : n < p.rows.count)
    (hn' : n < (pad p).rows.count) :
    ((flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn'))[0]'(by
      have h := flatRows_pad_bits p n hn hn'
      rw [h]; simp) = false := by
  have hlen : 0 < ((flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn')).length := by
    have h := flatRows_pad_bits p n hn hn'; rw [h]; simp
  have h := getElem_transfer (flatRows_pad_bits p n hn hn') 0 hlen (by simp)
  simp at h
  exact h

theorem flatRows_pad_bit_succ (p : Packet) (n k : ℕ) (hn : n < p.rows.count)
    (hn' : n < (pad p).rows.count) (hk : k < p.w) :
    ((flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn'))[k + 1]'(by
      have h := flatRows_pad_bits p n hn hn'; rw [h]
      simp only [List.length_cons]
      have hw : (p.bits (p.rows.index.symm ⟨n, hn⟩)).length = p.w :=
        p.exactWidth _
      omega) =
      (p.bits (p.rows.index.symm ⟨n, hn⟩))[k]'(by
        rw [p.exactWidth]; exact hk) := by
  have hw : (p.bits (p.rows.index.symm ⟨n, hn⟩)).length = p.w := p.exactWidth _
  have hlen : k + 1 < ((flatRows (pad p))[n]'(by rw [flatRows_length]; exact hn')).length := by
    have h := flatRows_pad_bits p n hn hn'; rw [h]
    simp only [List.length_cons]; omega
  have h := getElem_transfer (flatRows_pad_bits p n hn hn') (k + 1) hlen (by simp only [List.length_cons]; omega)
  simp at h
  exact h

/-! ## §3. The padded stage: geometry, controls, bundle shape -/

variable (j : StrideStage cutoff parameter) (p : Packet)
variable (hpad : j.1.packet.1 = pad p)

/-- The padded packet of the stage, definitionally the original's geometry. -/
theorem padded_prefixCount (hpad : j.1.packet.1 = pad p) :
    prefixCount j.1.packet.1 = prefixCount p := by
  rw [hpad]; rfl

theorem padded_liveWidth (hpad : j.1.packet.1 = pad p) :
    liveWidthStock j.1.packet.1 j.1.fragment =
    liveWidthStock p j.1.fragment := by
  rw [hpad]; rfl

/-- The gather zero record for the stage's generated controls is the
replicate-zero record of the (padded) packet width: with
`j.1.packet.1 = pad p` it is `false :: replicate p.w false`. -/
theorem zeroOfControls_labelFullControls :
    zeroOfControls (labelFullControls j.1) =
      List.replicate j.1.packet.1.w false := by
  unfold zeroOfControls
  rw [labelFullControls_eq]
  simp [tally_length]

theorem zeroOfControls_pad (hpad : j.1.packet.1 = pad p) :
    zeroOfControls (labelFullControls j.1) =
      false :: List.replicate p.w false := by
  rw [zeroOfControls_labelFullControls j, hpad]
  -- replicate (p.w+1) false = false :: replicate p.w false
  rfl

/-- Interval-form conversion: the `forwardLabels_eq` inner gather over a
stock chunk (header tally `liveWidthStock`) is `recordInterval`. -/
private theorem interval_eq_recordInterval (q : Packet) (b : ℕ) (hb : b ≤ q.n)
    (ctl : ForwardControls) (jj : ℕ) (chunk : List Record)
    (hchunk : chunk ∈ stockChunks q b) :
    (let h := fragmentHeader
      ((tally (liveWidthStock q b), tally (jj * ctl.2.1.length), ctl.2.1),
        zeroOfControls ctl);
      gatherFragmentPrefix (h.1, (chunk, h.2))) =
      recordInterval ctl.2.1.length (zeroOfControls ctl) jj chunk := by
  have hclen : chunk.length = liveWidthStock q b :=
    stockChunks_uniform q b hb chunk hchunk
  rw [← hclen]
  unfold recordInterval
  have htally : ∀ tt : Tally, tally tt.length = tt := by
    intro tt
    induction tt with
    | nil => rfl
    | cons bb ts ih => cases bb <;> simp [ih]
  rw [htally ctl.2.1]

/-- **Bundle shape of one actual stride label** (from `forwardLabels_eq`):
label `jj`'s flat payload is the flatten over stock chunks of the
record intervals at stride offset `jj * u`. -/
theorem strideLabel_snd_eq (jj : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length) :
    ((strideLabels j)[jj]'(by
        unfold strideLabels
        have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
          j.1.fragmentFits (labelFullControls j.1)
          (labelFullControls_conform j.1)
        rw [hlen]; exact hjj)).2 =
      ((stockChunks j.1.packet.1 j.1.fragment).map
        (recordInterval (labelFullControls j.1).2.1.length
          (zeroOfControls (labelFullControls j.1)) jj)).flatten := by
  unfold strideLabels
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hconf := labelFullControls_conform j.1
  have hEq := forwardLabels_eq j.1.packet.1 j.1.fragment hb
    (labelFullControls j.1) hconf
  have h1 : jj < (forwardLabels j.1.packet.1 j.1.fragment
      (labelFullControls j.1)).length := by
    rw [forwardLabels_length _ _ hb _ hconf]; exact hjj
  have h2 : jj < ((List.range (labelFullControls j.1).1.length).map (fun jj =>
      (((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.1),
        ((stockChunks j.1.packet.1 j.1.fragment).map (fun row =>
          let h := fragmentHeader
            ((tally (liveWidthStock j.1.packet.1 j.1.fragment),
                tally (jj * (labelFullControls j.1).2.1.length),
              (labelFullControls j.1).2.1),
              zeroOfControls (labelFullControls j.1));
          gatherFragmentPrefix (h.1, (row, h.2)))).flatten))).length := by
    simp; exact hjj
  have hget := getElem_transfer hEq jj h1 h2
  rw [List.getElem_map, List.getElem_range] at hget
  rw [hget]
  show ((stockChunks j.1.packet.1 j.1.fragment).map (fun row =>
        let h := fragmentHeader
          ((tally (liveWidthStock j.1.packet.1 j.1.fragment),
              tally (jj * (labelFullControls j.1).2.1.length),
            (labelFullControls j.1).2.1),
            zeroOfControls (labelFullControls j.1));
        gatherFragmentPrefix (h.1, (row, h.2)))).flatten = _
  congr 1
  apply List.map_congr_left
  intro chunk hchunk
  exact interval_eq_recordInterval j.1.packet.1 j.1.fragment hb
    (labelFullControls j.1) jj chunk hchunk

/-- Every interval in label `jj` has length `u`; the bundle has length `P * u`. -/
theorem strideLabel_intervals_uniform (jj : ℕ) :
    ∀ row ∈ (stockChunks j.1.packet.1 j.1.fragment).map
        (recordInterval (labelFullControls j.1).2.1.length
          (zeroOfControls (labelFullControls j.1)) jj),
      row.length = (labelFullControls j.1).2.1.length := by
  intro row hrow
  obtain ⟨chunk, _, rfl⟩ := List.mem_map.mp hrow
  exact recordInterval_length _ _ _ _

/-- Every actual stride label bundle has flat length `prefixCount * u`. -/
theorem strideLabels_snd_length (jj : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length) :
    ((strideLabels j)[jj]'(by
        unfold strideLabels
        have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
          j.1.fragmentFits (labelFullControls j.1)
          (labelFullControls_conform j.1)
        rw [hlen]; exact hjj)).2.length =
      prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length := by
  rw [strideLabel_snd_eq j jj hjj,
    flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
    List.length_map, stockChunks_length]

/-- Bundle cell `(pre, i)` of label `jj` is cell `i` of the record interval
over stock chunk `pre` (the prefix/stride decomposition inside one label). -/
theorem strideLabel_cell (jj pre i : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length)
    (hpre : pre < prefixCount j.1.packet.1)
    (hi : i < (labelFullControls j.1).2.1.length) :
    ((strideLabels j)[jj]'(by
        unfold strideLabels
        have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
          j.1.fragmentFits (labelFullControls j.1)
          (labelFullControls_conform j.1)
        rw [hlen]; exact hjj)).2[pre * (labelFullControls j.1).2.1.length + i]'(by
        rw [strideLabel_snd_eq j jj hjj,
          flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
          List.length_map, stockChunks_length]
        have h1 : pre * (labelFullControls j.1).2.1.length + i <
            (pre + 1) * (labelFullControls j.1).2.1.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
            prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
          Nat.mul_le_mul_right _ hpre
        omega) =
      (recordInterval (labelFullControls j.1).2.1.length
        (zeroOfControls (labelFullControls j.1)) jj
        (stockChunk j.1.packet.1 j.1.fragment pre))[i]'(by
          rw [recordInterval_length]; exact hi) := by
  have hpre' : pre < ((stockChunks j.1.packet.1 j.1.fragment).map
      (recordInterval (labelFullControls j.1).2.1.length
        (zeroOfControls (labelFullControls j.1)) jj)).length := by
    rw [List.length_map, stockChunks_length]; exact hpre
  have hflat := flatten_uniform_getElem
    ((stockChunks j.1.packet.1 j.1.fragment).map
      (recordInterval (labelFullControls j.1).2.1.length
        (zeroOfControls (labelFullControls j.1)) jj))
    (labelFullControls j.1).2.1.length
    (strideLabel_intervals_uniform j jj) pre i hpre' hi
  simp only [List.getElem_map] at hflat
  have hstock : (stockChunks j.1.packet.1 j.1.fragment)[pre]'(by
      rw [stockChunks_length]; exact hpre) =
      stockChunk j.1.packet.1 j.1.fragment pre := by
    simp [stockChunks]
  have hflat2 : ((stockChunks j.1.packet.1 j.1.fragment).map
        (recordInterval (labelFullControls j.1).2.1.length
          (zeroOfControls (labelFullControls j.1)) jj)).flatten[
        pre * (labelFullControls j.1).2.1.length + i]'(by
        rw [flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
          List.length_map, stockChunks_length]
        have h1 : pre * (labelFullControls j.1).2.1.length + i <
            (pre + 1) * (labelFullControls j.1).2.1.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
            prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
          Nat.mul_le_mul_right _ hpre
        omega) =
      (recordInterval (labelFullControls j.1).2.1.length
        (zeroOfControls (labelFullControls j.1)) jj
        (stockChunk j.1.packet.1 j.1.fragment pre))[i]'(by
          rw [recordInterval_length]; exact hi) := by
    have hinteq : recordInterval (labelFullControls j.1).2.1.length
          (zeroOfControls (labelFullControls j.1)) jj
          ((stockChunks j.1.packet.1 j.1.fragment)[pre]'(by
            rw [stockChunks_length]; exact hpre)) =
        recordInterval (labelFullControls j.1).2.1.length
          (zeroOfControls (labelFullControls j.1)) jj
          (stockChunk j.1.packet.1 j.1.fragment pre) := by
      rw [hstock]
    have hstep2 := getElem_transfer hinteq i
      (by rw [recordInterval_length]; exact hi)
      (by rw [recordInterval_length]; exact hi)
    rw [hflat]
    exact hstep2
  have hcell2 := getElem_transfer (strideLabel_snd_eq j jj hjj)
    (pre * (labelFullControls j.1).2.1.length + i)
    (by
      rw [strideLabel_snd_eq j jj hjj]
      rw [flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
        List.length_map, stockChunks_length]
      have h1 : pre * (labelFullControls j.1).2.1.length + i <
          (pre + 1) * (labelFullControls j.1).2.1.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        Nat.mul_le_mul_right _ hpre
      omega)
    (by
      rw [flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
        List.length_map, stockChunks_length]
      have h1 : pre * (labelFullControls j.1).2.1.length + i <
          (pre + 1) * (labelFullControls j.1).2.1.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        Nat.mul_le_mul_right _ hpre
      omega)
  rw [hcell2]
  exact hflat2

/-! ## §4. Pointwise readback into the original `p.bits` address -/

/-- Stock ordinal of the live cell, in bounds for the original packet:
`n = pre * W + (jj * u + i) < P * W = p.rows.count` (geometry unchanged
by `pad`, so `prefixCount`/`W` may be read on either packet). -/
theorem stockOrdinal_lt (hpad : j.1.packet.1 = pad p) (jj pre i : ℕ)
    (hpre : pre < prefixCount j.1.packet.1)
    (hinside : jj * (labelFullControls j.1).2.1.length + i <
      liveWidthStock j.1.packet.1 j.1.fragment) :
    pre * liveWidthStock j.1.packet.1 j.1.fragment +
        (jj * (labelFullControls j.1).2.1.length + i) <
      p.rows.count := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hfactor := stock_count_factor j.1.packet.1 j.1.fragment hb
  have hrows : j.1.packet.1.rows.count = p.rows.count := by rw [hpad]; rfl
  rw [← hrows, hfactor]
  have h1 : pre * liveWidthStock j.1.packet.1 j.1.fragment +
        (jj * (labelFullControls j.1).2.1.length + i) <
      (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment ≤
      prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment :=
    Nat.mul_le_mul_right _ hpre
  omega

/-- **Live case.** Under `j.1.packet.1 = pad p`, label `jj`, chunk `pre`,
cell `i` with `jj * u + i < W`: the bundle record is the padded flat row
at stock ordinal `n = pre * W + (jj * u + i)` (prefix stride offset),
i.e. `false :: p.bits (p.rows.index.symm ⟨n, _⟩)` — explicit original
`p.bits` address, pad bit as head. -/
theorem strideLabels_pad_readback_live (hpad : j.1.packet.1 = pad p) (jj pre i : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length)
    (hpre : pre < prefixCount j.1.packet.1)
    (hi : i < (labelFullControls j.1).2.1.length)
    (hinside : jj * (labelFullControls j.1).2.1.length + i <
      liveWidthStock j.1.packet.1 j.1.fragment) :
    ((strideLabels j)[jj]'(by
        unfold strideLabels
        have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
          j.1.fragmentFits (labelFullControls j.1)
          (labelFullControls_conform j.1)
        rw [hlen]; exact hjj)).2[pre * (labelFullControls j.1).2.1.length + i]'(by
        rw [strideLabel_snd_eq j jj hjj,
          flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
          List.length_map, stockChunks_length]
        have h1 : pre * (labelFullControls j.1).2.1.length + i <
            (pre + 1) * (labelFullControls j.1).2.1.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
            prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
          Nat.mul_le_mul_right _ hpre
        omega) =
      false :: p.bits (p.rows.index.symm
        ⟨pre * liveWidthStock j.1.packet.1 j.1.fragment +
            (jj * (labelFullControls j.1).2.1.length + i),
          stockOrdinal_lt j p hpad jj pre i hpre hinside⟩) := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hn : pre * liveWidthStock j.1.packet.1 j.1.fragment +
        (jj * (labelFullControls j.1).2.1.length + i) < p.rows.count :=
    stockOrdinal_lt j p hpad jj pre i hpre hinside
  have hn' : pre * liveWidthStock j.1.packet.1 j.1.fragment +
        (jj * (labelFullControls j.1).2.1.length + i) <
      (pad p).rows.count := by
    have h : (pad p).rows.count = p.rows.count := rfl
    rw [h]; exact hn
  have hcell := strideLabel_cell j jj pre i hjj hpre hi
  rw [hcell]
  have hin := forward_label_readback_in j.1.packet.1 j.1.fragment
    (labelFullControls j.1).2.1.length
    (zeroOfControls (labelFullControls j.1)) pre jj i hb hpre hi hinside
  rw [hin]
  -- parentBank is flatRows by definition; transport along hpad by rewriting the packet in the goal via congrArg on the list equality flatRows j... = flatRows (pad p)
  have hlist : flatRows j.1.packet.1 = flatRows (pad p) := by rw [hpad]
  have hbank2 := getElem_transfer hlist
    (pre * liveWidthStock j.1.packet.1 j.1.fragment + (jj * (labelFullControls j.1).2.1.length + i))
    (by
      rw [flatRows_length, stock_count_factor j.1.packet.1 j.1.fragment hb]
      have h1 : pre * liveWidthStock j.1.packet.1 j.1.fragment +
            (jj * (labelFullControls j.1).2.1.length + i) <
          (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment ≤
          prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment :=
        Nat.mul_le_mul_right _ hpre
      omega)
    (by
      rw [flatRows_length]
      have hrows : (pad p).rows.count = p.rows.count := rfl
      rw [hrows]
      exact hn)
  -- goal LHS is parentBank j... which is defeq flatRows j...; hbank2 rewrites it
  show (flatRows j.1.packet.1)[pre * liveWidthStock j.1.packet.1 j.1.fragment +
      (jj * (labelFullControls j.1).2.1.length + i)]'(by
      rw [flatRows_length, stock_count_factor j.1.packet.1 j.1.fragment hb]
      have h1 : pre * liveWidthStock j.1.packet.1 j.1.fragment +
            (jj * (labelFullControls j.1).2.1.length + i) <
          (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * liveWidthStock j.1.packet.1 j.1.fragment ≤
          prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment :=
        Nat.mul_le_mul_right _ hpre
      omega) = _
  rw [hbank2]
  exact flatRows_pad_bits p _ hn hn'

/-- **Pad case.** Under `j.1.packet.1 = pad p`, a bundle cell at or past
chunk width `W` (but with the stride offset itself inside the chunk) is
the whole zero record of the padded packet:
`false :: List.replicate p.w false`. -/
theorem strideLabels_pad_readback_pad (hpad : j.1.packet.1 = pad p) (jj pre i : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length)
    (hpre : pre < prefixCount j.1.packet.1)
    (hi : i < (labelFullControls j.1).2.1.length)
    (houtside : liveWidthStock j.1.packet.1 j.1.fragment ≤
      jj * (labelFullControls j.1).2.1.length + i)
    (hwithin : jj * (labelFullControls j.1).2.1.length ≤
      liveWidthStock j.1.packet.1 j.1.fragment) :
    ((strideLabels j)[jj]'(by
        unfold strideLabels
        have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
          j.1.fragmentFits (labelFullControls j.1)
          (labelFullControls_conform j.1)
        rw [hlen]; exact hjj)).2[pre * (labelFullControls j.1).2.1.length + i]'(by
        rw [strideLabel_snd_eq j jj hjj,
          flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
          List.length_map, stockChunks_length]
        have h1 : pre * (labelFullControls j.1).2.1.length + i <
            (pre + 1) * (labelFullControls j.1).2.1.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
            prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
          Nat.mul_le_mul_right _ hpre
        omega) =
      false :: List.replicate p.w false := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hcell := strideLabel_cell j jj pre i hjj hpre hi
  rw [hcell]
  have hrowlen : (stockChunk j.1.packet.1 j.1.fragment pre).length =
      liveWidthStock j.1.packet.1 j.1.fragment :=
    stockChunk_length j.1.packet.1 j.1.fragment hb pre hpre
  have hpadrec := forward_label_readback_pad
    (labelFullControls j.1).2.1.length
    (zeroOfControls (labelFullControls j.1)) jj i
    (stockChunk j.1.packet.1 j.1.fragment pre) hi
    (by rw [hrowlen]; exact houtside)
    (by rw [hrowlen]; exact hwithin)
  rw [hpadrec, zeroOfControls_pad j p hpad]

/-! ## §5. Label-major global address -/

/-- **Label-major global flat address.** In the concatenated output
`(strideLabels j).map Prod.snd |>.flatten`, the record at global flat
index `jj * (P * u) + (pre * u + i)` is exactly the bundle cell of
`strideLabel_cell` — i.e. the formula in §4 read at a single explicit
`getElem?`-free address. The length bound is `q * (P * u)` by
`forwardLabels_length` + `strideLabels_snd_length` at every label
(uniformity for the outer flatten). -/
theorem strideLabels_length :
    (strideLabels j).length = (labelFullControls j.1).1.length := by
  unfold strideLabels
  exact forwardLabels_length j.1.packet.1 j.1.fragment j.1.fragmentFits
    (labelFullControls j.1) (labelFullControls_conform j.1)

theorem strideLabels_global_length :
    ((strideLabels j).map Prod.snd).length =
      (labelFullControls j.1).1.length := by
  unfold strideLabels
  rw [List.length_map, forwardLabels_length j.1.packet.1 j.1.fragment
    j.1.fragmentFits (labelFullControls j.1) (labelFullControls_conform j.1)]


/-- Uniform bundle length for every actual label (from `strideLabel_snd_eq`). -/
theorem strideLabels_snd_length_all (k : ℕ) (hk : k < (strideLabels j).length) :
    ((strideLabels j)[k]'hk).2.length =
      prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length := by
  have hk' : k < (labelFullControls j.1).1.length := by
    have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
      j.1.fragmentFits (labelFullControls j.1) (labelFullControls_conform j.1)
    unfold strideLabels at hk
    rw [hlen] at hk
    exact hk
  have heq := strideLabel_snd_eq j k hk'
  have hlen := congrArg List.length heq
  rw [hlen, flatten_uniform_length _ _ (strideLabel_intervals_uniform j k),
    List.length_map, stockChunks_length]

theorem strideLabels_global_readback (hpad : j.1.packet.1 = pad p) (jj pre i : ℕ)
    (hjj : jj < (labelFullControls j.1).1.length)
    (hpre : pre < prefixCount j.1.packet.1)
    (hi : i < (labelFullControls j.1).2.1.length) :
    ((strideLabels j).map Prod.snd).flatten[
        jj * (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) +
          (pre * (labelFullControls j.1).2.1.length + i)]'(by
        rw [flatten_uniform_length _ _
          (fun row hrow => by
            obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hrow
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hlab
            exact strideLabels_snd_length_all j k hk), List.length_map,
          strideLabels_length j]
        have hq : jj < (labelFullControls j.1).1.length := hjj
        have h1 : pre * (labelFullControls j.1).2.1.length + i <
            (pre + 1) * (labelFullControls j.1).2.1.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
            prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
          Nat.mul_le_mul_right _ hpre
        have h3 : jj * (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) +
              (pre * (labelFullControls j.1).2.1.length + i) <
            (jj + 1) * (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : (jj + 1) * (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) ≤
            (labelFullControls j.1).1.length *
              (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) :=
          Nat.mul_le_mul_right _ hq
        omega) =
      ((strideLabels j)[jj]'(by
          have hlen := forwardLabels_length j.1.packet.1 j.1.fragment
            j.1.fragmentFits (labelFullControls j.1)
            (labelFullControls_conform j.1)
          unfold strideLabels at *
          rw [hlen] at *
          exact hjj)).2[pre * (labelFullControls j.1).2.1.length + i]'(by
          rw [strideLabel_snd_eq j jj hjj,
            flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
            List.length_map, stockChunks_length]
          have h1 : pre * (labelFullControls j.1).2.1.length + i <
              (pre + 1) * (labelFullControls j.1).2.1.length := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
              prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
            Nat.mul_le_mul_right _ hpre
          omega) := by
  have hunif : ∀ row ∈ (strideLabels j).map Prod.snd,
      row.length = prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length := by
    intro row hrow
    obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hlab
    exact strideLabels_snd_length_all j k hk
  have hk : jj < ((strideLabels j).map Prod.snd).length := by
    rw [List.length_map, strideLabels_length j]
    exact hjj
  have hflat := flatten_uniform_getElem ((strideLabels j).map Prod.snd)
    (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length)
    hunif jj (pre * (labelFullControls j.1).2.1.length + i) hk (by
      have h1 : pre * (labelFullControls j.1).2.1.length + i <
          (pre + 1) * (labelFullControls j.1).2.1.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        Nat.mul_le_mul_right _ hpre
      omega)
  have hmapeq : ((strideLabels j).map Prod.snd)[jj]'hk =
      ((strideLabels j)[jj]'(by
        have hlen := strideLabels_length j
        have hk2 : jj < (strideLabels j).length := by
          rw [hlen]; exact hjj
        exact hk2)).2 := List.getElem_map ..
  have hstep := getElem_transfer hmapeq
    (pre * (labelFullControls j.1).2.1.length + i)
    (by
      have hlen2 : (((strideLabels j).map Prod.snd)[jj]'hk).length =
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        hunif _ (List.getElem_mem hk)
      rw [hlen2]
      have h1 : pre * (labelFullControls j.1).2.1.length + i <
          (pre + 1) * (labelFullControls j.1).2.1.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        Nat.mul_le_mul_right _ hpre
      omega)
    (by
      rw [strideLabel_snd_eq j jj hjj,
        flatten_uniform_length _ _ (strideLabel_intervals_uniform j jj),
        List.length_map, stockChunks_length]
      have h1 : pre * (labelFullControls j.1).2.1.length + i <
          (pre + 1) * (labelFullControls j.1).2.1.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * (labelFullControls j.1).2.1.length ≤
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        Nat.mul_le_mul_right _ hpre
      omega)
  exact hflat.trans hstep

#print axioms strideLabels_pad_readback_live
#print axioms strideLabels_pad_readback_pad
#print axioms strideLabels_global_readback
#print axioms flatRows_pad_bits

end AdaptiveTape.NativePaddedRead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
