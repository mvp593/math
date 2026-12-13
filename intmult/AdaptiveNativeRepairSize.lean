/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeLabelWire
open AdaptiveTape.NativeFieldCommon
open AdaptiveTape.NativeFieldRowRate
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativePairLoop.Path (zeroLike zeroLike_length)

noncomputable section

/-- Every record of a `liveFieldStream` whose accumulator records have
length one itself has length one, and every output word has length
`|p|` (the modulus length), by `liveFieldCombine_length` read back at
the `z`-th record via `stream_get_combine_three`. -/
private theorem stream_one (q : LiveFieldStreamInput)
    (hacc : ∀ s ∈ q.2.2.1, s.length = 1) :
    ∀ s ∈ liveFieldStream q, s.length = 1 ∧ ∀ x ∈ s, x.length = q.1.length := by
  obtain ⟨p, aa, accs, srcs, rects⟩ := q
  intro s hs
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hs
  have hzacc : z < accs.length := by
    have hlen := liveFieldStream_length (p, aa, accs, srcs, rects)
    rw [hlen] at hz
    exact hz
  have hget := stream_get_combine_three p aa accs srcs rects z hzacc hz
  rw [hget]
  have hlen := liveFieldCombine_length
    (p, aa, accs[z]'hzacc, srcs[z]?.getD [], rects[z]?.getD [])
  refine ⟨?_, ?_⟩
  · rw [hlen.1]
    exact hacc _ (List.getElem_mem _)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hlen.2 i hi

/-- Encoded size of the wire, the second-pass tuple, and the result are
all `≤ 500 * cost d` for `2 ≤ d`.  Banks have `n = a.px.length` records
of one word each of length `≤ a.w`; stream outputs likewise have `n`
records (length from `liveFieldStream_length`, accumulator lengths
`zeroLike a.px` resp. `a.fz`) of one word of length `a.p.length ≤ a.w`.
Since `(1+a.w+2)^d ≥ 1+a.w+2`, the cost `(n+1)*(1+a.w+2)^d` dominates
each bank and each word, and 500 absorbs the tuple forks. -/
theorem sizes (a : Data) {d : ℕ} (hd : 2 ≤ d) :
    size a.wire ≤ 500 * a.cost d ∧
    size (a.p, a.half, a.fz, a.pz, a.middle) ≤ 500 * a.cost d ∧
    size a.result ≤ 500 * a.cost d := by
  -- Bank shape hypotheses from the structure fields.
  have hone : ∀ x ∈ [a.px, a.cube, a.pz, a.fz],
      ∀ s ∈ x, s.length = 1 := a.one
  have hshort : ∀ x ∈ [a.px, a.cube, a.pz, a.fz],
      ∀ s ∈ x, ∀ y ∈ s, y.length ≤ a.w := a.short
  have hpx1 : ∀ s ∈ a.px, s.length = 1 := hone a.px (by simp)
  have hpxW : ∀ s ∈ a.px, ∀ y ∈ s, y.length ≤ a.w := hshort a.px (by simp)
  have hfz1 : ∀ s ∈ a.fz, s.length = 1 := hone a.fz (by simp)
  have hfzW : ∀ s ∈ a.fz, ∀ y ∈ s, y.length ≤ a.w := hshort a.fz (by simp)
  have hpzW : ∀ s ∈ a.pz, ∀ y ∈ s, y.length ≤ a.w := hshort a.pz (by simp)
  have hpz1 : ∀ s ∈ a.pz, s.length = 1 := hone a.pz (by simp)
  have hcube1 : ∀ s ∈ a.cube, s.length = 1 := hone a.cube (by simp)
  have hcubeW : ∀ s ∈ a.cube, ∀ y ∈ s, y.length ≤ a.w := hshort a.cube (by simp)
  have hfzlen : a.fz.length = a.px.length := a.len.2.2
  have hpzlen : a.pz.length = a.px.length := a.len.2.1
  have hcubelen : a.cube.length = a.px.length := a.len.1
  -- `zeroLike a.px` records have length one.
  have hzero1 : ∀ s ∈ zeroLike a.px, s.length = 1 := by
    intro s hs
    rw [zeroLike] at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simp [hpx1 r hr]
  -- Output streams: record length one, word length `a.p.length ≤ a.w`.
  have hmid1 : ∀ s ∈ a.middle, s.length = 1 := by
    intro s hs
    exact (stream_one (q := a.first) (by
      intro t ht
      exact hzero1 t ht) s hs).1
  have hmidW : ∀ s ∈ a.middle, ∀ y ∈ s, y.length ≤ a.w := by
    intro s hs y hy
    have h := (stream_one (q := a.first) (by
      intro t ht
      exact hzero1 t ht) s hs).2 y hy
    have hpa : y.length ≤ a.p.length := h.le
    exact hpa.trans a.hp
  have hres1 : ∀ s ∈ a.result, s.length = 1 := by
    intro s hs
    exact (stream_one (q := a.second) (by
      intro t ht
      exact hfz1 t ht) s hs).1
  have hresW : ∀ s ∈ a.result, ∀ y ∈ s, y.length ≤ a.w := by
    intro s hs y hy
    have h := (stream_one (q := a.second) (by
      intro t ht
      exact hfz1 t ht) s hs).2 y hy
    have hpa : y.length ≤ a.p.length := h.le
    exact hpa.trans a.hp
  have hmidlen : a.middle.length = a.px.length := by
    show (liveFieldStream a.first).length = a.px.length
    rw [liveFieldStream_length]
    exact zeroLike_length a.px
  have hreslen : a.result.length = a.px.length := by
    show (liveFieldStream a.second).length = a.px.length
    rw [liveFieldStream_length]
    exact hfzlen
  -- Generic bank bound at `k = 1`.
  have hbuf : ∀ x : Buffer, x.length = a.px.length →
      (∀ s ∈ x, s.length = 1) → (∀ s ∈ x, ∀ y ∈ s, y.length ≤ a.w) →
      size x ≤ a.px.length * (2 * a.w + 4) + 1 := by
    intro x hxlen hx1 hxW
    have h := streamListSize_le (ss := x) (k := 1) (w := a.w)
      (fun s hs => (hx1 s hs).le) hxW
    rw [hxlen] at h
    have heq : 2 * (1 * a.w + 1) + 2 = 2 * a.w + 4 := by ring
    rwa [heq] at h
  have hpxS := hbuf a.px rfl hpx1 hpxW
  have hcubeS := hbuf a.cube hcubelen hcube1 hcubeW
  have hpzS := hbuf a.pz hpzlen hpz1 hpzW
  have hfzS := hbuf a.fz hfzlen hfz1 hfzW
  have hmidS := hbuf a.middle hmidlen hmid1 hmidW
  have hresS := hbuf a.result hreslen hres1 hresW
  have hp' : a.p.length ≤ a.w := a.hp
  have hh' : a.half.length ≤ a.w := a.hh
  have hpS : size a.p ≤ 2 * a.w + 1 := by
    have h : size a.p = 2 * a.p.length + 1 := wordSize_eq a.p
    omega
  have hhalfS : size a.half ≤ 2 * a.w + 1 := by
    have h : size a.half = 2 * a.half.length + 1 := wordSize_eq a.half
    omega
  -- Cost dominates: `B = (1+w+2)^d ≥ 1+w+2 ≥ 1`, `C = (n+1)*B`.
  set n := a.px.length with hn
  set B := (1 + a.w + 2) ^ d with hBdef
  set C := a.cost d with hCdef
  have hcost : C = (n + 1) * B := rfl
  have hB1 : 1 ≤ B := Nat.one_le_pow d _ (by omega)
  have hBbase : 1 + a.w + 2 ≤ B := by
    have h := Nat.pow_le_pow_right (show 1 ≤ 1 + a.w + 2 by omega)
      (show 1 ≤ d by omega) (n := 1 + a.w + 2)
    simpa using h
  have hwB : a.w ≤ B := by omega
  have hBC : B ≤ C := by
    rw [hcost]
    calc B = 1 * B := by ring
      _ ≤ (n + 1) * B := Nat.mul_le_mul_right B (by omega)
  have h1C : 1 ≤ C := le_trans hB1 hBC
  have hwC : a.w ≤ C := hwB.trans hBC
  have hterm : n * (2 * a.w + 4) ≤ 6 * C := by
    have h1 : 2 * a.w + 4 ≤ 6 * B := by omega
    calc n * (2 * a.w + 4) ≤ n * (6 * B) := Nat.mul_le_mul_left n h1
      _ ≤ 6 * C := by
        rw [hcost]
        have heq1 : n * (6 * B) = 6 * (n * B) := by ring
        have heq2 : 6 * ((n + 1) * B) = 6 * ((n + 1) * B) := rfl
        rw [heq1]
        exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right B (by omega))
  have hbank : ∀ x : Buffer, size x ≤ n * (2 * a.w + 4) + 1 →
      size x ≤ 7 * C := by
    intro x hx
    omega
  have hword : size a.p ≤ 3 * C := by omega
  have hword2 : size a.half ≤ 3 * C := by omega
  refine ⟨?_, ?_, ?_⟩
  · show size (a.p, a.half, a.px, a.cube, a.pz, a.fz) ≤ 500 * C
    simp only [size_prod]
    have h1 := hbank a.px hpxS
    have h2 := hbank a.cube hcubeS
    have h3 := hbank a.pz hpzS
    have h4 := hbank a.fz hfzS
    omega
  · simp only [size_prod]
    have h1 := hbank a.fz hfzS
    have h2 := hbank a.pz hpzS
    have h5 := hbank a.middle hmidS
    omega
  · have h := hbank a.result hresS
    omega

#print axioms sizes

end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
