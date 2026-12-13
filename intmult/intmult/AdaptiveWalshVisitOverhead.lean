/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitAxisRun
import AdaptiveWalshVisitSize
import AdaptiveWalshWidthBudget

/-! Concrete overhead price for one axis run.

For an arbitrary visit list `vs`, an arbitrary parent `p`, program `prog` and
bank `x`, under the width assumption `p.s.w = componentBits p.k` and the
count upper assumption `count (A p.k) p.s ≤ 2^(2k)` on the parent shape, the
sum of the per-job overheads `overhead d C K j` over `p.jobs prog vs x` plus
the header charge `110*(H+1)` with `H = size (vs.map p.ins)` is bounded by
`vs.length * const(K) * (C*(compactBound k+1)^d + compactBound k + p.volume + 1)`
plus a constant, where `const(K) = 6*K + 330`.  No child time multiplier
appears: this is purely the parent-side overhead sum plus the header forest.

Ingredients reused:
* `Site.localClock d C p = C * (size p.key + 1)^d + p.payload`; the key is
  exactly `headerTerm p`, bounded by `header_size_le` by `compactBound p.k`;
  `p.payload = count (A p.k) p.s * (384*p.k+24) + 1 = p.volume`.
* `size j.tag = size j.wire + 2` with
  `j.wire = Header.wire (A p.k) (visitShape p.s v)`.  The child shape keeps
  width `componentBits p.k` (descend preserves `w`), and
  `W p.k * count (A p.k) (visitShape ..) = count (A p.k) p.s`
  (`visitShape_split`, i.e. `volume_split`) with `W p.k ≥ 1`, so the child
  count is at most `2^(2k)` and `Header.scale_le_of_count` (as packaged in
  `wire_size_le`) bounds the child wire by `compactBound p.k`.  This is the
  size estimate behind `Site.visitTag_has`, whose regime scale is
  `size compactInput`.
* `size p.key ≤ compactBound p.k` also bounds each instruction
  `p.ins v = (visitTag, key)`, giving the header forest bound. -/
namespace AdaptiveWalshVisitOverhead

open AdaptiveTape.SharedExecution.VisitSplice
open AdaptiveTape.SharedExecution
open AdaptiveTape.WalshGeneratedPhysical
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint

noncomputable section

variable {d C K : ℕ}

/-- The uniform per-visit price bracket. -/
def priceBracket (p : Parent) (d C : ℕ) : ℕ :=
  C * (compactBound p.k + 1) ^ d + compactBound p.k + p.volume + 1

theorem compactBound_ge (k : ℕ) : 1190 ≤ compactBound k := by
  unfold compactBound; omega

theorem priceBracket_ge_compact (p : Parent) :
    compactBound p.k + 1 ≤ priceBracket p d C := by
  unfold priceBracket; omega

theorem priceBracket_pos (p : Parent) : 1 ≤ priceBracket p d C :=
  Nat.one_le_iff_ne_zero.mpr (by unfold priceBracket; omega)

theorem site_key_le (p : Parent) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (v : CoreVisit p.k) :
    size (p.site v).key ≤ compactBound p.k :=
  header_size_le (p.site v) hw hcnt

theorem site_payload_le (p : Parent) (v : CoreVisit p.k) :
    (p.site v).payload ≤ p.volume := by
  unfold Parent.volume Site.payload Site.M
  exact le_rfl

theorem site_localClock_le (p : Parent) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (v : CoreVisit p.k) :
    (p.site v).localClock d C ≤ priceBracket p d C := by
  have hk := site_key_le p hw hcnt v
  have hp := site_payload_le p v
  unfold Site.localClock priceBracket
  have hpow : C * (size (p.site v).key + 1) ^ d ≤ C * (compactBound p.k + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) d)
  omega

/-- Child wire bound: the descended shape keeps the width and its count is
at most the parent count by `volume_split`, hence at most `2^(2k)`; then
`Header.scale_le_of_count` bounds its wire. -/
theorem child_wire_le (p : Parent) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (v : CoreVisit p.k) :
    size (Header.wire (A p.k) (visitShape p.s v)) ≤ compactBound p.k := by
  have hsplit : W p.k * count (A p.k) (visitShape p.s v) = count (A p.k) p.s :=
    visitShape_split p.hl p.hd v
  have hW : 1 ≤ W p.k := AdaptiveTape.walshBatchWidth_pos p.k
  have hccnt : count (A p.k) (visitShape p.s v) ≤ 2 ^ (2 * p.k) := by
    rcases Nat.eq_zero_or_pos (count (A p.k) (visitShape p.s v)) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hle : count (A p.k) (visitShape p.s v) ≤
          W p.k * count (A p.k) (visitShape p.s v) :=
        Nat.le_mul_of_pos_left _ hW
      omega
  have hw2 : (visitShape p.s v).w = componentBits p.k := hw
  have hcb : componentBits p.k = 96 * p.k + 4 := rfl
  have h : size (Header.wire (A p.k) (visitShape p.s v)) ≤
      12 * (2 * p.k + (visitShape p.s v).w + 1) + 9 :=
    Header.scale_le_of_count (A_ge_two p.k) (visitShape p.s v) hccnt
  unfold compactBound
  omega

theorem tag_le (p : Parent) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (v : CoreVisit p.k) :
    size (p.site v).visitTag ≤ compactBound p.k + 2 := by
  have h := child_wire_le p hw hcnt v
  show size (decide (0 < (visitShape p.s v).level),
      Header.wire (A p.k) (visitShape p.s v)) ≤ compactBound p.k + 2
  rw [size_prod]
  simp only [size_bit]
  omega

theorem job_work_le (p : Parent) (prog : p.Programs) (vs : List (CoreVisit p.k))
    (x : p.Bank) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (j : Job) (hj : j ∈ p.jobs prog vs x) :
    j.work d C ≤ priceBracket p d C + (compactBound p.k + 2) + compactBound p.k := by
  have hmem : j.p ∈ vs.map p.site := by
    have h2 := Parent.jobs_visits p prog vs x
    rw [← h2]
    exact List.mem_map_of_mem hj
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
  have h1 : j.p.localClock d C ≤ priceBracket p d C := by
    rw [← hv]; exact site_localClock_le p hw hcnt v
  have h2 : size j.tag ≤ compactBound p.k + 2 := by
    unfold Job.tag Job.wire Job.shape
    rw [← hv]
    have ht := tag_le p hw hcnt v
    unfold Site.visitTag at ht
    exact ht
  have h3 : size j.p.key ≤ compactBound p.k := by
    rw [← hv]; exact site_key_le p hw hcnt v
  unfold Job.work
  omega

theorem job_overhead_le (p : Parent) (prog : p.Programs) (vs : List (CoreVisit p.k))
    (x : p.Bank) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (j : Job) (hj : j ∈ p.jobs prog vs x) :
    overhead d C K j ≤ K * (3 * priceBracket p d C + 3) := by
  have h : j.work d C ≤ priceBracket p d C + (compactBound p.k + 2) + compactBound p.k :=
    job_work_le p prog vs x hw hcnt j hj
  have hb := priceBracket_ge_compact (d := d) (C := C) p
  unfold overhead
  have h2 : j.work d C + 1 ≤ 3 * priceBracket p d C + 3 := by omega
  exact Nat.mul_le_mul_left K h2

theorem ins_le (p : Parent) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) (v : CoreVisit p.k) :
    size (p.ins v) ≤ 2 * compactBound p.k + 5 := by
  have hk := site_key_le p hw hcnt v
  have ht := tag_le p hw hcnt v
  show size ((p.site v).visitTag, (p.site v).key) ≤ _
  rw [size_prod]
  dsimp only
  omega

theorem jobs_length (p : Parent) (prog : p.Programs) (vs : List (CoreVisit p.k))
    (x : p.Bank) : (p.jobs prog vs x).length = vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [Parent.jobs, List.length_cons, ih]

theorem overhead_sum_le (p : Parent) (prog : p.Programs) (vs : List (CoreVisit p.k))
    (x : p.Bank) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    ((p.jobs prog vs x).map (overhead d C K)).sum ≤
      vs.length * (K * (3 * priceBracket p d C + 3)) := by
  calc ((p.jobs prog vs x).map (overhead d C K)).sum
      ≤ ((p.jobs prog vs x).map (fun _ => K * (3 * priceBracket p d C + 3))).sum :=
        List.sum_le_sum (fun j hj => job_overhead_le p prog vs x hw hcnt j hj)
    _ = vs.length * (K * (3 * priceBracket p d C + 3)) := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, jobs_length]

theorem header_le (p : Parent) (vs : List (CoreVisit p.k))
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    size (vs.map p.ins) ≤ vs.length * (2 * compactBound p.k + 6) + 1 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, size_cons, List.length_cons, Nat.succ_mul]
    have h := ins_le p hw hcnt v
    omega

/-- Main price bound: the overhead sum over the actual jobs plus the header
charge `110*(H+1)` is at most
`vs.length * ((6*K+330) * (C*(compactBound k+1)^d + compactBound k + p.volume + 1)) + 220`. -/
theorem overhead_plus_header_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    let qs := p.jobs prog vs x
    let H := size (vs.map p.ins)
    ((qs.map (fun j => overhead d C K j)).sum + 110 * (H + 1)) ≤
      vs.length * ((6 * K + 330) * priceBracket p d C) + 220 := by
  intro qs H
  show ((p.jobs prog vs x).map (fun j => overhead d C K j)).sum +
      110 * (size (vs.map p.ins) + 1) ≤ _
  have ho0 := overhead_sum_le (d := d) (C := C) (K := K) p prog vs x hw hcnt
  have ho : ((p.jobs prog vs x).map (fun j => overhead d C K j)).sum ≤
      vs.length * (K * (3 * priceBracket p d C + 3)) := ho0
  have hb1 : 1 ≤ priceBracket p d C := priceBracket_pos p
  have hb2 : compactBound p.k + 1 ≤ priceBracket p d C :=
    priceBracket_ge_compact p
  have hc0 : 1190 ≤ compactBound p.k := compactBound_ge p.k
  have hover : ((p.jobs prog vs x).map (fun j => overhead d C K j)).sum ≤
      vs.length * (6 * K * priceBracket p d C) := by
    refine ho.trans (Nat.mul_le_mul_left _ ?_)
    have hK : K * (3 * priceBracket p d C + 3) ≤ K * (6 * priceBracket p d C) := by
      apply Nat.mul_le_mul_left
      omega
    calc K * (3 * priceBracket p d C + 3) ≤ K * (6 * priceBracket p d C) := hK
      _ = 6 * K * priceBracket p d C := by ring
  have hh := header_le p vs hw hcnt
  have hhead : 110 * (size (vs.map p.ins) + 1) ≤
      vs.length * (330 * priceBracket p d C) + 220 := by
    have h1 : 110 * (size (vs.map p.ins) + 1) ≤
        vs.length * (220 * compactBound p.k + 660) + 220 := by
      have h2 : 110 * (size (vs.map p.ins) + 1) ≤
          110 * (vs.length * (2 * compactBound p.k + 6) + 2) :=
        Nat.mul_le_mul_left 110 (by omega)
      refine h2.trans_eq ?_
      ring
    refine h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
    omega
  have hsplit : vs.length * ((6 * K + 330) * priceBracket p d C) =
      vs.length * (6 * K * priceBracket p d C) +
        vs.length * (330 * priceBracket p d C) := by ring
  omega

#print axioms overhead_plus_header_le
#print axioms overhead_sum_le
#print axioms header_le
#print axioms job_overhead_le

end
end AdaptiveWalshVisitOverhead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
