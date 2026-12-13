/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCost
import AdaptiveWalshBatchTally
import AdaptiveWalshPhysicalCore

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion

/-- A uniform polynomial allowance covering both the site header wire and
its child-parameter triple. The degree/coefficient come from
`walshBatchWidth_le`; the linear term covers `componentBits` and the
compact wire scale. -/
def compactBound (k : ℕ) : ℕ :=
  22 * (4 ^ 112 * (k + 1) ^ 112) + 1190 * (k + 1)

/-- The per-site header: batch width and role tallies paired with the
actual compact wire of the parent shape. -/
def headerTerm (p : Site) :=
  ((tally (W p.k), tally p.visit.2.2.val), Header.wire (A p.k) p.s)

/-- The child-parameter triple for a site: arity, batch width and axis. -/
def childTerm (p : Site) :=
  (tally (A p.k), tally (W p.k), tally p.visit.2.1.val)

theorem A_ge_two (k : ℕ) : 2 ≤ A k := by
  have hq : 1 ≤ walshQueryCount k := by
    unfold walshQueryCount
    have := Nat.two_pow_pos (walshQueryExponent k)
    omega
  unfold A WalshGeneratedAxes BinaryQuery.Arity
  omega

theorem A_eq_walshArity (k : ℕ) : A k = walshArity k := by
  unfold A WalshGeneratedAxes BinaryQuery.Arity walshArity
  omega

theorem A_le_W (k : ℕ) : A k ≤ 4 * W k := by
  rw [A_eq_walshArity]
  exact walshArity_le_four_mul_batch k

theorem W_le_poly (k : ℕ) : W k ≤ 4 ^ 112 * (k + 1) ^ 112 :=
  walshBatchWidth_le k

/-- Compact-wire bound at a site whose record width is the component width
and whose record count is at most `2^(2k)`. This is
`Header.scale_le_of_count` instantiated at exponent `2k`, with
`componentBits k = 96k+4` substituted. -/
theorem wire_size_le (p : Site) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    size (Header.wire (A p.k) p.s) ≤ 1176 * p.k + 69 := by
  have h := Header.scale_le_of_count (A_ge_two p.k) p.s hcnt
  have hcb : componentBits p.k = 96 * p.k + 4 := rfl
  simp only [Header.scale] at h
  omega

theorem header_size_le (p : Site) (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    size (headerTerm p) ≤ compactBound p.k := by
  have hwire := wire_size_le p hw hcnt
  have hrole : p.visit.2.2.val < W p.k := p.visit.2.2.isLt
  have hW := W_le_poly p.k
  unfold headerTerm compactBound
  rw [size_prod, size_prod]
  simp only [size_tally, tally_length]
  omega

theorem child_size_le (p : Site) :
    size (childTerm p) ≤ compactBound p.k := by
  have haxis : p.visit.2.1.val < A p.k := p.visit.2.1.isLt
  have hA := A_le_W p.k
  have hW := W_le_poly p.k
  unfold childTerm compactBound
  rw [size_prod, size_prod]
  simp only [size_tally, tally_length]
  omega

/-- Header bound for an arbitrary visit, packaged as a site. -/
theorem visit_header_size_le {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (hw : s.w = componentBits k)
    (hcnt : count (A k) s ≤ 2 ^ (2 * k)) (v : CoreVisit k) :
    size ((tally (W k), tally v.2.2.val), Header.wire (A k) s) ≤
      compactBound k :=
  header_size_le ⟨k, s, hl, hd, v⟩ hw hcnt

/-- Child-parameter bound for an arbitrary visit, packaged as a site. -/
theorem visit_child_size_le {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (v : CoreVisit k) :
    size (tally (A k), tally (W k), tally v.2.1.val) ≤ compactBound k :=
  child_size_le ⟨k, s, hl, hd, v⟩

/-- Total size, in `physicalCore` order, of the header wires over the whole
visit forest at one parent shape. -/
theorem physicalCore_header_forest_le {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (hw : s.w = componentBits k)
    (hcnt : count (A k) s ≤ 2 ^ (2 * k)) :
    ((physicalCore k).map (fun v =>
      size ((tally (W k), tally v.2.2.val), Header.wire (A k) s))).sum ≤
      (physicalCore k).length * compactBound k := by
  calc ((physicalCore k).map (fun v =>
        size ((tally (W k), tally v.2.2.val), Header.wire (A k) s))).sum
      ≤ ((physicalCore k).map (fun _ => compactBound k)).sum :=
        List.sum_le_sum (fun v _ => visit_header_size_le hl hd hw hcnt v)
    _ = (physicalCore k).length * compactBound k := by
        simp [List.sum_replicate, smul_eq_mul]

/-- Total size, in `physicalCore` order, of the child-parameter triples over
the whole visit forest at one parent shape. -/
theorem physicalCore_child_forest_le {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) :
    ((physicalCore k).map (fun v =>
      size (tally (A k), tally (W k), tally v.2.1.val))).sum ≤
      (physicalCore k).length * compactBound k := by
  calc ((physicalCore k).map (fun v =>
        size (tally (A k), tally (W k), tally v.2.1.val))).sum
      ≤ ((physicalCore k).map (fun _ => compactBound k)).sum :=
        List.sum_le_sum (fun v _ => visit_child_size_le hl hd v)
    _ = (physicalCore k).length * compactBound k := by
        simp [List.sum_replicate, smul_eq_mul]

/-- Combined header-plus-child forest total in `physicalCore` order. -/
theorem physicalCore_header_child_forest_le {k : ℕ} {s : Shape}
    (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (hw : s.w = componentBits k) (hcnt : count (A k) s ≤ 2 ^ (2 * k)) :
    ((physicalCore k).map (fun v =>
      size ((tally (W k), tally v.2.2.val), Header.wire (A k) s) +
        size (tally (A k), tally (W k), tally v.2.1.val))).sum ≤
      (physicalCore k).length * (2 * compactBound k) := by
  have hsum : ((physicalCore k).map (fun v =>
        size ((tally (W k), tally v.2.2.val), Header.wire (A k) s) +
          size (tally (A k), tally (W k), tally v.2.1.val))).sum =
      ((physicalCore k).map (fun v =>
        size ((tally (W k), tally v.2.2.val), Header.wire (A k) s))).sum +
        ((physicalCore k).map (fun v =>
          size (tally (A k), tally (W k), tally v.2.1.val))).sum := by
    rw [← List.sum_map_add]
  rw [hsum]
  have hh := physicalCore_header_forest_le hl hd hw hcnt
  have hc := physicalCore_child_forest_le hl hd
  have hmul : (physicalCore k).length * (2 * compactBound k) =
      (physicalCore k).length * compactBound k +
        (physicalCore k).length * compactBound k := by ring
  omega

#print axioms wire_size_le
#print axioms header_size_le
#print axioms child_size_le
#print axioms physicalCore_header_forest_le
#print axioms physicalCore_child_forest_le
#print axioms physicalCore_header_child_forest_le

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
