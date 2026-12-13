/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitOverhead

/-! Peak space for the actual `run_visits` jobs.

`dataPeak d C K space j = max (overhead d C K j) (size j.side + space j + 1)`
and `stackPeak d C K space j = max (overhead d C K j) (space j + 2)`.
The batch wrappers charge, with `H = size (vs.map p.ins)` and
`qs = p.jobs prog vs x`,

* `dataSpace p.volume H (peak (dataPeak d C K space) qs)`, and
* `returnSpace H (peak (stackPeak d C K space) qs)`.

Assuming the actual-regime price bound `priceBracket p d C ≤ 4 * p.volume`,
the header bound `H ≤ p.volume`, and a uniform child-space bound
`space j ≤ S` for every actual job `j ∈ qs`, both quantities are at most
`S + (15*K + 221) * p.volume`.  The coefficient of `S` is exactly one: the
child space enters `dataPeak`/`stackPeak` once, and the batch only adds
header-size terms, which are absorbed in the `p.volume` coefficient.

The parked side `j.side` is bounded through `Site.install_cost`: the pair
`(j.side, live)` has size at most `2 * j.p.payload`, and an actual job's
site is `p.site v` for some `v ∈ vs`, so `j.p.payload ≤ p.volume`.
The overhead is bounded by `AdaptiveWalshVisitOverhead.job_overhead_le`,
which needs the actual width/count regime `p.s.w = componentBits p.k` and
`count (A p.k) p.s ≤ 2^(2*p.k)`. -/
namespace AdaptiveWalshVisitSpace

open AdaptiveTape.SharedExecution.VisitSplice
open AdaptiveTape.SharedExecution
open AdaptiveWalshVisitOverhead
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open AdaptiveTape.WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot.InterchangeBatch

noncomputable section

variable {d C K : ℕ}

/-- The constant, as a function of `K`, charged against `p.volume`. -/
def spaceCoeff (K : ℕ) : ℕ := 15 * K + 221

/-- Sharper per-job peak coefficient: overhead costs at most `15*K*p.volume`
and the parked side at most `3*p.volume`, so each peak is at most
`S + (15*K+3) * p.volume`. -/
def peakCoeff (K : ℕ) : ℕ := 15 * K + 3

theorem volume_pos (p : Parent) : 1 ≤ p.volume := by
  unfold Parent.volume; omega

/-- A peak over a list is bounded by any bound valid for every member. -/
theorem peak_le {f : Job → ℕ} {qs : List Job} {B : ℕ}
    (h : ∀ j ∈ qs, f j ≤ B) : peak f qs ≤ B := by
  induction qs with
  | nil => exact Nat.zero_le B
  | cons q qs ih =>
    have hq : f q ≤ B := h q (List.mem_cons.mpr (Or.inl rfl))
    have htail : peak f qs ≤ B :=
      ih (fun j hj => h j (List.mem_cons_of_mem q hj))
    show (List.map f (q :: qs)).foldr max 0 ≤ B
    simp only [List.map_cons, List.foldr_cons]
    exact max_le hq htail

/-- Every actual job sits at a site of `p`, hence its payload is at most
`p.volume`. -/
theorem job_payload_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (j : Job)
    (hj : j ∈ p.jobs prog vs x) : j.p.payload ≤ p.volume := by
  have hmem : j.p ∈ vs.map p.site := by
    rw [← p.jobs_visits prog vs x]
    exact List.mem_map_of_mem hj
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
  rw [← hv]
  exact site_payload_le p v

/-- The parked side of an actual job has size at most twice `p.volume`,
by `Site.install_cost` applied at its own site. -/
theorem job_side_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (j : Job)
    (hj : j ∈ p.jobs prog vs x) : size j.side ≤ 2 * p.volume := by
  have h := j.p.install_cost j.x (j.x ∘ j.p.emb)
  have hpay := job_payload_le p prog vs x j hj
  have hside : size (j.side, List.ofFn (Dusk.mark ∘ (j.x ∘ j.p.emb))) ≤
      2 * j.p.payload := h
  rw [size_prod] at hside
  dsimp only at hside
  omega

/-- Overhead of an actual job, under the price assumption
`priceBracket p d C ≤ 4 * p.volume`: at most `15 * K * p.volume`. -/
theorem job_overhead_le_actual (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k))
    (hprice : priceBracket p d C ≤ 4 * p.volume) (j : Job)
    (hj : j ∈ p.jobs prog vs x) :
    overhead d C K j ≤ 15 * K * p.volume := by
  have h := job_overhead_le (d := d) (C := C) (K := K) p prog vs x hw hcnt j hj
  have hv := volume_pos p
  have hbrk : 3 * priceBracket p d C + 3 ≤ 15 * p.volume := by omega
  have hmul : K * (3 * priceBracket p d C + 3) ≤ K * (15 * p.volume) :=
    Nat.mul_le_mul_left K hbrk
  have heq : K * (15 * p.volume) = 15 * K * p.volume := by ring
  omega

theorem dataPeak_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (space : Job → ℕ) (S : ℕ)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k))
    (hprice : priceBracket p d C ≤ 4 * p.volume)
    (hspace : ∀ j ∈ p.jobs prog vs x, space j ≤ S) (j : Job)
    (hj : j ∈ p.jobs prog vs x) :
    dataPeak d C K space j ≤ S + peakCoeff K * p.volume := by
  have hover : overhead d C K j ≤ 15 * K * p.volume :=
    job_overhead_le_actual p prog vs x hw hcnt hprice j hj
  have hside := job_side_le p prog vs x j hj
  have hsp := hspace j hj
  have hv := volume_pos p
  have hcoeff : 15 * K * p.volume ≤ peakCoeff K * p.volume := by
    unfold peakCoeff
    exact Nat.mul_le_mul_right p.volume (by omega)
  have h3 : (2 * p.volume + S + 1) ≤ S + peakCoeff K * p.volume := by
    have hle : 3 * p.volume ≤ peakCoeff K * p.volume := by
      unfold peakCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    omega
  unfold dataPeak
  exact max_le (by omega) (by omega)

theorem stackPeak_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (space : Job → ℕ) (S : ℕ)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k))
    (hprice : priceBracket p d C ≤ 4 * p.volume)
    (hspace : ∀ j ∈ p.jobs prog vs x, space j ≤ S) (j : Job)
    (hj : j ∈ p.jobs prog vs x) :
    stackPeak d C K space j ≤ S + peakCoeff K * p.volume := by
  have hover : overhead d C K j ≤ 15 * K * p.volume :=
    job_overhead_le_actual p prog vs x hw hcnt hprice j hj
  have hsp := hspace j hj
  have hv := volume_pos p
  have hcoeff : 15 * K * p.volume ≤ peakCoeff K * p.volume := by
    unfold peakCoeff
    exact Nat.mul_le_mul_right p.volume (by omega)
  have h2 : (S + 2) ≤ S + peakCoeff K * p.volume := by
    have hle : 3 * p.volume ≤ peakCoeff K * p.volume := by
      unfold peakCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    omega
  unfold stackPeak
  exact max_le (by omega) (by omega)

/-- **Data-space peak.** Under the price and header assumptions and a
uniform child-space bound `S` on the actual jobs, the `dataSpace` charged
by `run_visits` is at most `S + (15*K + 221) * p.volume`. -/
theorem dataSpace_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (space : Job → ℕ) (S : ℕ)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k))
    (hprice : priceBracket p d C ≤ 4 * p.volume)
    (hH : size (vs.map p.ins) ≤ p.volume)
    (hspace : ∀ j ∈ p.jobs prog vs x, space j ≤ S) :
    dataSpace p.volume (size (vs.map p.ins))
        (peak (dataPeak d C K space) (p.jobs prog vs x)) ≤
      S + spaceCoeff K * p.volume := by
  have hv := volume_pos p
  have hpeak : peak (dataPeak d C K space) (p.jobs prog vs x) ≤
      S + peakCoeff K * p.volume :=
    peak_le (fun j hj => dataPeak_le p prog vs x space S hw hcnt hprice hspace j hj)
  have hmain : p.volume + 100 * (size (vs.map p.ins) + 1) ≤
      spaceCoeff K * p.volume := by
    have hle : 201 * p.volume ≤ spaceCoeff K * p.volume := by
      unfold spaceCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    omega
  have hchild : size (vs.map p.ins) +
        peak (dataPeak d C K space) (p.jobs prog vs x) ≤
      S + spaceCoeff K * p.volume := by
    have hle : (15 * K + 4) * p.volume ≤ spaceCoeff K * p.volume := by
      unfold spaceCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    have hpk2 : size (vs.map p.ins) +
          peak (dataPeak d C K space) (p.jobs prog vs x) ≤
        S + (15 * K + 4) * p.volume := by
      have hsum : size (vs.map p.ins) +
            peak (dataPeak d C K space) (p.jobs prog vs x) ≤
          p.volume + (S + peakCoeff K * p.volume) :=
        Nat.add_le_add hH hpeak
      refine hsum.trans ?_
      have heq : peakCoeff K * p.volume + p.volume =
          (15 * K + 4) * p.volume := by
        unfold peakCoeff; ring
      omega
    exact hpk2.trans (Nat.add_le_add_left hle S)
  unfold dataSpace
  exact max_le (by omega) hchild

/-- **Return-space peak.** Same bound for the `returnSpace` charged by
`run_visits`: at most `S + (15*K + 221) * p.volume`. -/
theorem returnSpace_le (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (space : Job → ℕ) (S : ℕ)
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k))
    (hprice : priceBracket p d C ≤ 4 * p.volume)
    (hH : size (vs.map p.ins) ≤ p.volume)
    (hspace : ∀ j ∈ p.jobs prog vs x, space j ≤ S) :
    returnSpace (size (vs.map p.ins))
        (peak (stackPeak d C K space) (p.jobs prog vs x)) ≤
      S + spaceCoeff K * p.volume := by
  have hv := volume_pos p
  have hpeak : peak (stackPeak d C K space) (p.jobs prog vs x) ≤
      S + peakCoeff K * p.volume :=
    peak_le (fun j hj => stackPeak_le p prog vs x space S hw hcnt hprice hspace j hj)
  have hmain : 100 * (size (vs.map p.ins) + 1) ≤
      S + spaceCoeff K * p.volume := by
    have hle : 201 * p.volume ≤ spaceCoeff K * p.volume := by
      unfold spaceCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    have : 100 * (size (vs.map p.ins) + 1) ≤ 201 * p.volume := by omega
    omega
  have hchild : peak (stackPeak d C K space) (p.jobs prog vs x) + 1 ≤
      S + spaceCoeff K * p.volume := by
    have hle : (15 * K + 4) * p.volume ≤ spaceCoeff K * p.volume := by
      unfold spaceCoeff
      exact Nat.mul_le_mul_right p.volume (by omega)
    have hpk2 : peak (stackPeak d C K space) (p.jobs prog vs x) + 1 ≤
        S + (15 * K + 4) * p.volume := by
      have heq : peakCoeff K * p.volume + p.volume =
          (15 * K + 4) * p.volume := by
        unfold peakCoeff; ring
      omega
    exact hpk2.trans (Nat.add_le_add_left hle S)
  unfold returnSpace
  exact max_le hmain hchild

#print axioms dataSpace_le
#print axioms returnSpace_le
#print axioms job_side_le

end
end AdaptiveWalshVisitSpace
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
