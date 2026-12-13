/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedSegments
import AdaptiveWalshVisitChildGuard
import AdaptiveWalshVisitRootGuards

/-! The exact child nodes of the ordered serial conversions inherit global
headroom and agenda ancestry. The only per-child hypotheses are about the
child *segment* (non-numerical schedule and exact contraction), not guards
on the recursively computed rows. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Filter
open WalshGeneratedPhysical VisitSplice VisitSplice.Root
noncomputable section
set_option maxHeartbeats 800000

variable {w B d : ℕ} {p : Parent} {prog : p.Plans} {vs : List (CoreVisit p.k)}

/-- An explicit polynomial ceiling for the whole physical trace. -/
theorem trace_bound (p : Parent) : p.trace.length ≤ W p.k ^ 25 := by
  have hW : 2 ≤ W p.k := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ walshQueryExponent p.k + 1 by omega)).trans (VisitCountBound.two_pow_succ_le_W p.k)
  apply (AdaptiveWalshVisitStepBudget.trace_length_le p).trans
  calc
    _ ≤ 112 * (2 * W p.k)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (112*2^9) * W p.k^9 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ W p.k^16 * W p.k^9 := Nat.mul_le_mul_right _
      ((show 112*2^9 ≤ 2^16 by norm_num).trans (Nat.pow_le_pow_left hW _))
    _ = _ := by rw [← Nat.pow_add]

/-- This is a statement about the entire concrete bank *before* extraction.
It also supplies the exact, nonmultiplicative norm increment per batch. -/
theorem visits_headroom (hlen : vs.length ≤ B) (hc : ∀ v ∈ vs, Certified (prog v) w B d)
    (hb : Budget p.k w B (d+1)) (vol : count (A p.k) p.s ≤ 2^(2*p.k))
    (x : p.Bank) (hx : ‖recordArray x‖ ≤ (2:ℝ)^(17*p.k)) :
    let y := vs.foldl (p.advance (p.actions prog)) x
    p.BankBound y ∧ ‖recordArray y‖ ≤ ‖recordArray x‖ + eps p.k := by
  intro y
  obtain ⟨hn,_,he⟩ := visits_output hlen hc hb vol x hx
  exact ⟨fun i => grain_bound hb.positive (y i)
    ((PiLp.norm_apply_le (recordArray y) i).trans hn),he⟩

/-- Guard the bank of the actual predecessor for each job, not a reset
copy of the initial row. -/
theorem jobs_headroom (hlen : vs.length ≤ B) (hc : ∀ v ∈ vs, Certified (prog v) w B d)
    (hb : Budget p.k w B (d+1)) (vol : count (A p.k) p.s ≤ 2^(2*p.k))
    (x : p.Bank) (hx : ‖recordArray x‖ ≤ (2:ℝ)^(17*p.k)) :
    ∀ j ∈ p.jobs (p.actions prog) vs x,
      j.node.InputBound ∧ ‖recordArray j.node.x‖ ≤ ‖recordArray x‖ + eps p.k ∧
      j.node.k = p.k ∧ j.node.s.w = p.s.w ∧ j.node.s.level + 1 = p.s.level := by
  intro j hj
  obtain ⟨pre,v,rest,hvs,rfl,_⟩ := p.mem_jobs_decomp hj
  have hl : pre.length ≤ B := by rw [hvs, List.length_append] at hlen; omega
  obtain ⟨hguard,hn⟩ := visits_headroom (p := p) (prog := prog) hl (fun u hu =>
    hc u (by rw [hvs]; exact List.mem_append_left _ hu)) hb vol x hx
  let y := pre.foldl (p.advance (p.actions prog)) x
  obtain ⟨hg,hw,hk,hlev⟩ := p.job_node_guard (p.actions prog) v y hguard
  have hpos := p.hl
  exact ⟨hg, (norm_comp_embedding_le (p.site v).emb (recordArray y)).trans hn,
    hk,hw,by rw [hlev]; omega⟩

/-- The four actual conversion blocks (forward and inverse) are in `trace`,
so their jobs really do visit descendants in the physical core. -/
def IsConversion (src : CoreSource) : Prop :=
  src = .checkPX ∨ src = .checkX ∨ src = .inverseZ ∨ src = .inverseFZ

theorem serial_mem {src : CoreSource} (hs : IsConversion src)
    {v : CoreVisit p.k} (hv : v ∈ p.serialChecks src) : v ∈ physicalCore p.k := by
  apply p.trace_perm.mem_iff.mp
  simp only [Parent.trace,List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
  rcases hs with rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl hv))
  · exact Or.inl (Or.inl (Or.inr hv))
  · exact Or.inl (Or.inr hv)
  · exact Or.inr hv

theorem jobs_ancestry {prog : p.Programs} {src : CoreSource} (hs : IsConversion src)
    {x : p.Bank} {j : Job} (hj : j ∈ p.jobs prog (p.serialChecks src) x)
    {root : Shape} {h : ℕ} (path : VisitDescent.Descends p.k root h p.s) :
    VisitDescent.Descends p.k root (h+1) j.node.s := by
  obtain ⟨pre,v,rest,hvs,rfl,_⟩ := p.mem_jobs_decomp hj
  apply VisitDescent.Descends.step path p.hl v
  exact serial_mem (p := p) hs (by rw [hvs]; simp)

/-- Guards and rose-path ancestry in the format of `Root.Terminal`; no
hypothesis about `Good` for a different physical execution is used. -/
theorem serial_jobs {src : CoreSource} (hs : IsConversion src)
    (hb : Budget p.k w B (d+1)) (hB : W p.k ^ 25 ≤ B)
    (hc : ∀ v ∈ p.serialChecks src, Certified (prog v) w B d)
    (vol : count (A p.k) p.s ≤ 2^(2*p.k))
    (x : p.Bank) (hx : ‖recordArray x‖ ≤ (2:ℝ)^(17*p.k))
    {σ h : ℕ} {root : Shape} (hr : root ∈ VisitAgendaGuard.agenda p.k σ)
    (path : VisitDescent.Descends p.k root h p.s) :
    ∀ j ∈ p.jobs (p.actions prog) (p.serialChecks src) x,
      j.node.InputBound ∧ ‖recordArray j.node.x‖ ≤ ‖recordArray x‖ + eps p.k ∧
      j.node.k = p.k ∧ j.node.s.w = p.s.w ∧ j.node.s.level + 1 = p.s.level ∧
      AgendaDescendant p.k σ j.node := by
  intro j hj
  have hlen := (p.serial_length_le src).trans ((trace_bound p).trans hB)
  obtain ⟨hg,hn,hk,hw,hl⟩ := jobs_headroom hlen hc hb vol x hx j hj
  exact ⟨hg,hn,hk,hw,hl,hk,root,h+1,hr,jobs_ancestry hs hj path⟩

#print axioms trace_bound
#print axioms visits_headroom
#print axioms jobs_headroom
#print axioms serial_jobs
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
