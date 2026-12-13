/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedPair

/-! A real level-one evaluation of both conversion blocks. This discharges
every recursive call using the actual strided terminal command. It leaves
the positive arm of the enclosing dispatcher arbitrary. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile FixedPoint Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitStrideIndex VisitBase VisitSplice.Root Filter
open private dispatch from OAI.Computability.NearSquareRoot.PhysicalWalshRecursion
open private baseRun from AdaptiveWalshVisitTie
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {p : Parent}

theorem leaves_wide (hl : p.s.level = 1) (src : CoreSource) (B : ℕ) (hB : 3 ≤ B) :
    Children (leaves hl) src 2 B 0 := by
  have c := leaves_children hl src
  refine ⟨fun v hv => ?_,c.act⟩
  obtain ⟨valid,sch,co⟩ := c.certified v hv
  exact ⟨valid,⟨sch.1.trans hB,sch.2⟩,co⟩

theorem W_two (k : ℕ) : 2 ≤ W k := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ walshQueryExponent k + 1 by omega)).trans (VisitCountBound.two_pow_succ_le_W k)

theorem leaf_caps (k : ℕ) : Caps k 1 25 1 2 (W k^25) 0 :=
  ⟨by simpa using W_two k, le_rfl,le_rfl, by
    rw [pow_one]; exact (W_two k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

theorem leaf_branch (k : ℕ) : 3 ≤ W k^25 :=
  (show 3 ≤ 2^25 by norm_num).trans (Nat.pow_le_pow_left (W_two k) _)

theorem job_count {g : p.Programs} {vs : List (CoreVisit p.k)} {x : p.Bank}
    {j : Job} (hj : j ∈ p.jobs g vs x) : count (A p.k) j.node.s ≤ extent p := by
  obtain ⟨_,v,_,_,rfl,_⟩ := p.mem_jobs_decomp hj
  exact (Nat.le_mul_of_pos_left _ (VisitDescent.walshW_pos p.k)).trans_eq (visitShape_split p.hl p.hd v)

theorem jobs_length (g : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    (p.jobs g vs x).length = vs.length := by
  simpa only [List.length_map] using congrArg List.length (p.jobs_visits g vs x)

theorem pair_length (g h : p.Programs) (px x : p.Bank) :
    (pairJobs g h px x).length ≤ 2*p.trace.length := by
  rw [pairJobs,List.length_append,jobs_length,jobs_length,two_mul]
  exact Nat.add_le_add (p.serial_length_le _) (p.serial_length_le _)

def leafFactor := terminal.factor + 8

theorem leaf_cost (p : Parent) : Node.baseFactor p.k * extent p ≤ leafFactor * p.volume := by
  have h : Node.baseFactor p.k ≤ leafFactor * (384*p.k+24) := by
    unfold leafFactor Node.baseFactor; nlinarith
  apply (Nat.mul_le_mul_right (extent p) h).trans
  rw [Nat.mul_assoc, Nat.mul_comm (384*p.k+24)]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem leaf_dispatch (j : Job) (hz : j.node.s.level = 0) (h : j.node.BaseReady hz)
    {S : ℕ} (hs : j.node.baseCost+8 ≤ S) (cmd : Cmd) (env : Env) :
    let body := decodeBit terminal.command cmd
    ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) S (b+S) S := by
  intro body r b hr
  have rb := baseRun j.node hz h (body :: env) r b hr
  have run := dispatch (c := terminal.command) (e := cmd) false rb
  change BoundedFits _ _ (pile 0 j.node.query r) (pile 0 j.node.output r) _ _ _
  rw [Node.query,show decide (0 < j.node.s.level) = false by simp [hz]]
  exact run.mono hs (Nat.add_le_add_left (by omega) _) (by omega)

theorem bottom_pair : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ → ∀ hl : p.s.level = 1,
    ∀ px x : p.Bank, Small px → Small x →
    let g := p.actions (leaves hl)
    (∀ j ∈ pairJobs g g px x, Ready p σ j ∧ ∀ hz : j.node.s.level = 0, j.node.BaseReady hz) ∧
    Solved px x (checked g .checkPX px) (checked g .checkX x) ∧
    ∀ (positive : Cmd) (env : Env) r b, DeckCap b r →
      BoundedFits (decodeBit terminal.command positive :: env) cmd
        (pile 0 (send (pairInput px x)) r)
        (pile 0 (send (p.words (checked g .checkPX px),p.words (checked g .checkX x))) r)
        (K*(p.trace.length+1)*p.volume) (b + K*p.volume) (K*p.volume) := by
  obtain ⟨cmd,K,hcmd⟩ := pair_staffed 1 25 1
  refine ⟨cmd,K+2*leafFactor,?_⟩
  filter_upwards [hcmd,Node.base_budget_eventually,agenda_descendant_guards_eventually]
    with k run cost size p hpk σ path hl px x hp hx g
  subst k
  obtain ⟨ready,solved,exec⟩ := run p rfl σ path _ _ _ (leaf_caps _) (leaves hl) (leaves hl)
    (leaves_wide hl _ _ (leaf_branch _)) (leaves_wide hl _ _ (leaf_branch _)) px x hp hx
  let S := leafFactor * p.volume
  let qs := pairJobs g g px x
  have low (j : Job) (hj : j ∈ qs) : j.node.s.level = 0 := by
    have hh := (ready j hj).2.2.1; omega
  have ends (j : Job) (hj : j ∈ qs) : ∀ hz : j.node.s.level = 0,
      j.node.y = finished (stridedEquiv (A j.node.k) j.node.s hz) j.node.x := by
    rcases List.mem_append.mp hj with h|h <;> exact leaves_endpoint hl h
  have armed (j : Job) (hj : j ∈ qs) (hz : j.node.s.level = 0) : j.node.BaseReady hz :=
    j.node.baseReady_of_inputBound hz (ready j hj).2.1 (ready j hj).1 (ends j hj hz)
  have cap (j : Job) (hj : j ∈ qs) : j.node.baseCost + 8 ≤ S := by
    obtain ⟨hk,root,t,hr,ht⟩ := (ready j hj).2.2.2.1
    obtain ⟨hw,hlo,hhi⟩ := size _ path.1 root _ t hr ht
    apply (cost j.node hk (low j hj) hw hlo hhi).trans
    apply le_trans _ (leaf_cost p)
    apply Nat.mul_le_mul_left
    rcases List.mem_append.mp hj with h|h <;> exact job_count h
  refine ⟨fun j hj => ⟨ready j hj,armed j hj⟩,solved,?_⟩
  intro positive env r b hr
  have done := exec (decodeBit terminal.command positive) env (fun _ => S) S
    (fun j hj _ => leaf_dispatch j (low j hj) (armed j hj _) (cap j hj) positive env) r b hr
  have hs : S + K*p.volume ≤ (K+2*leafFactor)*p.volume := by unfold S; rw [Nat.add_mul,Nat.mul_assoc]; omega
  refine done.mono ?_ (Nat.add_le_add_left hs _) hs
  change K*(p.trace.length+1)*p.volume + (qs.map fun _ => S).sum ≤ _
  rw [List.map_const',List.sum_replicate,smul_eq_mul]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right S (pair_length g g px x)) _).trans
  unfold S
  rw [show (K+2*leafFactor)*(p.trace.length+1)*p.volume =
    K*(p.trace.length+1)*p.volume+2*p.trace.length*(leafFactor*p.volume)+2*leafFactor*p.volume by ring]
  omega

#print axioms leaves_wide
#print axioms leaf_dispatch
#print axioms bottom_pair
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
