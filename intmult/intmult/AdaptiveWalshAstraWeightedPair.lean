/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedLeaf
import AdaptiveWalshVisitSerialPair
import AdaptiveWalshMomentEventual

/-! One contextual command for the pair of conversions, with quantitative
and guard statements about these very jobs and these very reply banks. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitStrideIndex VisitBase VisitSplice.Root Filter
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Caps (k a m e w B d : ℕ) : Prop where
  small : w ≤ W k ^ a
  branch : W k ^ 25 ≤ B
  limit : B ≤ W k ^ m
  depth : d+2 ≤ (Nat.log 2 k + 1) * W k ^ e

def Path (p : Parent) (σ : ℕ) := σ ≤ p.k / 2 ∧
  ∃ root h, root ∈ VisitAgendaGuard.agenda p.k σ ∧ VisitDescent.Descends p.k root h p.s

theorem geometry_eventually (a m e : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ → ∀ w B d, Caps p.k a m e w B d →
      Geometry p w B d ∧ 2^(p.k/2) ≤ extent p := by
  filter_upwards [agenda_descendant_guards_eventually, budget_eventually a m e,
    eventually_clog_ge 4076863488] with k hg hb hc p hpk σ hp w B d h
  subst k
  obtain ⟨hσ,root,t,hr,path⟩ := hp
  obtain ⟨hw,lo,hi⟩ := hg σ hσ root _ t hr path
  have hB : 1 ≤ B := (Nat.one_le_pow _ _ (VisitDescent.walshW_pos p.k)).trans h.branch
  exact ⟨⟨hc,hw,hi,hb _ _ _ h.small hB h.limit h.depth,h.branch⟩,lo⟩

variable {p : Parent} {gPx gX : p.Plans} {σ w B d : ℕ}

def pairJobs (gPx gX : p.Programs) (px x : p.Bank) :=
  p.jobs gPx (p.serialChecks .checkPX) (formed px) ++
    p.jobs gX (p.serialChecks .checkX) (formed x)

def Ready (p : Parent) (σ : ℕ) (j : Job) :=
  j.node.InputBound ∧ j.node.s.w = componentBits j.node.k ∧ j.node.s.level + 1 = p.s.level ∧
  AgendaDescendant p.k σ j.node ∧ ‖recordArray j.node.x‖ ≤ (2:ℝ)^(17*p.k) + eps p.k

theorem ready {src : CoreSource} (hs : IsConversion src) {prog : p.Plans}
    (h : Geometry p w B d) (path : Path p σ) (c : Children prog src w B d)
    (x : p.Bank) (hx : Small x) (j : Job) (hj : j ∈ p.jobs (p.actions prog) (p.serialChecks src) (formed x)) :
    Ready p σ j := by
  obtain ⟨_,root,t,hr,hh⟩ := path
  have hf := (formed_norm_error h.cutoff h.vol x hx).1
  obtain ⟨hb,hn,hk,hw,hl,hd⟩ := serial_jobs hs h.budget h.count c.certified h.vol _ hf hr hh j hj
  exact ⟨hb, by rw [hw,h.width,hk],hl,hd,hn.trans (add_le_add_left hf _)⟩

theorem pair_ready (h : Geometry p w B d) (path : Path p σ)
    (cp : Children gPx .checkPX w B d) (cx : Children gX .checkX w B d)
    (px x : p.Bank) (hp : Small px) (hx : Small x) :
    ∀ j ∈ pairJobs (p.actions gPx) (p.actions gX) px x, Ready p σ j := by
  intro j hj
  rcases List.mem_append.mp hj with hj|hj
  · exact ready (.inl rfl) h path cp _ hp _ hj
  · exact ready (.inr (.inl rfl)) h path cx _ hx _ hj

/-- The property is parameterized by the actual pair of output banks, not
by a separately supplied list of sample values. -/
def Solved (px x u v : p.Bank) := ∀ (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2)
    (a : Place p),
    let out := solve part sign u v a
    let y := correction sign (hermiteFractionValue ∘ sample part u a,hermiteFractionValue ∘ sample part v a)
    let z := ideal part sign px x a
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn y.1, List.ofFn y.2) ∧
      ∀ i, |y.1 i - z.1 i| ≤ 1 / (2:ℚ)^(58*p.k) ∧ |y.2 i - z.2 i| ≤ 1 / (2:ℚ)^(58*p.k)

def pairInput (px x : p.Bank) :=
  ((Header.wire (A p.k) p.s,p.words (formed px)),(Header.wire (A p.k) p.s,p.words (formed x)))

def PairRuns (cmd : Cmd) (K : ℕ) (gPx gX : p.Programs) (px x : p.Bank)
    (body : Cmd) (env : Env) (time : Job → ℕ) (S : ℕ) :=
  ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
    (pile 0 (send (pairInput px x)) r)
    (pile 0 (send (p.words (checked gPx .checkPX px),p.words (checked gX .checkX x))) r)
    (K*(p.trace.length+1)*p.volume + ((pairJobs gPx gX px x).map time).sum)
    (b + (S + K*p.volume)) (S + K*p.volume)

theorem pair_staffed (a m e : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ → ∀ w B d, Caps p.k a m e w B d →
    ∀ (gPx gX : p.Plans), Children gPx .checkPX w B d → Children gX .checkX w B d →
    ∀ px x : p.Bank, Small px → Small x →
    (∀ j ∈ pairJobs (p.actions gPx) (p.actions gX) px x, Ready p σ j) ∧
    Solved px x (checked (p.actions gPx) .checkPX px) (checked (p.actions gX) .checkX x) ∧
    ∀ (body : Cmd) (env : Env) (time : Job → ℕ) (S : ℕ),
      (∀ j ∈ pairJobs (p.actions gPx) (p.actions gX) px x, Ready p σ j → ∀ r b, DeckCap b r → BoundedFits (body :: env) body
        (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
      PairRuns cmd K (p.actions gPx) (p.actions gX) px x body env time S := by
  obtain ⟨cmd,K,hcmd⟩ := Parent.serialPair_conversion
  refine ⟨cmd,K,?_⟩
  filter_upwards [geometry_eventually a m e,hcmd] with k hg run p hpk σ path w B d h gPx gX cp cx px x hp hx
  obtain ⟨geo,lo⟩ := hg p hpk _ path _ _ _ h
  have good := pair_ready geo path cp cx px x hp hx
  refine ⟨good,solve_accuracy geo cp cx px x hp hx,?_⟩
  intro body env time S child
  exact run p hpk geo.width lo geo.vol (p.actions gPx) (p.actions gX) _ _ body env time S
    (fun j hj => child j hj (good j hj))

#print axioms geometry_eventually
#print axioms pair_ready
#print axioms pair_staffed
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
