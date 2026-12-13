/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedBridge
import AdaptiveWalshAstraWeightedBottom

/-! Full two-bank command, including actual solve output bytes. A new
weighted core can reuse the same frontend by supplying child certificates
and actual permits; no pinned `run` is involved. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {p : Parent}

def decoded (part : Bool) (rr : List Reply × List Reply) (j : ℕ) : Option Reply :=
  (if part then rr.1 else rr.2)[j]?

theorem results_get (a c : p.Bank) (part : Bool) (i : Place p) :
    decoded part (results a c) (placeRank p i).val = some (solve part (nodeSigns p i) a c i) := by
  have h : (placeRank p i).val < sites p := (placeRank p i).isLt
  cases part <;> simp [decoded,results,result,replies,List.getElem?_ofFn,h]

def Correct (px x a c : p.Bank) (rr : List Reply × List Reply) :=
  ∀ (part : Bool) (i : Place p),
    let s := nodeSigns p i
    let y := correction s (hermiteFractionValue ∘ sample part a i,hermiteFractionValue ∘ sample part c i)
    let z := ideal part s px x i
    ∃ r : Reply, decoded part rr (placeRank p i).val = some r ∧
      (∀ q ∈ r.1, hermiteFractionValid q) ∧ (∀ q ∈ r.2, hermiteFractionValid q) ∧
      (r.1.map hermiteFractionValue,r.2.map hermiteFractionValue) =
        (List.ofFn y.1,List.ofFn y.2) ∧
      ∀ l, |y.1 l - z.1 l| ≤ 1 / (2:ℚ)^(58*p.k) ∧ |y.2 l - z.2 l| ≤ 1 / (2:ℚ)^(58*p.k)

theorem Solved.correct {px x a c : p.Bank} (h : Solved px x a c) :
    Correct px x a c (results a c) :=
  fun part i => ⟨_,results_get a c part i,h part (nodeSigns p i) i⟩

/-- Full positive-depth solver stage in the real recursive environment.
One wire plus the incoming PX and X banks, in weighted-first order. Child
clocks and child arena are not multiplied by any setup constant. -/
theorem staffed (a m e : ℕ) : ∃ cmd : Cmd, ∃ b : Bill, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ → ∀ w B d, Caps p.k a m e w B d →
    ∀ (gPx gX : p.Plans), Children gPx .checkPX w B d → Children gX .checkX w B d →
    ∀ px x : p.Bank, Small px → Small x →
    let u := checked (p.actions gPx) .checkPX px
    let v := checked (p.actions gX) .checkX x
    let qs := pairJobs (p.actions gPx) (p.actions gX) px x
    (∀ j ∈ qs, Ready p σ j) ∧ Correct px x u v (results u v) ∧
    ∀ (body : Cmd) (env : Env) (time : Job → ℕ) (S : ℕ),
      (∀ j ∈ qs, Ready p σ j → Executes (body :: env) body j.query j.reply (time j) S) →
      Executes (body :: env) cmd (send (pair px x)) (send (results u v))
        (K*(p.trace.length+1)*p.volume + (qs.map time).sum + b.clock u v)
        (S + K*p.volume + b.arena u v) := by
  obtain ⟨core,K,run⟩ := pair_staffed a m e
  obtain ⟨cmd,b,finish⟩ := bridge core
  refine ⟨cmd,b,K,?_⟩
  filter_upwards [run,finish] with k h f p hpk σ path w B d cap gPx gX cp cx px x hp hx
  obtain ⟨r,s,go⟩ := h p hpk σ path w B d cap gPx gX cp cx px x hp hx
  refine ⟨r,s.correct,?_⟩
  intro body env time S child
  exact f p hpk σ path px x _ _ (body :: env) _ _ (go body env time S child)

/-- No child permits, programs, guard oracle, or spectral input remain at
level one. The clock and peak retain the exposed historical local bills. -/
theorem bottom : ∃ cmd : Cmd, ∃ b : Bill, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ → ∀ hl : p.s.level = 1,
    ∀ px x : p.Bank, Small px → Small x →
    let g := p.actions (leaves hl)
    let u := checked g .checkPX px
    let v := checked g .checkX x
    (∀ j ∈ pairJobs g g px x, Ready p σ j ∧ ∀ hz : j.node.s.level = 0, j.node.BaseReady hz) ∧
    Correct px x u v (results u v) ∧ ∀ (positive : Cmd) (env : Env),
      Executes (decodeBit terminal.command positive :: env) cmd (send (pair px x)) (send (results u v))
        (K*(p.trace.length+1)*p.volume + b.clock u v) (K*p.volume + b.arena u v) := by
  obtain ⟨core,K,run⟩ := bottom_pair
  obtain ⟨cmd,b,finish⟩ := bridge core
  refine ⟨cmd,b,K,?_⟩
  filter_upwards [run,finish] with k h f p hpk σ path hl px x hp hx
  obtain ⟨r,s,go⟩ := h p hpk σ path hl px x hp hx
  exact ⟨r,s.correct,fun pos env => f p hpk σ path px x _ _ _ _ _ (go pos env)⟩

#print axioms results_get
#print axioms staffed
#print axioms bottom
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
