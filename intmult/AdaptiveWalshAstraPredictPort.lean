/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictOrder
import AdaptiveWalshVisitTrace

/-! Interface between a bank-to-bank execution and the recursive funding
contract. Only reached live inputs and rounded responses can be observed;
in particular the clocks and permits are independent of parked data. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Port
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice LevelRecursion Filter
noncomputable section
set_option maxHeartbeats 1000000

def shape (j : Projected) := visitShape j.1.s j.1.visit

def query (j : Projected) := send (decide (0 < (shape j).level), Header.wire (A j.1.k) (shape j),
  List.ofFn (Dusk.mark ∘ j.2.1))

def reply (j : Projected) := send (Header.wire (A j.1.k) (shape j), List.ofFn (Dusk.mark ∘ j.2.2))

def Permit (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ) (j : Projected) : Prop :=
  ∀ r b, DeckCap b r → BoundedFits (body :: env) body
    (pile 0 (query j) r) (pile 0 (reply j) r) (time j) (b+S) S

theorem transfer {p : Parent} {prog : p.Programs} {vs ws : List (CoreVisit p.k)}
    (a : Same p prog vs ws) (x : p.Bank) (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ)
    (permits : ∀ j ∈ p.jobs prog ws x, Permit body env time S (reached j)) :
    (∀ j ∈ p.jobs prog vs x, Permit body env time S (reached j)) ∧
    ((p.jobs prog vs x).map (time ∘ reached)).sum = ((p.jobs prog ws x).map (time ∘ reached)).sum := by
  have h := (a x).2
  constructor
  · intro j hj
    obtain ⟨y,hy,e⟩ := List.mem_map.mp (h.mem_iff.mp (List.mem_map_of_mem (f := reached) hj))
    rw [← e]; exact permits y hy
  · simpa only [List.map_map] using (h.map time).sum_eq

/-- A single emitted command, independent of all widths and banks. The
`Parent.jobs` in both the child permits and the cost are the original,
ordered occurrences; no calls at non-reached inputs can be used. -/
def Stream : Prop := ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (src : CoreSource) (prog : p.Programs) (x : p.Bank) (body : Cmd) (env : Env)
      (time : Projected → ℕ) (S : ℕ),
    let vs := p.predictorVisits src
    let qs := p.jobs prog vs x
    (∀ j ∈ qs, Permit body env time S (reached j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (Header.wire (A p.k) p.s,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (B*(vs.length+1)*p.volume + (qs.map (time ∘ reached)).sum)
      (b + (S + B*p.volume)) (S + B*p.volume)

#print axioms transfer
end
end AdaptiveTape.SharedExecution.AstraPredict.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
