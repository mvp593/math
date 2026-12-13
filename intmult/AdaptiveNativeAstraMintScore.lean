/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintStep
import AdaptiveNativeScene

/-! Geometry-indexed steps. All pulse and sweep traces use the actual
batch arity; neither a spectral action nor a transition tape is input. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

structure Score (I : Type) where
  b : I → Batch
  n : I → ℕ
  p : I → ℕ
  size : ∀ i, (b i).N = n i
  prime : ∀ i, (p i).Prime
  odd : ∀ i, p i % 2 = 1
  small : ∀ i, p i ≤ 2 + (b i).m
  context : I → Radices.Meta

namespace Score
variable {I : Type} (A : Score I)
instance (i : I) : Fact (A.p i).Prime := ⟨A.prime i⟩
abbrev Data (i : I) := Fin (A.n i) → ZMod (A.p i)

def page (i : I) : Page :=
  ⟨(A.b i).m,(A.b i).arity,A.p i,A.prime i,A.small i,(A.b i).P,(A.b i).S,(A.b i).pre,(A.b i).post⟩

structure Stroke (A : Score I) where
  i : I
  s : Fin (A.b i).stages
  x : A.Data i

structure Beat (A : Score I) where
  u : Stroke A
  q : Fin ((A.b u.i).m+1)
  z : A.Data u.i

namespace Beat
variable {A} (v : Beat A)
abbrev i := v.u.i
abbrev R := (A.b v.i).R
abbrev N := A.n v.i

def call : BankCall :=
  ⟨A.b v.i,A.n v.i,A.size v.i,A.p v.i,A.prime v.i,A.small v.i,v.u.s,v.q,v.u.x⟩

def step : Step := ⟨⟨v.call,A.odd v.i⟩,v.z⟩

def ticket := (A.page v.i).ticket v.u.s.val v.q.val

def start := (residueBuffer v.u.x,residueBuffer v.z)

def finish := (residueBuffer v.u.x,residueBuffer (v.z +
  (A.b v.i).answer (A.size v.i) v.u.x v.u.s.val v.q.val))

theorem update (A : Score I) : Fast (@R _ A) N (fun v => (v.ticket,v.start,v.step.other)) finish :=
  Step.update.on step

#print axioms update
end Beat
end Score
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
