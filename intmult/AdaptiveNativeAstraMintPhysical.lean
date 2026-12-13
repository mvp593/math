/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintCovered
import AdaptiveNativePhysicalActs

/-! Entry at the actual physical RunsSweep boundary. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec NativeFourier
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

def Exposed (parameter : ℕ) (b : WidePacket cutoff → Batch) (n p : WidePacket cutoff → ℕ)
    (hn : ∀ i, (b i).N = n i) (hp : ∀ i, (p i).Prime) (ctx : WidePacket cutoff → Radices.Meta) :=
  ∀ x : (i : WidePacket cutoff) → Fin (n i) → ZMod (p i),
    ∃ s : FrameStage _ (fun i => let _ : Fact (p i).Prime := ⟨hp i⟩; send (ctx i,residueBuffer (x i)))
      (fun i => let _ : Fact (p i).Prime := ⟨hp i⟩; send (residueBuffer ((b i).sweep (hn i) (x i)))),
    Nonempty (FieldMeter s parameter)

theorem exposed (A : Score (WidePacket cutoff)) (h : A.Covered parameter) :
    Exposed parameter A.b A.n A.p A.size A.prime A.context := h

theorem expose_mk (b : WidePacket cutoff → Batch) (n p : WidePacket cutoff → ℕ)
    (hn : ∀ i, (b i).N = n i) (hp : ∀ i, (p i).Prime) (ho : ∀ i, p i % 2 = 1)
    (hs : ∀ i, p i ≤ 2 + (b i).m) (ctx : WidePacket cutoff → Radices.Meta)
    (h : (Score.mk b n p hn hp ho hs ctx).Covered parameter) :
    Exposed parameter b n p hn hp ctx := exposed _ h

theorem view (h : (score H).Covered parameter) :
    Exposed parameter (fun i => (physicalPlan H i).B) (fun i => (destBits H.clock i).length)
      (Batch.modulus parameter) (fun i => (physicalPlan H i).size) (fun i => (modulus_spec parameter i).1)
      H.clock.radices.context :=
  expose_mk (fun i => (plan H i).B) (fun i => (destBits H.clock i).length)
    (fun i => Batch.modulus parameter i) (fun i => (plan H i).size) (fun i => (modulus_spec parameter i).1)
    (score H).odd (score H).small H.clock.radices.context h

theorem direct {c : Clock cutoff parameter} (l : (i : WidePacket cutoff) → NativeFourier.Plan c i)
    (h : Exposed parameter (fun i => (l i).B) (fun i => (destBits c i).length)
      (Batch.modulus parameter) (fun i => (l i).size) (fun i => (modulus_spec parameter i).1)
      c.radices.context) : Plan.RunsSweep l := by
  unfold Exposed at h
  unfold Plan.RunsSweep Executes
  simp only [Plan.stored,Values.stored,Stock.pair,metaStock,Plan.swept,Plan.Family,Radices.Bank]
  exact h

theorem runs (h : (score H).Covered parameter) : Plan.RunsSweep (physicalPlan H) :=
  direct _ (view H h)

theorem physical : ∃ a, ∀ (e : ℕ) {k r : ℕ} (L : Ready k r), a + e ≤ r →
    ∀ t : Score.Stroke (score L) → List Packet,
    (score L).Rows (budget r e) t → (score L).Tariff r t → Plan.RunsSweep (physicalPlan L) := by
  obtain ⟨a,h⟩ := sweep
  exact ⟨a,fun e {_ _} L hr t g p => runs L (h e L hr t g p)⟩

#print axioms physical
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
