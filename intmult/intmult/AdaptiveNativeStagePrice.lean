/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeFrameExec

/-!
# Generic price bounds for `FrameStage.localCost`

This module prices stages from `AdaptiveInterchangeFrameExec` against one
shared price function `P`.  The intended downstream use is the
`local_cost` field required for `mainSlotStage S` in
`AdaptiveNativeReserve`: once each constituent sub-stage is shown to cost
at most a task-dependent constant times `P i + 1`, the five-fold sequential
composition (`bankSplit`, `sourceChart`, `predictorRepair`, `pivotStage`,
`destChartRestore`) costs at most one explicit constant times `P i + 1`.

No `AdaptiveNativeReserve` / `AdaptiveInterchangeWorkDraft` import is used;
only the canonical `FrameStage` (`ofBoundedTask`, `seq`, `onLeftTask`,
`localCost`, `mainSlotStage`) from `AdaptiveInterchangeFrameExec`.
-/

namespace AdaptiveTape.StagePrice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeFrameExec

noncomputable section

/-! ## 1. A call-free bounded task priced by a shared price `P` -/

/-- If the time and space of a `BoundedTask` are both bounded pointwise by
one shared price `P`, then the lifted `FrameStage.ofBoundedTask` has
`localCost ≤ C * (P i + 1)` for an explicit constant `C = 3 * C₀`, where
`C₀` is the constant produced by `FrameStage.ofBoundedTask_localCost` for
this task. -/
theorem ofBoundedTask_localCost_le_price {I : Type*} {time space : I → ℕ}
    {input output : I → Tree} (h : BoundedTask time space input output)
    (P : I → ℕ) (htime : ∀ i, time i ≤ P i) (hspace : ∀ i, space i ≤ P i) :
    ∃ C : ℕ, ∀ i, (FrameStage.ofBoundedTask h).localCost i ≤ C * (P i + 1) := by
  obtain ⟨C₀, hC₀⟩ := FrameStage.ofBoundedTask_localCost h
  refine ⟨3 * C₀, fun i => ?_⟩
  have hbound : time i + space i + 1 ≤ 3 * (P i + 1) := by
    have a := htime i
    have b := hspace i
    omega
  calc (FrameStage.ofBoundedTask h).localCost i
      ≤ C₀ * (time i + space i + 1) := hC₀ i
    _ ≤ C₀ * (3 * (P i + 1)) := Nat.mul_le_mul_left C₀ hbound
    _ = (3 * C₀) * (P i + 1) := by ring

/-- Variant in which the shared price is the packet volume `+ 1` of a wide
packet: if `time i, space i ≤ AdaptivePacketDirect.volume i.1`, the lifted
stage costs `≤ C * volume i.1 + 1` with an explicit task-dependent `C`. -/
theorem ofBoundedTask_localCost_le_volume {cutoff : ℕ} {time space : WidePacket cutoff → ℕ}
    {input output : WidePacket cutoff → Tree}
    (h : BoundedTask time space input output)
    (htime : ∀ i, time i ≤ AdaptivePacketDirect.volume i.1)
    (hspace : ∀ i, space i ≤ AdaptivePacketDirect.volume i.1) :
    ∃ C : ℕ, ∀ i, (FrameStage.ofBoundedTask h).localCost i ≤
      C * (AdaptivePacketDirect.volume i.1 + 1) :=
  ofBoundedTask_localCost_le_price h (fun i => AdaptivePacketDirect.volume i.1) htime hspace

/-! ## 2. `onLeftTask` priced by a shared price `P` -/

/-- If the time and space of a `BoundedTask` and the counts of the left
input, left output and parked right component are all bounded pointwise by
one shared price `P`, then `FrameStage.onLeftTask` has
`localCost ≤ C * (P i + 1)` for an explicit constant
`C = 3 * C₀ + 10`, where `C₀` comes from
`FrameStage.onLeftTask_localCost`. -/
theorem onLeftTask_localCost_le_price {I : Type*} {time space : I → ℕ}
    {a a' b : I → Tree} (h : BoundedTask time space a a')
    (P : I → ℕ)
    (htime : ∀ i, time i ≤ P i) (hspace : ∀ i, space i ≤ P i)
    (ha : ∀ i, (a i).count ≤ P i) (ha' : ∀ i, (a' i).count ≤ P i)
    (hb : ∀ i, (b i).count ≤ P i) :
    ∃ C : ℕ, ∀ i, (FrameStage.onLeftTask (b := b) h).localCost i ≤ C * (P i + 1) := by
  obtain ⟨C₀, hC₀⟩ := FrameStage.onLeftTask_localCost (b := b) h
  refine ⟨3 * C₀ + 10, fun i => ?_⟩
  have hts : time i + space i + 1 ≤ 3 * (P i + 1) := by
    have x := htime i
    have y := hspace i
    omega
  have hmain : C₀ * (time i + space i + 1) ≤ C₀ * (3 * (P i + 1)) :=
    Nat.mul_le_mul_left C₀ hts
  have hcounts : (a i).count + (a' i).count + (b i).count + 7 ≤ 10 * (P i + 1) := by
    have x := ha i
    have y := ha' i
    have z := hb i
    omega
  have heq : (3 * C₀ + 10) * (P i + 1) = C₀ * (3 * (P i + 1)) + 10 * (P i + 1) := by ring
  calc (FrameStage.onLeftTask (b := b) h).localCost i
      ≤ C₀ * (time i + space i + 1) + (a i).count + (a' i).count + (b i).count + 7 := hC₀ i
    _ ≤ C₀ * (3 * (P i + 1)) + 10 * (P i + 1) := by omega
    _ = (3 * C₀ + 10) * (P i + 1) := heq.symm

/-! ## 3. Sequential composition priced by a shared price `P` -/

/-- Sequential composition adds the two price constants (plus `2` for the
join bookkeeping already present in `FrameStage.seq_localCost`). -/
theorem seq_localCost_le_price {I : Type*} {a b c : I → Tree}
    (s : FrameStage I a b) (t : FrameStage I b c)
    (P : I → ℕ) {A B : ℕ}
    (hs : ∀ i, s.localCost i ≤ A * (P i + 1))
    (ht : ∀ i, t.localCost i ≤ B * (P i + 1)) :
    ∀ i, (s.seq t).localCost i ≤ (A + B + 2) * (P i + 1) := by
  intro i
  have heq : (A + B + 2) * (P i + 1) = A * (P i + 1) + B * (P i + 1) + 2 * (P i + 1) := by ring
  calc (s.seq t).localCost i
      ≤ s.localCost i + t.localCost i + 2 := FrameStage.seq_localCost s t i
    _ ≤ A * (P i + 1) + B * (P i + 1) + 2 := by
        have x := hs i
        have y := ht i
        omega
    _ ≤ (A + B + 2) * (P i + 1) := by rw [heq]; omega

/-- Five-fold sequential composition: the constants add, plus `2` per join. -/
theorem seq5_localCost_le_price {I : Type*} {a b c d e f : I → Tree}
    (s₁ : FrameStage I a b) (s₂ : FrameStage I b c) (s₃ : FrameStage I c d)
    (s₄ : FrameStage I d e) (s₅ : FrameStage I e f)
    (P : I → ℕ) {A₁ A₂ A₃ A₄ A₅ : ℕ}
    (h₁ : ∀ i, s₁.localCost i ≤ A₁ * (P i + 1))
    (h₂ : ∀ i, s₂.localCost i ≤ A₂ * (P i + 1))
    (h₃ : ∀ i, s₃.localCost i ≤ A₃ * (P i + 1))
    (h₄ : ∀ i, s₄.localCost i ≤ A₄ * (P i + 1))
    (h₅ : ∀ i, s₅.localCost i ≤ A₅ * (P i + 1)) :
    ∃ C : ℕ, ∀ i, (s₁.seq (s₂.seq (s₃.seq (s₄.seq s₅)))).localCost i ≤ C * (P i + 1) := by
  have h45 := seq_localCost_le_price s₄ s₅ P h₄ h₅
  have h345 := seq_localCost_le_price s₃ (s₄.seq s₅) P h₃ h45
  have h2345 := seq_localCost_le_price s₂ (s₃.seq (s₄.seq s₅)) P h₂ h345
  have hall := seq_localCost_le_price s₁ (s₂.seq (s₃.seq (s₄.seq s₅))) P h₁ h2345
  exact ⟨A₁ + A₂ + A₃ + A₄ + A₅ + 8, fun i => (hall i).trans (by
    apply Nat.mul_le_mul_right
    omega)⟩

/-! ## 4. The five-stage sequential composition of bounded tasks -/

/-- A five-stage pipeline whose stages are all `FrameStage.ofBoundedTask`
lifts of tasks with time/space bounded by the shared price `P` costs
`≤ C * (P i + 1)`, with `C` the sum of the five explicit task constants
`3 * Cₖ` plus `8` for the four joins. -/
theorem seq5_ofBoundedTask_localCost_le_price {I : Type*}
    {t₁ t₂ t₃ t₄ t₅ u₁ u₂ u₃ u₄ u₅ : I → ℕ}
    {a b c d e f : I → Tree}
    (h₁ : BoundedTask t₁ u₁ a b) (h₂ : BoundedTask t₂ u₂ b c)
    (h₃ : BoundedTask t₃ u₃ c d) (h₄ : BoundedTask t₄ u₄ d e)
    (h₅ : BoundedTask t₅ u₅ e f)
    (P : I → ℕ)
    (ht₁ : ∀ i, t₁ i ≤ P i) (hu₁ : ∀ i, u₁ i ≤ P i)
    (ht₂ : ∀ i, t₂ i ≤ P i) (hu₂ : ∀ i, u₂ i ≤ P i)
    (ht₃ : ∀ i, t₃ i ≤ P i) (hu₃ : ∀ i, u₃ i ≤ P i)
    (ht₄ : ∀ i, t₄ i ≤ P i) (hu₄ : ∀ i, u₄ i ≤ P i)
    (ht₅ : ∀ i, t₅ i ≤ P i) (hu₅ : ∀ i, u₅ i ≤ P i) :
    ∃ C : ℕ, ∀ i,
      ((FrameStage.ofBoundedTask h₁).seq
        ((FrameStage.ofBoundedTask h₂).seq
          ((FrameStage.ofBoundedTask h₃).seq
            ((FrameStage.ofBoundedTask h₄).seq
              (FrameStage.ofBoundedTask h₅))))).localCost i ≤ C * (P i + 1) := by
  obtain ⟨C₁, hC₁⟩ := ofBoundedTask_localCost_le_price h₁ P ht₁ hu₁
  obtain ⟨C₂, hC₂⟩ := ofBoundedTask_localCost_le_price h₂ P ht₂ hu₂
  obtain ⟨C₃, hC₃⟩ := ofBoundedTask_localCost_le_price h₃ P ht₃ hu₃
  obtain ⟨C₄, hC₄⟩ := ofBoundedTask_localCost_le_price h₄ P ht₄ hu₄
  obtain ⟨C₅, hC₅⟩ := ofBoundedTask_localCost_le_price h₅ P ht₅ hu₅
  obtain ⟨C, hC⟩ := seq5_localCost_le_price
    (FrameStage.ofBoundedTask h₁) (FrameStage.ofBoundedTask h₂)
    (FrameStage.ofBoundedTask h₃) (FrameStage.ofBoundedTask h₄)
    (FrameStage.ofBoundedTask h₅) P hC₁ hC₂ hC₃ hC₄ hC₅
  exact ⟨C, hC⟩

/-! ## 5. Target: `mainSlotStage S` priced by a shared price `P` -/

/-- If each of the five constituent stages of `mainSlotStage S`
(`bankSplit`, `sourceChart`, `predictorRepair`, `pivotStage`,
`destChartRestore`) costs at most a constant times `P i + 1`, then
`(mainSlotStage S).localCost i ≤ C * (P i + 1)` for the explicit constant
`C = A₁ + A₂ + A₃ + A₄ + A₅ + 8`.  This is the exact shape needed to supply
the `local_cost` field of `MainSlotCertificate` in
`AdaptiveNativeReserve`, with `P` instantiated downstream by
`packetVolume i.1 * (2 + packetLogWidth i.1)^logDeg *
interchangeArity parameter i.1.n^arityDeg * …` (as a natural `P`). -/
theorem mainSlotStage_localCost_le_price (S : WideStageData)
    (P : WidePacket S.cutoff → ℕ) {A₁ A₂ A₃ A₄ A₅ : ℕ}
    (h₁ : ∀ i, S.bankSplit.localCost i ≤ A₁ * (P i + 1))
    (h₂ : ∀ i, S.sourceChart.localCost i ≤ A₂ * (P i + 1))
    (h₃ : ∀ i, S.predictorRepair.localCost i ≤ A₃ * (P i + 1))
    (h₄ : ∀ i, S.pivotStage.localCost i ≤ A₄ * (P i + 1))
    (h₅ : ∀ i, S.destChartRestore.localCost i ≤ A₅ * (P i + 1)) :
    ∃ C : ℕ, ∀ i, (mainSlotStage S).localCost i ≤ C * (P i + 1) := by
  obtain ⟨C, hC⟩ := seq5_localCost_le_price
    S.bankSplit S.sourceChart S.predictorRepair S.pivotStage S.destChartRestore
    P h₁ h₂ h₃ h₄ h₅
  exact ⟨C, hC⟩

/-- Real-cast form of `mainSlotStage_localCost_le_price`, matching the
`((mainSlotStage F.base).localCost i : ℝ) ≤ …` shape of
`MainSlotCertificate.local_cost` in `AdaptiveNativeReserve`. -/
theorem mainSlotStage_localCost_real (S : WideStageData)
    (P : WidePacket S.cutoff → ℕ) {A₁ A₂ A₃ A₄ A₅ : ℕ}
    (h₁ : ∀ i, S.bankSplit.localCost i ≤ A₁ * (P i + 1))
    (h₂ : ∀ i, S.sourceChart.localCost i ≤ A₂ * (P i + 1))
    (h₃ : ∀ i, S.predictorRepair.localCost i ≤ A₃ * (P i + 1))
    (h₄ : ∀ i, S.pivotStage.localCost i ≤ A₄ * (P i + 1))
    (h₅ : ∀ i, S.destChartRestore.localCost i ≤ A₅ * (P i + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ((mainSlotStage S).localCost i : ℝ) ≤ C * ((P i + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := mainSlotStage_localCost_le_price S P h₁ h₂ h₃ h₄ h₅
  refine ⟨(C : ℝ), by positivity, fun i => ?_⟩
  have h := hC i
  have hcast : (((mainSlotStage S).localCost i : ℕ) : ℝ) ≤ ((C * (P i + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul] at hcast
  exact hcast

end

#print axioms ofBoundedTask_localCost_le_price
#print axioms onLeftTask_localCost_le_price
#print axioms seq_localCost_le_price
#print axioms seq5_localCost_le_price
#print axioms seq5_ofBoundedTask_localCost_le_price
#print axioms mainSlotStage_localCost_le_price
#print axioms mainSlotStage_localCost_real

end AdaptiveTape.StagePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
