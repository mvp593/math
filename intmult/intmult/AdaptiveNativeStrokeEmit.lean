/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAtlas
import AdaptiveNativeStrokeShear

namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute StageScript
open StrokeShear
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
variable {p k m : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ)

/-- Keep the script field transparent when changing the fee index. -/
private def quoted {F : Addr p k (2^f) m → Addr p k (2^f) m}
    (s : Script F (Compiles.cap p k) (limit p k)) :
    Script F (Compiles.cap p k * 1) (limit p k) :=
  s.retarget rfl (by rw [mul_one]) le_rfl

/-- Compile each route instruction on the actual pinned diagram, bounding
both the charged exchanges and the complete (including free) script. -/
def compile (u : AstraPivot.Op p k m) : Script ⇑(Pin.route hp k m f u)
    (Compiles.cap p k * quote u) (limit p k) := by
  let c := (p : ZMod (2^f))⁻¹
  let hr (b : Key k (Fact.out : p.Prime).pos) := StrokeScript.chart (m := m) c (prime_unit hp f) b
  let single (j : Fin m) (s : Bool) (v : Lbl p k) :=
    (solo c (Fact.out : p.Prime).pos j s v).retarget rfl
      (show 4*width p k+1 ≤ Compiles.cap p k by unfold width Compiles.cap; omega)
      (show 6*width p k+2 ≤ limit p k by unfold limit; omega)
  cases u
  case idle => exact Script.empty.retarget rfl le_rfl (Nat.zero_le _)
  case prepare e => exact quoted f ((hr _).prep (point e))
  case restore e => exact quoted f ((hr _).prep (point e)).reverse
  case align j e =>
    exact ⟨alignGates hp j e,alignGates_run_fun hp j e,
      (alignGates_trace_length hp j e).le,(alignGates_length hp j e).le.trans (by unfold limit; omega)⟩
  case unalign j e =>
    exact ⟨unalignGates hp j e,unalignGates_run_fun hp j e,
      (unalignGates_trace_length hp j e).le,(unalignGates_length hp j e).le.trans (by unfold limit; omega)⟩
  case gather j t =>
    rcases t with ⟨i,_|b⟩
    · exact quoted f (single j false _)
    · exact quoted f ((hr b).common j)
  case distribute j t =>
    rcases t with ⟨i,_|b⟩
    · exact quoted f (single j true _).reverse
    · exact quoted f ((hr b).common j).reverse

theorem read (u : AstraPivot.Op p k m) (x : Addr p k (2^f) m) :
    Gate.run (Gate.back (compile hp f u).code) x = (Pin.route hp k m f u).symm x :=
  congrFun (compile hp f u).reverse.acts x

#print axioms compile
#print axioms read
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
