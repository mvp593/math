/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotLegal
import AdaptiveNativeAstraPivotPosition

/-! The script for every move of the literal stage, not just the
singleton query. Its charged trace counts individual slot interchanges. -/
namespace AdaptiveTape.AstraPivot.Pin
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute StageScript Compiles
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ}
section
variable [NeZero n] (c : ZMod n) (k m : ℕ) (hp : 0 < p)
def atlas (hc : c * p = 1) :
    Layout (hammingRectangle (k := k) (hp := hp)) (Fin m) (Addr p k n m) where
  S j v := onPair j (singleton hp c false v)
  T j v := onPair j (singleton hp c true v)
  C j r := onPair j (diagram c r hc).common
  prepareSrc e := onBanks ((diagram c e.2.1 hc).prep (point e))
  prepareDst e := onBanks ((diagram c e.2.1 hc).prep (point e))
  localSrc j e := onPair j (Relative.shear ((diagram c e.2.1 hc).rel (point e)))
  localDst j e := onPair j (Relative.shear ((diagram c e.2.1 hc).rel (point e)))
  source_triangle j e := by
    rw [← onPair_banks j,onPair_trans,onPair_trans,(diagram c e.2.1 hc).squares]; rfl
  target_triangle j e := by
    rw [← onPair_banks j,onPair_trans,onPair_trans,(diagram c e.2.1 hc).squares]; rfl

end
variable [Fact p.Prime] (hp : 2 < p) (f : ℕ)

abbrev charts (hp : 2 < p) (k m f : ℕ) :=
  atlas (p : ZMod (2^f))⁻¹ k m (Fact.out : p.Prime).pos (prime_unit hp f)

def route (hp : 2 < p) (k m f : ℕ) : Op p k m → Equiv.Perm (Addr p k (2^f) m) :=
  (charts hp k m f).perm

theorem feasible (u : Op p k m) : Compiles ⇑(route hp k m f u) (cap p k * quote u) := by
  let c := (p : ZMod (2^f))⁻¹
  have hr (b : Key k (Fact.out : p.Prime).pos) := legal (m := m) c (prime_unit hp f) b
  have hs (j : Fin m) (s : Bool) (v : Lbl p k) := (singleton_ok j (Fact.out : p.Prime).pos c s v).weaken
    (show 4*Fintype.card (Axis p k)+1 ≤ cap p k by unfold cap; omega)
  cases u <;> simp only [quote,mul_zero,mul_one]
  case idle => exact Compiles.idle
  case prepare e => exact (hr _).prep (point e)
  case restore e => exact ((hr _).prep (point e)).backward
  case align j e => exact shear_ok j _
  case unalign j e => exact (shear_ok j _).backward
  case gather j t =>
    rcases t with ⟨i,_|b⟩
    · exact hs j false _
    · exact (hr b).common j
  case distribute j t =>
    rcases t with ⟨i,_|b⟩
    · exact (hs j true _).backward
    · exact ((hr b).common j).backward

def emit (hp : 2 < p) (f : ℕ) (u : Op p k m) : List (Gate p k (2^f) m) :=
  Classical.choose (feasible hp f u)

theorem act (u : Op p k m) : Gate.run (emit hp f u) = ⇑(route hp k m f u) :=
  (Classical.choose_spec (feasible hp f u)).1

def charge (hp : 2 < p) (f : ℕ) (u : Op p k m) := (Gate.trace (emit hp f u)).length

theorem charge_le (u : Op p k m) : charge hp f u ≤ cap p k * quote u :=
  (Classical.choose_spec (feasible hp f u)).2
end
#print axioms feasible
#print axioms act
#print axioms charge_le
end AdaptiveTape.AstraPivot.Pin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
