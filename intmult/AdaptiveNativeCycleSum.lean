/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleBridge
import AdaptiveNativeCycleExtend
import AdaptiveNativeCycleRestrict
import AdaptiveNativeCyclePad
import AdaptiveNativeCycleRep
import AdaptiveNativeCycleStage
import AdaptiveNativeCyclePhase
import AdaptiveNativeGatePhase

namespace AdaptiveTape.NativeCycle
open NativeLarge
open scoped TensorProduct
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {p h e b : ℕ}

theorem full_cycle {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [NeZero b] {l : List (Module.End R M)} {a : R} (hl : Cycles l a)
    (hsize : l.length ≤ b) (i : ZMod b) :
    cyclicProduct (stages (b := b) l) b i = a • 1 := by
  have hc := cycles_cyclicProduct (cycles_padded hl b) (length_padded l hsize) i
  rwa [stages_padded] at hc

theorem sum_clock {M : Type} [AddCommGroup M] [Module (CycloRing h p) M]
    (hp : p.Prime) (hh : 0 < h) (hcop : Nat.Coprime h p) (hb : b = h * p ^ e)
    {l r : List (Module.End (CycloRing h p) M)} {a c : CycloRing h p}
    (hl : Cycles l a) (hr : Cycles r c) (hlb : l.length ≤ b) (hrb : r.length ≤ b)
    (hc : ∀ x ∈ l, ∀ y ∈ r, Commute x y) :
    Cycles (clockList (b := b) (cycloRoot h p) l r) (a+c) := by
  subst b
  letI : NeZero (h * p ^ e) := ⟨(Nat.mul_pos hh (pow_pos hp.pos e)).ne'⟩
  apply Cycles.replicate
  cases subsingleton_or_nontrivial M with
  | inl hM => exact Subsingleton.elim _ _
  | inr hM =>
    exact sumAdvance_cyclotomic hp hh hcop a c _ _
      (fun i j => (commute_stages l r hc i j).symm)
      (full_cycle hl hlb) (full_cycle hr hrb)

variable [Fact p.Prime] {N : Type} [AddCommGroup N] [Module (ZMod p) N]

/-- Each sum occurrence adds only its own two cyclic indices and its
cyclotomic basis digit. Children act on the same data by scalar extension. -/
def sumList (p b : ℕ) [Fact p.Prime] {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    (l r : List (Module.End (ZMod p) N)) :=
  let h := strippedRadix p b
  let ext := fun f : Module.End (ZMod p) N => LinearMap.baseChange (CycloRing h p) f
  (clockList (b := b) (cycloRoot h p) (l.map ext) (r.map ext)).map
    (fun f => LinearMap.restrictScalars (ZMod p) f)

theorem cycles_sumList {l r : List (Module.End (ZMod p) N)} {a c : ZMod p}
    (hb : 0 < b) (hl : Cycles l a) (hr : Cycles r c)
    (hlb : l.length ≤ b) (hrb : r.length ≤ b)
    (hc : ∀ x ∈ l, ∀ y ∈ r, Commute x y) :
    Cycles (sumList p b l r) (a+c) := by
  have hp : p.Prime := Fact.out
  obtain ⟨he,hh,hcop,_⟩ := phaseRadix_package hp hb
  unfold sumList
  apply Cycles.restrictScalars
  rw [map_add]
  apply sum_clock hp hh hcop.symm he (hl.baseChange (S := CycloRing (strippedRadix p b) p))
    (hr.baseChange (S := CycloRing (strippedRadix p b) p)) (by simpa using hlb) (by simpa using hrb)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact baseChange_commute (hc u hu v hv)

#print axioms full_cycle
#print axioms sum_clock
#print axioms cycles_sumList
end
end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
