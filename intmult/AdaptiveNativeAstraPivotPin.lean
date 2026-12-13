/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotMask

/-! An explicit distinguished coordinate reduces the whole integral
kernel calculation to one masked signed sum. No inverse or matrix search. -/
namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange Pt
noncomputable section
set_option maxHeartbeats 1200000
variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

structure Pin (r : Key k hp) where
  ref : Pt r
  alt : Pt r
  index : Fin (2*p-1)
  visible : ∀ i : Pt r, i.side ≠ ref.side → alt.side = i.side ∧
    hammingDist (alt.lab index) (ref.lab index) = p

namespace Pin

theorem exists_pin (ref : Pt r) : ∃ b : Pin r, b.ref = ref := by
  by_cases h : ∃ i : Pt r, i.side ≠ ref.side
  · obtain ⟨i,hi⟩ := h
    have he := Pt.inner (R := ℤ) i ref
    rw [weight_mark,if_neg hi] at he
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun a =>
      hammingDist (i.lab a) (ref.lab a) = p).card by omega)
    exact ⟨⟨ref,i,a,fun j hj => ⟨by revert hi hj; cases i.side <;> cases ref.side <;>
      cases j.side <;> simp,(Finset.mem_filter.mp ha).2⟩⟩,rfl⟩
  · exact ⟨⟨ref,ref,⟨0,by omega⟩,fun i hi => (h ⟨i,hi⟩).elim⟩,rfl⟩

variable (b : Pin r) {R : Type} [CommRing R]

def z : Axis p k := (b.index,b.ref.lab b.index)

theorem mem : live r b.z := ⟨b.ref,rfl⟩

def unit : Outer p k R := fun a => if a = b.z then 1 else 0

@[simp] theorem at_z : (b.unit : Outer p k R) b.z = 1 := by simp [unit]

@[simp] theorem fix : mask r (b.unit : Outer p k R) = b.unit := by
  funext a; by_cases h : a = b.z
  · subst a; simp [mask_apply,b.mem]
  · simp [mask_apply,unit,h]

theorem get (i : Pt r) : weight i.lab (b.unit : Outer p k R) =
    if i.side = b.ref.side then 0 else 1 := by
  change (∑ a, ∑ u, if hammingDist (i.lab a) u = p then b.unit (a,u) else (0:R)) = _
  rw [Finset.sum_eq_single b.index]
  · rw [Finset.sum_eq_single (b.ref.lab b.index)]
    · by_cases hi : i.side = b.ref.side
      · simp [same i b.ref b.index hi,hi]
      · have h : i.lab b.index ≠ b.ref.lab b.index := by
          intro e; have ht := (b.visible i hi).2
          rw [← e] at ht; exact same b.alt i b.index (b.visible i hi).1 ht
        simp [diff i b.ref b.index hi h,hi,unit,z]
    · intro u _ hu; simp [unit,z,hu]
    · simp
  · intro a _ ha; simp [unit,z,ha]
  · simp

def read : Outer p k R →ₗ[R] R := LinearMap.comp (weight b.alt.lab - weight b.ref.lab) (mask r)

theorem read_eq (x : Outer p k R) : b.read x = weight b.alt.lab (mask r x) - weight b.ref.lab (mask r x) := rfl

@[simp] theorem read_mask (x : Outer p k R) : b.read (mask r x) = b.read x := by simp [read_eq]

theorem read_absent (h : b.alt.side = b.ref.side) (x : Outer p k R) : b.read x = 0 := by
  rw [read_eq,weight_mask _ _ h,sub_self]

theorem read_unit (h : b.alt.side ≠ b.ref.side) : b.read (b.unit : Outer p k R) = 1 := by
  simp [read_eq,get,h]

def project : Module.End R (Outer p k R) := mask r - (b.read.smulRight b.unit)

theorem project_eq (x : Outer p k R) : b.project x = mask r x - b.read x • b.unit := rfl

@[simp] theorem mask_project (x : Outer p k R) : mask r (b.project x) = b.project x := by
  simp [project_eq]

@[simp] theorem read_project (x : Outer p k R) : b.read (b.project x) = 0 := by
  by_cases h : b.alt.side = b.ref.side
  · exact b.read_absent h _
  simp [project_eq,b.read_unit h]

theorem idem (x : Outer p k R) : b.project (b.project x) = b.project x := by
  rw [project_eq,mask_project,read_project,zero_smul,sub_zero]

theorem collapse (i : Pt r) (x : Outer p k R) :
    weight i.lab (b.project x) = weight b.ref.lab (b.project x) := by
  rw [← b.mask_project x]
  by_cases h : i.side = b.ref.side
  · exact weight_mask i b.ref h _
  rw [weight_mask i b.alt (b.visible i h).1.symm]
  exact sub_eq_zero.mp (b.read_project x)
end Pin
end
#print axioms Pin.exists_pin
#print axioms Pin.idem
#print axioms Pin.collapse
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
