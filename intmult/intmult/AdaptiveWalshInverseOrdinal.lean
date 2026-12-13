/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseCompensated

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Decode a live degree-row ordinal without using the parked width axis of
the full parent chart. -/
def walshInverseOrdinalDecode (a : ℕ) (s : Shape) (n : ℕ) :
    ℕ × NodeAddress a s × Fin s.suff :=
  (n / s.suff / axisSize a s,
    KernelScaleLayout.address a ((a+1)^(s.level-1))
      (⟨(n / s.suff) % axisSize a s, Nat.mod_lt _ (by positivity)⟩ : Fin (axisSize a s)).val,
    ⟨n % s.suff, Nat.mod_lt _ s.suff_pos⟩)

/-- The decoded coordinates reconstruct exactly the original ordinal. -/
theorem walshInverseOrdinalDecode_sound (a : ℕ) (s : Shape) (n : ℕ) :
    rowPos a s (walshInverseOrdinalDecode a s n).1 (walshInverseOrdinalDecode a s n).2.1
      (walshInverseOrdinalDecode a s n).2.2 = n := by
  unfold walshInverseOrdinalDecode rowPos
  let i : Fin (axisSize a s) := ⟨(n / s.suff) % axisSize a s, Nat.mod_lt _ (by positivity)⟩
  change ((n / s.suff / axisSize a s)*axisSize a s +
    (KernelScaleLayout.rank (KernelScaleLayout.address a ((a+1)^(s.level-1)) i)).val)*s.suff + n%s.suff = n
  rw [KernelScaleLayout.rank_address]
  dsimp only [i]
  have h₁ := Nat.mod_add_div (n / s.suff) (axisSize a s)
  have h₂ := Nat.mod_add_div n s.suff
  have h₃ : (n / s.suff / axisSize a s) * axisSize a s + n / s.suff % axisSize a s = n / s.suff := by
    simpa [Nat.mul_comm, Nat.add_comm] using h₁
  rw [h₃]
  simpa [Nat.mul_comm, Nat.add_comm] using h₂

/-- Inverse rows use exactly the same live ordinals as the solver, and the
 decoded group is always inside the live lane. -/
theorem walshInverseOrdinalDecode_group {a W : ℕ} (s : Shape) (hl : 0 < s.level)
    (m : Fin (laneCount a W s)) :
    (walshInverseOrdinalDecode a s m.val).1 < groups W s := by
  have hm : m.val < groups W s * (axisSize a s * s.suff) := by
    have h := m.isLt
    change m.val < groups W s * PhysicalWalshNode.inner (a+1) s at h
    rwa [inner_eq a s hl] at h
  change m.val / s.suff / axisSize a s < groups W s
  have hp : 0 < s.suff * axisSize a s := Nat.mul_pos s.suff_pos (by positivity)
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul hp]
  simpa only [Nat.mul_comm s.suff (axisSize a s)] using hm

/-- Decoding a solver address recovers its group, frequency, and suffix
 in the original order. This is the round trip used by inverse row assembly. -/
@[simp] theorem walshInverseOrdinalDecode_rowPos (a : ℕ) (s : Shape)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    walshInverseOrdinalDecode a s (rowPos a s g u t) = (g,u,t) := by
  let D := walshInverseOrdinalDecode a s (rowPos a s g u t)
  have h : rowPos a s D.1 D.2.1 D.2.2 = rowPos a s g u t :=
    walshInverseOrdinalDecode_sound a s _
  have hg : D.1 = g := by
    have hu := congrArg (fun n => n / (axisSize a s * s.suff)) h
    simpa only [rowPos_group_block] using hu
  have ht : D.2.2 = t := by
    apply Fin.ext
    have hu := congrArg (fun n => n % s.suff) h
    simpa only [rowPos_suffix_fixed] using hu
  have hu : D.2.1 = u := by
    have he := congrArg ((PhysicalWalshNode.coords a 1).coord s) h
    simp only [walshAxis_decode] at he
    change D.2.1 = u at he
    exact he
  exact Prod.ext hg (Prod.ext hu ht)

#print axioms walshInverseOrdinalDecode_rowPos
#print axioms walshInverseOrdinalDecode_sound
#print axioms walshInverseOrdinalDecode_group
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
