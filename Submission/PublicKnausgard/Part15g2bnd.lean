/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2len
section Src_Distinct67_WPF_RunX6cbnd
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem bp_bound : bpList.all (fun it => Nat.ble (Int.natAbs (Int.subNatNat it.2 OVB)) (Nat.shiftLeft 1 2376)) = true := by decide +kernel
theorem bp_valuelow : ∀ x ∈ bpList, OVB ≤ x.2 + 2^2376 := by
  intro x hx
  have h := bp_bound
  simp only [List.all_eq_true] at h
  have hx2 := h x hx
  have hle : Int.natAbs (Int.subNatNat x.2 OVB) ≤ Nat.shiftLeft 1 2376 := Nat.le_of_ble_eq_true hx2
  rw [subNatNat_eq_sub] at hle
  have h2376 : Nat.shiftLeft 1 2376 = 2^2376 := Nat.one_shiftLeft 2376
  rw [h2376] at hle
  have hval : (x.2 : Int) - (OVB : Int) ≥ -(2^2376 : Int) := by
    have habs : Int.natAbs ((x.2 : Int) - (OVB : Int)) ≤ 2^2376 := hle
    cases hcase : (x.2 : Int) - (OVB : Int) with
    | ofNat m =>
      have habs2 : m ≤ 2^2376 := by
        have h2 : Int.natAbs (Int.ofNat m) = m := rfl
        rw [hcase] at habs
        exact habs
      have hnn : (0:Int) ≤ (2^2376 : Nat) := Int.natCast_nonneg _
      have hm : ((x.2 : Int) - (OVB : Int)) = (m : Int) := by rw [hcase]; rfl
      omega
    | negSucc m =>
      have habs2 : m + 1 ≤ 2^2376 := by
        rw [hcase] at habs
        exact habs
      have hm : ((x.2 : Int) - (OVB : Int)) = Int.negSucc m := by rw [hcase]
      have hcast : (Int.negSucc m : Int) = -((m : Int) + 1) := by rw [Int.negSucc_eq]
      omega
  have hx2' : (x.2 : Int) ≥ (OVB : Int) - (2^2376 : Int) := by omega
  have hcast : ((x.2 + 2^2376 : Nat) : Int) ≥ (OVB : Int) := by
    push_cast
    omega
  exact_mod_cast hcast

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6cbnd
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
