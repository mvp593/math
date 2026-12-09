/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.MovedCaps
public import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

/-!
# Moved column caps (G31): the unit checks of block 00

Each theorem `Vn_mv` is `finMv Vn m0 m1 cap0n cap1n cap2n = true`: the exact moved polynomials of the three
caps C0, C1, C2 (packed Horner, shifts, rounding) added to the unit's `Q`, `E`, with the logarithm items.
-/

namespace CatalanMeasure.GenD.Signed.RouteI.ColCert.Moved

theorem V1_mv : finMv V1 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V2_mv : finMv V2 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V3_mv : finMv V3 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V4_mv : finMv V4 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V5_mv : finMv V5 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V6_mv : finMv V6 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V7_mv : finMv V7 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V8_mv : finMv V8 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V9_mv : finMv V9 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V10_mv : finMv V10 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V11_mv : finMv V11 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V12_mv : finMv V12 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V13_mv : finMv V13 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V14_mv : finMv V14 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V15_mv : finMv V15 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V16_mv : finMv V16 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V17_mv : finMv V17 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V18_mv : finMv V18 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V19_mv : finMv V19 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V20_mv : finMv V20 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V21_mv : finMv V21 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V22_mv : finMv V22 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V23_mv : finMv V23 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V24_mv : finMv V24 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V25_mv : finMv V25 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V26_mv : finMv V26 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V27_mv : finMv V27 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V28_mv : finMv V28 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V29_mv : finMv V29 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V30_mv : finMv V30 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem V0_mv : finMv V0 m0 m1 cap0n cap1n cap2n = true := by
  -- kcost: 2.4 s measured per unit (one unit, 3 caps), 8 Nov
  decide +kernel

theorem L0_mv : ∀ u ∈ L0, finMv u m0 m1 cap0n cap1n cap2n = true :=
  List.forall_mem_cons.2 ⟨V1_mv, List.forall_mem_cons.2 ⟨V2_mv, List.forall_mem_cons.2 ⟨V3_mv, List.forall_mem_cons.2 ⟨V4_mv, List.forall_mem_cons.2 ⟨V5_mv, List.forall_mem_cons.2 ⟨V6_mv, List.forall_mem_cons.2 ⟨V7_mv, List.forall_mem_cons.2 ⟨V8_mv, List.forall_mem_cons.2 ⟨V9_mv, List.forall_mem_cons.2 ⟨V10_mv, List.forall_mem_cons.2 ⟨V11_mv, List.forall_mem_cons.2 ⟨V12_mv, List.forall_mem_cons.2 ⟨V13_mv, List.forall_mem_cons.2 ⟨V14_mv, List.forall_mem_cons.2 ⟨V15_mv, List.forall_mem_cons.2 ⟨V16_mv, List.forall_mem_cons.2 ⟨V17_mv, List.forall_mem_cons.2 ⟨V18_mv, List.forall_mem_cons.2 ⟨V19_mv, List.forall_mem_cons.2 ⟨V20_mv, List.forall_mem_cons.2 ⟨V21_mv, List.forall_mem_cons.2 ⟨V22_mv, List.forall_mem_cons.2 ⟨V23_mv, List.forall_mem_cons.2 ⟨V24_mv, List.forall_mem_cons.2 ⟨V25_mv, List.forall_mem_cons.2 ⟨V26_mv, List.forall_mem_cons.2 ⟨V27_mv, List.forall_mem_cons.2 ⟨V28_mv, List.forall_mem_cons.2 ⟨V29_mv, List.forall_mem_cons.2 ⟨V30_mv, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end CatalanMeasure.GenD.Signed.RouteI.ColCert.Moved
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
