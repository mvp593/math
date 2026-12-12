/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColInner
import Submission.Astra.ColTail

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 CapFields CapSourceData ColCert.Moved
open RowCertMoved (movSeq)
open OAI.InternalCatalan

/-! Reassemble near nodes, keeping all other parts of the moved field
bound from `ColCert.MovedCore` unchanged. -/

def nearE (M : ℤ) (δ : ℕ) (L i : ℤ) (es : Nodes) :=
  outside M δ es + inside M δ L i (close M δ es)

def newE (u : UnitD) (L i : ℤ) := fixed u + inside u.M u.δ L i (close u.M u.δ u.near)

theorem near_up (M : ℤ) (δ : ℕ) {z : ℝ} (hz : |z| ≤ 1) {L i : ℤ} (hl : Box L i z) :
    ∀ es : Nodes, nsOK M δ es = true →
      2 * nsum es (((M : ℝ) + δ * z) / Lam) ≤
        (evalZ (nsQ 2 M δ es) z + nearE M δ L i es) / 2 ^ 64
  | [], _ => by simp [nsum,nsQ,nearE,outside,inside,close,evalZ]
  | e :: es, h => by
    simp only [nsOK, Bool.and_eq_true] at h
    have ih := near_up M δ hz hl es h.2
    have e1 : (e.2 : ℝ) / Lam - ((M : ℝ) + δ * z) / Lam = (((e.2 - M : ℤ) : ℝ) - δ * z) / Lam := by
      push_cast; ring
    have e2 : nsum (e :: es) (((M : ℝ) + δ * z) / Lam) =
        wv e.1 * Fv ((e.2 : ℝ) / Lam - ((M : ℝ) + δ * z) / Lam) + nsum es (((M : ℝ) + δ * z) / Lam) := by
      simp [nsum]
    rw [e2, e1, mul_add]
    simp only [nsQ,evalZ_addL]
    have e3 : (2 : ℝ) * (wv e.1 * Fv ((((e.2 - M : ℤ) : ℝ) - δ * z) / Lam)) =
        ((2 * e.1.1 : ℤ) : ℝ) / e.1.2 * Fv ((((e.2 - M : ℤ) : ℝ) - δ * z) / Lam) := by
      simp only [wv]; push_cast; ring
    rw [e3]
    have he := h.1
    by_cases hc : 2*(δ:ℤ) ≤ |e.2-M|
    · rw [nOK, if_pos hc] at he
      have hu := tail_up (n := 2*e.1.1) he hz
      simp only [nQ,if_pos hc,nearE,outside,close,List.filter_cons,decide_eq_true_eq,if_neg (not_lt.mpr hc)] at ih ⊢
      push_cast at hu ih ⊢; linarith
    · rw [nOK, if_neg hc] at he
      have hu := inner_up (n := 2*e.1.1) he hz hl
      simp only [nQ,if_neg hc,nearE,outside,close,List.filter_cons,decide_eq_true_eq,if_pos (not_le.mp hc),inside] at ih ⊢
      push_cast at hu ih ⊢; linarith

set_option maxHeartbeats 800000 in
theorem unit_sliced {u : UnitD} (hu : UnitV' u) {z : ℝ} (hz : |z| ≤ 1) {L i : ℤ} (hl : Box L i z) (h0 : 0 < (u.M : ℝ) + u.δ * z)
    (h1 : (u.M : ℝ) + u.δ * z < Lam) :
    capSource.colField 0 (((u.M : ℝ) + u.δ * z) / Lam) ≤
      (evalZ u.Q z + (newE u L i : ℝ) + (LqI : ℝ)) / 2 ^ 64 := by
  obtain ⟨hok, hc0, hc1, hcr⟩ := hu
  simp only [UnitD.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, tr⟩, hn⟩, hn1⟩, hδ⟩, a0⟩, a1⟩, ar⟩, hct⟩, hns⟩, hleft⟩, hr⟩ := hok
  have T0 := tile_up col0 2 Tc u.M u.δ Tc_pos hz u.c0 0 u.n0 t0 hc0 a0
  have T1 := tile_up col0 2 Tc u.M u.δ Tc_pos hz u.c1 u.n1 lenC t1 hc1 a1
  have T2 := near_up u.M u.δ hz hl u.near hns
  have T3 := tile_up row0 (-1) Trw (2 * u.M) (2 * u.δ) Trw_pos hz u.rw 0 lenR tr hcr ar
  have T4 := lQ_up u hleft hz h0
  have T5 := rQ_up u hr hz h1
  set y : ℝ := ((u.M : ℝ) + u.δ * z) / Lam with hy
  have e3 : ((((2 * u.M : ℤ) : ℝ)) + ((2 * u.δ : ℕ) : ℝ) * z) / Lam = 2 * y := by
    rw [hy]; push_cast; ring
  rw [e3, seg_full row0_len] at T3
  rw [← near_pot u hct] at T2
  have hsp : col0 = seg col0 0 u.n0 ++ (seg col0 u.n0 u.n1 ++ seg col0 u.n1 lenC) := by
    rw [seg_append col0 hn hn1, seg_append col0 (Nat.zero_le _) (hn.trans hn1), seg_full col0_len]
  have hcol : potL (capSource.refCol 0) y = potL ((seg col0 0 u.n0).map (mkCell 1 Tc)) y +
      (potL ((seg col0 u.n0 u.n1).map (mkCell 1 Tc)) y +
        potL ((seg col0 u.n1 lenC).map (mkCell 1 Tc)) y) := by
    rw [refCol0]
    conv_lhs => rw [hsp]
    rw [List.map_append, List.map_append, potL_append, potL_append]
  have hrow : potL (capSource.refRow 0) (2 * y) = potL (row0.map (mkCell 1 Trw)) (2 * y) := by
    rw [refRow0]
  have hLc : ((Lq : ℚ) : ℝ) ≤ physL (capSource.refRow 0) (fun u => Real.log |u|) := L_cert
  have hLq : ((Lq : ℚ) : ℝ) = -6905432 / 10 ^ 7 := by norm_num [Lq]
  rw [hLq] at hLc
  have hLI : (6905432 : ℝ) * 2 ^ 64 / 10 ^ 7 ≤ LqI := by
    have := floor_up (6905432 * 2 ^ 64) (10 ^ 7) (by norm_num)
    unfold LqI
    norm_num at this ⊢
  have hQ : evalZ u.Q z = evalZ (sumQ 2 Tc u.M u.δ u.c0) z + (evalZ (sumQ 2 Tc u.M u.δ u.c1) z +
      (evalZ (nsQ 2 u.M u.δ u.near) z + (evalZ (sumQ (-1) Trw (2 * u.M) (2 * u.δ) u.rw) z +
        (evalZ u.lQ z + evalZ u.rQ z)))) := by
    simp only [UnitD.Q, evalZ_addL]
  have hE : (newE u L i : ℝ) = (sumE 2 Tc u.M u.δ u.c0 : ℝ) + ((sumE 2 Tc u.M u.δ u.c1 : ℝ) +
      ((nearE u.M u.δ L i u.near : ℝ) + ((sumE (-1) Trw (2 * u.M) (2 * u.δ) u.rw : ℝ) +
        ((u.lE : ℝ) + u.rE)))) := by
    simp only [newE, fixed, nearE, UnitD.E]; push_cast; ring
  rw [hQ, hE]
  unfold CapSource.colField
  rw [hcol, hrow]
  push_cast at T0 T1 T2 T3
  have ey : (((u.M : ℝ) + u.δ * z) / Lam) = y := rfl
  have e2 : (((2 : ℝ) * u.M + 2 * u.δ * z) / Lam) = 2 * y := by rw [hy]; ring
  linarith

theorem base_sliced (u : UnitD) (hu : UnitV' u) (m : MvLits) (hb : m.b = bPoly m.ws) (hm : m.ok u = true)
    {z : ℝ} (hz : |z| ≤ 1) {L i : ℤ} (hl : Box L i z) (h0 : 0 < (u.M : ℝ) + u.δ * z) (h1 : (u.M : ℝ) + u.δ * z < Lam) :
    capSource.colField 0 (((u.M : ℝ) + u.δ * z) / Lam) +
        2 * barrierTrialT (movSeq m.ws m.D) (((u.M : ℝ) + u.δ * z) / Lam) ≤
      (evalZ (addL u.Q (m.R u)) z + (newE u L i : ℝ) + (LqI : ℝ) + ((m.R u).length : ℝ)) / 2 ^ 64 := by
  simp only [MvLits.ok, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨hD, hW⟩, hbl⟩, hMd⟩, hbd⟩ := hm
  have h := unit_sliced hu hz hl h0 h1
  have k := k_poly m.ws m.D hD m.W hW m.b hb hbl u.M (u.δ : ℤ) hMd hbd z hz
  have hc : (((u.δ : ℤ)) : ℝ) = (u.δ : ℝ) := by push_cast; rfl
  rw [hc] at k
  unfold MvLits.R MvLits.N
  rw [evalZ_addL]
  have e64 : (0 : ℝ) < 2 ^ 64 := by positivity
  rw [le_div_iff₀ e64] at h ⊢
  nlinarith [h, k]

theorem log_sliced (u : UnitD) (hu : UnitV' u) (m : MvLits) (hb : m.b = bPoly m.ws) (hm : m.ok u = true)
    {cn cd : ℤ} (hg : logOK cn cd (gTz u) (gD u) = true)
    {z : ℝ} (hz : |z| ≤ 1) {L i : ℤ} (hl : Box L i z) (h0 : 0 < (u.M : ℝ) + u.δ * z) (h1 : (u.M : ℝ) + u.δ * z < Lam) :
    capSource.colField 0 (((u.M : ℝ) + u.δ * z) / Lam) +
        2 * barrierTrialT (movSeq m.ws m.D) (((u.M : ℝ) + u.δ * z) / Lam) +
        (cn : ℝ) / cd * Real.log (1 + 3 / 4 * (((u.M : ℝ) + u.δ * z) / Lam)) ≤
      (evalZ (addL (addL u.Q (m.R u)) (gQ cn cd u)) z + (newE u L i : ℝ) + (LqI : ℝ) + ((m.R u).length : ℝ) +
        (gE cn cd u : ℝ)) / 2 ^ 64 := by
  have h := base_sliced u hu m hb hm hz hl h0 h1
  have g := g_up hg hz h0
  rw [evalZ_addL, evalZ_addL]
  rw [evalZ_addL] at h
  linarith [h, g]



#print axioms log_sliced
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
