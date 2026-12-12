/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordData
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
open FreeRowCap0 CapFields.CapSource MarkedSourceBound MarkedSourceTail
theorem credited (G : ℝ → ℝ) (C : Cov) {dP : ℕ} (hdP : 0 < dP) {cl : List ℤ} (hCs : C.s = 39 / 29)
    (hα : C.α = 2) (hβ : C.β = -1) (hCl : C.Cl = cl.map fun d : ℤ => (d : ℚ) / dP) {Bud : ℚ} {t : ℝ}
    (h : C.Phi t + G t ≤ Bud) :
    sumF C.W C.Bs t + G t - 39 / 29 * Real.log (1 + t ^ 2) ≤ rawSum cl 0 (2 * t - 1) / dP + (Bud : ℝ) := by
  unfold Cov.Phi at h
  rw [hCs, hα, hβ, hCl, rawQ_scaled] at h
  push_cast at h
  have e : (2 : ℝ) * t + -1 = 2 * t - 1 := by ring
  rw [e] at h
  linarith

theorem with_pos (G : ℝ → ℝ) {R : OrdHf.RadLit}
    (hR : OrdHf.RadOK R capSource (auxT Sign.pos) (tgt Sign.pos) (sumP (auxT Sign.pos)) 16)
    (hRs : R.s = 1) (C : Cov) {dP : ℕ} (hdP : 0 < dP) {cl : List ℤ} {x0 Bud : ℚ}
    (hW : C.W = R.W) (hBs : C.Bs = R.Bs) (hCs : C.s = 39 / 29) (hα : C.α = 2) (hβ : C.β = -1)
    (hCl : C.Cl = cl.map fun d : ℤ => (d : ℚ) / dP)
    (hsm : ∀ t ∈ Ioc (0 : ℝ) x0, C.Phi t + G t ≤ Bud) (hcv : ∀ t ∈ Icc (x0 : ℝ) 1, C.Phi t + G t ≤ Bud)
    {dom : Set ℝ} (hd : ∀ t ∈ dom, t ∈ Ioc (0 : ℝ) 1) :
    ∀ t ∈ dom, capSource.radialA (Trunc.finite 384) Sign.pos (sgOf Sign.pos * t) + G t -
        39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum cl 0 (2 * t - 1) / dP + ((Bud : ℝ) + ((OrdHf.errS R 16 : ℚ) : ℝ)) := by
  intro t ht
  obtain ⟨t0, t1⟩ := hd t ht
  have hP : C.Phi t + G t ≤ Bud := by
    rcases le_total t (x0 : ℝ) with h | h
    · exact hsm t ⟨t0, h⟩
    · exact hcv t ⟨h, t1⟩
  have a := credited G C hdP hCs hα hβ hCl hP
  have b := radP_le hR hRs t0
  rw [hW, hBs] at a
  simp only [sgOf, one_mul, Rat.cast_zero, zero_mul, add_zero]
  linarith

theorem with_neg (G : ℝ → ℝ) {R : OrdHf.RadLit}
    (hR : OrdHf.RadOK R capSource (auxT Sign.neg) (tgt Sign.neg) (sumP (auxT Sign.neg)) 16)
    (hRs : R.s = -1) {rns : List ℕ} {rb nm : ℕ} (hrn : OrdHf.rnOK R rns rb = true)
    (hf : OrdHf.fbOK R = true) {Dm : List ℤ} (hDm : Dm = OrdHf.truncD R.sh nm (OrdHf.mirF R rns rb 16))
    {Tm : ℤ} (hTm : OrdHf.abs1 ((OrdHf.mirF R rns rb 16).drop nm) = Tm)
    (C : Cov) {dP : ℕ} (hdP : 0 < dP) {cl : List ℤ} {x0 Bud : ℚ}
    (hW : C.W = R.W) (hBs : C.Bs = R.Bs ++ [mBlk Dm]) (hCs : C.s = 39 / 29) (hα : C.α = 2)
    (hβ : C.β = -1) (hCl : C.Cl = cl.map fun d : ℤ => (d : ℚ) / dP)
    (hsm : ∀ t ∈ Ioc (0 : ℝ) x0, C.Phi t + G t ≤ Bud) (hcv : ∀ t ∈ Icc (x0 : ℝ) 1, C.Phi t + G t ≤ Bud)
    {dom : Set ℝ} (hd : ∀ t ∈ dom, t ∈ Ioc (0 : ℝ) 1) :
    ∀ t ∈ dom, capSource.radialA (Trunc.finite 384) Sign.neg (sgOf Sign.neg * t) + G t -
        39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum cl 0 (2 * t - 1) / dP + ((Bud : ℝ) + ((errN R Tm : ℚ) : ℝ)) := by
  intro t ht
  obtain ⟨t0, t1⟩ := hd t ht
  have hP : C.Phi t + G t ≤ Bud := by
    rcases le_total t (x0 : ℝ) with h | h
    · exact hsm t ⟨t0, h⟩
    · exact hcv t ⟨h, t1⟩
  have a := credited G C hdP hCs hα hβ hCl hP
  have b := radN_le hR hRs hrn hf hDm hTm t0 t1
  rw [hW, hBs] at a
  have e : sgOf Sign.neg * t = -t := by simp [sgOf]
  rw [e]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  linarith

end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
