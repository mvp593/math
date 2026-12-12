/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordData
namespace Astra.Chord
open CatalanMeasure.GenD.Signed.RouteI.FreeRowCap0
set_option maxHeartbeats 1200000
open Real Set MeasureTheory intervalIntegral
open scoped Interval
open CatalanMeasure.GenD.Signed.RouteI
open CatalanMeasure.GenD.Signed.RouteI.CapFields
open CatalanMeasure.GenD.Signed.RouteI.CapFields.CapSource
open CatalanMeasure.GenD.Signed.RouteI.CapSourceData
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceBound
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
open CatalanMeasure.GenD.Signed.RouteI.MarkedPilot
open CatalanMeasure.GenD.Signed.RouteI.OrdHf (Cov Blk blkF sumF polK psiR bot mBlk sumEQ mc4)
open CatalanMeasure.Signed.ChebSquare

noncomputable section

theorem row_bonus {S : CapSource} (hS : S.Admissible) (σ : Sign) {dP : ℕ} (hdP : 0 < dP)
    {D R O C : ℝ → ℝ} {Lq cr wl eD eF eT eR eA eE eH : ℝ} {H : ℝ → ℝ} {cH : List ℤ} {AF AT : List QA} {cD cF cT cl r q : List ℤ}
    {K m lgs lgq : ℕ} {c : ℤ} {cap : ℝ} {dom : Set ℝ} (hdom : ∀ t ∈ dom, t ∈ Ioc (0 : ℝ) 1)
    (hdom2 : ∀ t ∈ dom, sgOf σ * t ≠ 0)
    (hOwn : ∀ t ∈ dom, avgL (S.gas σ) (rowK (sgOf σ * t)) ≤ D t + R t)
    (hOpp : ∀ t ∈ dom, avgL (S.gas (opp σ)) (rowK (sgOf σ * t)) ≤ Lq + O t)
    (hCol : ∀ t ∈ dom, -avgL (S.refCol 0) (colK (sgOf σ * t)) ≤ C t)
    (hRf : ∀ t ∈ dom, (2 - cr) * R t +
      (if σ = Sign.pos then S.reflPoly (sgOf σ * t) else 0) ≤ 0)
    (hAt : ∀ t ∈ dom, cr * R t + O t + C t + (11 / 29 - wl) * Real.log t +
      3 / 29 * Real.log (1 - sgOf σ * t) ≤ avQ false AF t + avQ true AT t)
    (hRad : ∀ t ∈ dom, S.radialA (Trunc.finite 384) σ (sgOf σ * t) + reward (sgOf σ * t) -
      39 / 29 * Real.log (1 + t ^ 2) + wl * Real.log t ≤ rawSum cl 0 (2 * t - 1) / dP + eR)
    (hDir : Close dP D cD eD) (hF : Close dP (avQ false AF) cF eF)
    (hT : Close dP (avQ true AT) cT eT) (hH : Close dP H cH eH)
    (hAux : S.auxTail (Trunc.finite 384) σ ≤ eA)
    (hE : (if σ = Sign.pos then S.reflTail else 0) ≤ eE)
    (hs : (addZ (addZ (addZ (addZ (addZ (addZ cD cD) cF) cT) cl) cH) r).length = 2 * m + 1)
    (hq : q.length = m + 1) (hgs : 2 * m + 1 ≤ 2 ^ lgs) (hgq : m + 1 ≤ 2 ^ lgq)
    (hK : kronEq K m lgs lgq (dP : ℤ) c (addZ (addZ (addZ (addZ (addZ (addZ cD cD) cF) cT) cl) cH) r) q = true)
    (hb : 4 * (2 * (dP : ℤ) * l1 (addZ (addZ (addZ (addZ (addZ (addZ cD cD) cF) cT) cl) cH) r) +
      2 * l1 q * l1 q) < CatalanMeasure.GenD.Signed.Davis.CircleCheb.pow2 K)
    (hc : 8 * (2 * (dP : ℤ) * |c|) < CatalanMeasure.GenD.Signed.Davis.CircleCheb.pow2 K)
    (hfin : ((c : ℝ) - (((r.headD 0 : ℤ) : ℝ) - ((l1 r.tail : ℤ) : ℝ))) / dP + (eD + eD) + eF + eT +
      eR + eA + eE + eH + Lq - kappa σ ≤ cap) :
    ∀ t ∈ dom, S.rowField (Trunc.finite 384) σ Flavor.free (some 0) (sgOf σ * t) + (H t + reward (sgOf σ * t)) ≤ cap := by
  intro t ht
  have ht' := hdom t ht
  have hdr : (0 : ℝ) < dP := by exact_mod_cast hdP
  have hdZ : (0 : ℤ) < (dP : ℤ) := by exact_mod_cast hdP
  have hz : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have e0 := rowField_phys hS (Trunc.finite 384) σ (hdom2 t ht)
  have hAbs : |sgOf σ * t| = t := by
    rcases sgOf_cases σ with h | h <;> rw [h] <;> simp [abs_of_pos ht'.1]
  have hSq : (sgOf σ * t) ^ 2 = t ^ 2 := by
    rcases sgOf_cases σ with h | h <;> rw [h] <;> ring
  have hC := (((hDir.add hDir).add hF).add hT) t ht'
  have hHc := (abs_le.1 (hH t ht')).2
  set Pf := addZ (addZ (addZ (addZ (addZ cD cD) cF) cT) cl) cH with hPf
  have hk := kron_le hdZ hs hq hgs hgq hK hb hc (2 * t - 1)
  rw [rawSum_addZ, hPf, rawSum_addZ, rawSum_addZ] at hk
  have hrg := CatalanMeasure.GenD.Signed.RouteI.CompactCap.rawSum_ge r hz
  have a1 := abs_le.1 hC
  have o1 := hOwn t ht
  have o2 := hOpp t ht
  have o3 := hCol t ht
  have o4 := hRf t ht
  have o5 := hAt t ht
  have o6 := hRad t ht
  rw [e0]
  unfold rest
  rw [hAbs, hSq]
  have hk' : (rawSum (addZ (addZ (addZ cD cD) cF) cT) 0 (2 * t - 1) + rawSum cl 0 (2 * t - 1) + rawSum cH 0 (2 * t - 1)) / dP +
      (((r.headD 0 : ℤ) : ℝ) - ((l1 r.tail : ℤ) : ℝ)) / dP ≤ (c : ℝ) / dP := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hdr.le
  have hfin' := hfin
  rw [sub_div] at hfin'
  simp only [add_div] at hk'
  have hsplit : (if σ = Sign.pos then S.reflPoly (sgOf σ * t) + S.reflTail else 0) =
      (if σ = Sign.pos then S.reflPoly (sgOf σ * t) else 0) + (if σ = Sign.pos then S.reflTail else 0) := by
    split_ifs <;> simp
  rw [hsplit]
  set W := (if σ = Sign.pos then S.reflPoly (sgOf σ * t) else 0)
  set Er := (if σ = Sign.pos then S.reflTail else 0)
  have hlt : 11 / 29 * Real.log t = (11 / 29 - wl) * Real.log t + wl * Real.log t := by ring
  rw [hlt]
  have ev : avQ false AF t + avQ true AT t + (D t + D t) ≤
      rawSum (addZ (addZ (addZ cD cD) cF) cT) 0 (2 * t - 1) / dP + (eD + eD + eF + eT) := by
    have := a1.2
    linarith
  linarith

theorem use_bonus {σ : Sign} {dom : Set ℝ} {cap : ℝ} {H : ℝ → ℝ} (R : RowCertMv σ dom cap H)
    (direct : Close R.dP (fun t => pint (R.Go.map segR) fun y => Real.log |t - YCell.physX y|) R.cD (R.eD - 7/4000000))
    (credit : ∀ t ∈ dom, capSource.radialA (Trunc.finite 384) σ (sgOf σ * t) + reward (sgOf σ * t) -
      39 / 29 * Real.log (1 + t ^ 2) + (R.wl : ℝ) * Real.log t ≤
      rawSum R.cl 0 (2 * t - 1) / R.dP + R.eR) :
    ∀ t ∈ dom, capSource.rowField (Trunc.finite 384) σ Flavor.free (some 0) (sgOf σ * t) + (H t + reward (sgOf σ * t)) ≤ cap - 7/2000000 := by
  have hsg := sgOf_cases σ
  have hneg : ∀ t ∈ dom, sgOf σ * t ≠ 0 := by
    intro t ht
    have := (R.hdom t ht).1
    rcases hsg with h | h <;> rw [h] <;> simp [this.ne']
  have hbO := R.bindO
  rw [List.map_append] at hbO
  have hkO := R.keyO
  rw [List.map_append] at hkO
  refine row_bonus capSource_admissible σ R.hdP R.hdom hneg
    (D := fun t => pint (R.Go.map segR) fun y => Real.log |t - YCell.physX y|)
    (R := fun t => pint ((R.Go ++ R.Gs).map segR) fun y => Real.log |1 - YCell.physX y * t|)
    (O := fun t => pint (R.Gq.map segR) fun y => Real.log (1 + y * t + t ^ 2))
    (C := fun t => -pint (R.Gc.map segR) (colK t)) (Lq := R.Lq) (cr := R.cr) (wl := R.wl)
    (AF := reflL R.cr (R.Go ++ R.Gs) R.qR ++ oppL R.Gq R.qO ++ colL 0 R.Gc (R.q0 :: R.qC) ++ R.LF)
    (AT := R.LT) ?_ ?_ ?_ R.hRf ?_ credit direct R.hF R.hT R.hH R.hAux R.hE R.hs R.hq R.hgs R.hgq R.hK
    R.hb R.hc (by linarith only [R.hfin])
  · intro t ht
    obtain ⟨h0, h1⟩ := R.hdom t ht
    have := own_part hsg (gas_sides σ) hbO hkO R.posS h0 h1
    rw [← List.map_append] at this
    exact this
  · intro t ht
    obtain ⟨h0, _⟩ := R.hdom t ht
    have hl : ∀ c ∈ capSource.gas (opp σ), 2 ≤ c.lo ∨ c.hi ≤ -2 := gas_sides _
    rw [opp_part hsg hl R.bindQ R.keyQ h0]
    linarith [R.hLq]
  · intro t ht
    obtain ⟨h0, _⟩ := R.hdom t ht
    rw [avg_col hsg R.bindC h0]
  · intro t ht
    obtain ⟨h0, h1⟩ := R.hdom t ht
    have a := refl_bound R.cr R.hcr h0 h1 _ _ R.chkR
    have b := opp_bound h0 h1 _ _ R.chkO
    have c := col_bound h0 h1 _ _ _ 0 R.chkC
    have d := R.hLog t ht
    simp only [avQ_append]
    simp only [Rat.cast_zero, mul_zero, zero_mul, add_zero] at c
    linarith

theorem join_bonus (h : ℝ → ℝ) {cap : ℝ}
    (P : ∀ t ∈ Ioo (0 : ℝ) 1, capSource.rowField (Trunc.finite 384) Sign.pos Flavor.free (some 0) (sgOf Sign.pos * t) + (h (sgOf Sign.pos * t) + reward (sgOf Sign.pos * t)) ≤ cap)
    (N : ∀ t ∈ Ioc (0 : ℝ) 1, capSource.rowField (Trunc.finite 384) Sign.neg Flavor.free (some 0) (sgOf Sign.neg * t) + (h (sgOf Sign.neg * t) + reward (sgOf Sign.neg * t)) ≤ cap) :
    ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x + (h x + reward x) ≤ cap := by
  intro x hx
  obtain ⟨he, h0, h1⟩ := x_eq_sg_abs (σ := signOf x) hx rfl
  have hle := CompactSource.rowField_exact_le capSource capSource_admissible 384 (signOf x) Flavor.free
    (some 0) h1
  show capSource.rowField Trunc.exact (signOf x) Flavor.free (some 0) x + (h x + reward x) ≤ _
  refine (add_le_add_left hle _).trans ?_
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · have hs : signOf x = Sign.neg := by simp [signOf, b]
    rw [hs] at he ⊢
    have := N |x| ⟨h0, h1⟩
    rwa [← he] at this
  · have hs : signOf x = Sign.pos := by simp [signOf, not_lt.2 a.le]
    rw [hs] at he ⊢
    have := P |x| ⟨h0, by rw [abs_of_pos a]; exact b⟩
    rwa [← he] at this

#print axioms use_bonus
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
