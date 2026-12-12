/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67b
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTSem
open MvPolynomial
noncomputable section
namespace Distinct67.WPF.MT
open Raw B16
abbrev PP : Programme := toProgramme base16 D.cert
theorem keyKern_def (G : K24) : PP.keyKern G = G.prod fun i k => Psi (factor16 D.cert i) ^ k := rfl
theorem keyKern_noq (code : ℕ) (h : dg 257 code 27 = 0) : PP.keyKern (kd code) = Psi (keyPolyQ (kd code)) := by
  rw [keyKern_def, Psi_eq, keyPolyQ, map_finsuppProd]
  refine Finsupp.prod_congr fun i hi => ?_
  have hi27 : (i : ℕ) ≠ 27 := by
    intro h27
    have : i = 27 := Fin.ext h27
    subst this
    exact (Finsupp.mem_support_iff.mp hi) (by rw [kd_apply]; exact h)
  rw [map_pow, ← Psi_eq, factor16, if_neg hi27]
theorem keyKern_q : PP.keyKern (kd QC) = Psi (qtil D.cert) := by
  rw [keyKern_def, QC, kd_bq, Finsupp.prod_single_index (by simp), pow_one, factor16,
    if_pos (show ((27 : Fin 28) : ℕ) = 27 from rfl)]
theorem Psi_qtil (ce : Cert) : Psi (qtil ce) = ((1 / dy ce.sig : ℚ) : ℝ) •
    ((L16 27).kern + ((aQ : ℚ) : ℝ) • (1 : Kern) -
      ((ce.coords.zip ce.cq).map fun x => ((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code))).sum) := by
  unfold qtil
  rw [Psi_Cmul, Psi_sub, Psi_add, Psi_X, Psi_C, Psi_eq, map_list_sum, List.map_map]
  congr 3
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  rw [← Psi_eq, Psi_Cmul]
theorem lsum_neg_smul {α : Type*} (K : ℝ) (f g : α → Kern) :
    ∀ l : List α, (∀ x ∈ l, g x = -(K • f x)) → (l.map g).sum = -(K • (l.map f).sum)
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
      lsum_neg_smul K f g l (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons, smul_add,
      neg_add]
theorem tsem_lq (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ)
    (hG : ∀ x ∈ cs.zip qs, x.2.2 + EF * (fsOf x.1.code).length ≤ G) :
    tsem (lq cs qs G) = ((aDq : ℝ) * 2 ^ G) • ((L16 27).kern + ((aQ : ℚ) : ℝ) • (1 : Kern) -
      ((cs.zip qs).map fun x => ((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code))).sum) := by
  have hq : ∀ x ∈ cs.zip qs, tsem (scT (qw G x.1.code x.2) (expK (fsOf x.1.code))) =
      -(((aDq : ℝ) * 2 ^ G) • (((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code)))) := by
    intro x hx
    rw [tsem_scT, tsem_expK_code, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have hc := hG x hx
    have hqw : ((qw G x.1.code x.2 : ℤ) : ℝ) =
        -((aDq : ℝ) * (x.2.1 * 2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length))) := by
      show (((-((aDq : ℤ) * (x.2.1 * ((2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length) : ℕ) : ℤ)))) : ℤ) : ℝ) = _
      push_cast; ring
    rw [hqw, dy]
    push_cast
    have h2 : (2 : ℝ) ^ G = 2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length) *
        ((2 : ℝ) ^ EF) ^ (fsOf x.1.code).length * 2 ^ x.2.2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    field_simp
  have e1 : ((Int.ofNat (Nat.mul aDq (Nat.pow 2 G)) : ℤ) : ℝ) = (aDq : ℝ) * 2 ^ G := by
    show (((aDq * 2 ^ G : ℕ) : ℤ) : ℝ) = _
    push_cast; ring
  have e2 : ((Int.ofNat (Nat.mul aNq (Nat.pow 2 G)) : ℤ) : ℝ) = (aDq : ℝ) * 2 ^ G * ((aQ : ℚ) : ℝ) := by
    show (((aNq * 2 ^ G : ℕ) : ℤ) : ℝ) = _
    unfold aQ aNq aDq
    push_cast
    ring
  unfold lq
  rw [tsem_cons, tsem_cons, tsem_flatMap, lsum_neg_smul _ _ _ _ hq]
  simp only []
  rw [e1, e2, wkern_single, wkern_nil, smul_sub, smul_add, smul_smul, sub_eq_add_neg, add_assoc]
  rfl
def Wy (y : ℕ) : Kern := wkern (word y)
theorem Wy_regular (y : ℕ) : (Wy y).Regular := wkern_regular _
def dsem (d : List (ℤ × ℕ)) : Kern := ∑ y ∈ Finset.range 259, ((eI (d.getD y (0, 0)) : ℤ) : ℝ) • Wy y
theorem dsem_regular (d : List (ℤ × ℕ)) : (dsem d).Regular :=
  Kern.Regular.sum _ _ fun y _ => Kern.Regular.smul _ (Wy_regular y)
theorem sum_word_eq (w : List ℕ) (hw : w ∈ rawW) (hnd : rawW.Nodup) (hlen : rawW.length = 259) (c : ℤ) :
    ∑ y ∈ Finset.range 259, (((if w = word y then c else 0 : ℤ)) : ℝ) • Wy y = (c : ℝ) • wkern w := by
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
  have hk' : k < 259 := hlen ▸ hk
  rw [Finset.sum_eq_single k]
  · have : word k = w := by rw [word, List.getD_eq_getElem _ _ hk, hkw]
    rw [if_pos this.symm, Wy, this]
  · intro y hy hyk
    have hy' : y < rawW.length := by rw [hlen]; exact Finset.mem_range.mp hy
    have : w ≠ word y := by
      intro h
      rw [word, List.getD_eq_getElem _ _ hy', ← hkw] at h
      exact hyk ((hnd.getElem_inj_iff).mp h).symm
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hk') h
theorem tsem_eq_wsum (hnd : rawW.Nodup) (hlen : rawW.length = 259) : ∀ l : List (ℤ × List ℕ),
    (∀ t ∈ l, t.2 ∈ rawW) → ∑ y ∈ Finset.range 259, ((wsum (word y) l : ℤ) : ℝ) • Wy y = tsem l
  | [], _ => by simp [wsum, tsem]
  | t :: l, h => by
    have ih := tsem_eq_wsum hnd hlen l (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [tsem_cons, ← ih, ← sum_word_eq t.2 (h t (List.mem_cons_self ..)) hnd hlen t.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_smul, wsum_eq, wsum_eq, List.map_cons, List.sum_cons]
    push_cast
    rfl
theorem tsem_eq_dsem (l : List (ℤ × List ℕ)) (d : List (ℤ × ℕ)) (hmem : ∀ t ∈ l, t.2 ∈ rawW)
    (hnd : rawW.Nodup) (hlen : rawW.length = 259) (hd : denseOK l rawW d = true) : tsem l = dsem d := by
  obtain ⟨-, h2⟩ := denseOK_sound l rawW d hd
  rw [← tsem_eq_wsum hnd hlen l hmem, dsem]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h2 y (by rw [hlen]; exact Finset.mem_range.mp hy)]
  rfl
theorem pairing_dsem (d d' : List (ℤ × ℕ)) : pairing (dsem d) (dsem d') =
    ∑ y ∈ Finset.range 259, ∑ z ∈ Finset.range 259,
      ((eI (d.getD y (0, 0)) : ℤ) : ℝ) * ((eI (d'.getD z (0, 0)) : ℤ) : ℝ) * pairing (Wy y) (Wy z) := by
  have h1 := pairing_sum_left (Finset.range 259) (fun y => ((eI (d.getD y (0, 0)) : ℤ) : ℝ) • Wy y)
    (fun y _ => Kern.Regular.smul _ (Wy_regular y)) (dsem_regular d')
  rw [dsem, h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pairing_smul_left, dsem, pairing_sum_right _ _ (Wy_regular y) (fun z _ => Kern.Regular.smul _ (Wy_regular z)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pairing_smul_right]; ring
theorem Delta_dsem (t : ℕ) (d : List (ℤ × ℕ)) : Delta (tap t) (1 / 2) 1 (dsem d) =
    ∑ y ∈ Finset.range 259, ((eI (d.getD y (0, 0)) : ℤ) : ℝ) * Delta (tap t) (1 / 2) 1 (Wy y) := by
  have h0 : (tap t).eval 0 = 0 := by simp [tap]
  rw [dsem, Delta_sum h0 (by norm_num) (by norm_num) _ _ (fun y _ => Kern.Regular.smul _ (Wy_regular y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Delta_smul]
def Ofull (y z : ℕ) : ℤ := eI ((oLow.getD y [] ++ oTab.getD y []).getD z (0, 0))
theorem ev_eq (x : ℤ × ℕ) (D : ℕ) : ev x D = ((eI x : ℤ) : ℝ) / D := by
  rw [ev, eI_eq]; push_cast; ring
theorem pairing_Wy (h : RawOK)
    (hlow : ∀ k < 259, (oLow.getD k []).length = k ∧
      ∀ j < k, (oLow.getD k []).getD j (0, 0) = (oTab.getD j []).getD (k - j) (0, 0))
    (y z : ℕ) (hy : y < 259) (hz : z < 259) : pairing (Wy y) (Wy z) = ((Ofull y z : ℤ) : ℝ) / oDen := by
  obtain ⟨hl, hj⟩ := hlow y hy
  unfold Ofull
  by_cases hzy : z < y
  · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hzy), hj z hzy, ← ev_eq]
    have := h.pair z y hzy.le hy trivial
    rw [oVal] at this
    rw [this, pairing_comm]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, ← ev_eq]
    have := h.pair y z (by omega) hz trivial
    rw [oVal] at this
    rw [this]
    rfl
end Distinct67.WPF.MT
end
end Src_Distinct67_WPF_MomTSem
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
