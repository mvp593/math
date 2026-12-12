/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67c
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTMain
open MvPolynomial
noncomputable section
namespace Distinct67.WPF.MT
open Raw B16
theorem chk_lens' : oLow.length = 259 ∧ oTab.length = 259 ∧ rawW.length = 259 ∧ cvD.length = 249 ∧
    rD.length = 249 ∧ lTab.length = 6 ∧ D.cert.LN.length = 6 ∧ nTab.length = nTab.length ∧
    (∀ v ∈ cvD, v.1.length = 259) ∧ (∀ r ∈ lTab, r.length = 259) ∧ (∀ r ∈ rD, r.length = 259) := chk_lens
theorem chk_pos' : 0 < D.cert.QO ∧ 0 < oDen ∧ 0 < D.cert.QL ∧ 0 < lDen ∧ 0 < nDen ∧
    (∀ nm ∈ D.cert.norms, 0 < nm.qn) ∧ 0 < D.cert.sig.1 ∧ D.cert.sig.2 ≤ GQ ∧
    (∀ x ∈ D.cert.coords.zip D.cert.cq, x.2.2 + EF * (fsOf x.1.code).length ≤ GQ) := chk_pos
theorem chk_A' : chkA D.cert.coords D.cert.cq GQ D.cert.sig rawW D.cert.coords cvD = true := chk_A
theorem chk_O0' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 0).take 13) (rD.drop 0) (cvD.drop 0) =
    true := chk_O0
theorem chk_O1' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 13).take 14) (rD.drop 13) (cvD.drop 13) =
    true := chk_O1
theorem chk_O2' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 27).take 15) (rD.drop 27) (cvD.drop 27) =
    true := chk_O2
theorem chk_O3' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 42).take 16) (rD.drop 42) (cvD.drop 42) =
    true := chk_O3
theorem chk_O4' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 58).take 17) (rD.drop 58) (cvD.drop 58) =
    true := chk_O4
theorem chk_O5' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 75).take 19) (rD.drop 75) (cvD.drop 75) =
    true := chk_O5
theorem chk_O6' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 94).take 21) (rD.drop 94) (cvD.drop 94) =
    true := chk_O6
theorem chk_O7' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 115).take 25) (rD.drop 115) (cvD.drop 115) =
    true := chk_O7
theorem chk_O8' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 140).take 31) (rD.drop 140) (cvD.drop 140) =
    true := chk_O8
theorem chk_O9' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 171).take 78) (rD.drop 171) (cvD.drop 171) =
    true := chk_O9
theorem chk_L' : allL D.cert.QL lDen cvD D.cert.LN lTab = true := chk_L
theorem chk_N' : chkN nTab nTab.length nDen D.cert.norms nHint = true := chk_N
theorem lget_eq_getD {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by simp [lget, lget_eq_getD d l k]
theorem facts_low : ∀ k < 259, (oLow.getD k []).length = k ∧
    ∀ j < k, (oLow.getD k []).getD j (0, 0) = (oTab.getD j []).getD (k - j) (0, 0) := by
  intro k hk
  exact (lowOKFast_sound oTab oLow chk_low).2 k (by rw [chk_lens'.1]; exact hk)
theorem cv_len (a : ℕ) (ha : a < 249) : (cvD.getD a cv0).1.length = 259 := by
  have hl : a < cvD.length := by rw [chk_lens'.2.2.2.1]; exact ha
  rw [List.getD_eq_getElem _ _ hl]
  exact chk_lens'.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _)
theorem rD_len (a : ℕ) (ha : a < 249) : (rD.getD a []).length = 259 := by
  have hl : a < rD.length := by rw [chk_lens'.2.2.2.2.1]; exact ha
  rw [List.getD_eq_getElem _ _ hl]
  exact chk_lens'.2.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem _)
theorem coords_len : D.cert.coords.length = 249 := by
  have := (chkA_sound _ _ _ _ _ _ _ chk_A').1
  rw [← this, chk_lens'.2.2.2.1]
def cd (a : ℕ) : ℕ := (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code
theorem dd_pos (a : ℕ) (ha : a < 249) : 0 < ddN (cvD.getD a cv0).2 := by
  obtain ⟨-, -, -, hD⟩ := (chkA_sound _ _ _ _ _ _ _ chk_A').2 a (by rw [coords_len]; exact ha)
  rw [← hD, ddN_eq]
  refine Nat.mul_pos ?_ (by positivity)
  unfold coordD
  cases Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC
  · exact Nat.one_pos
  · have h1 := chk_pos'.2.2.2.2.2.2.1
    exact Nat.mul_pos (by omega) (by norm_num [aDq])
theorem keyKern_cd (a : ℕ) (ha : a < 249) :
    PP.keyKern (kd (cd a)) = ((1 : ℝ) / (ddN (cvD.getD a cv0).2 : ℝ)) • dsem (cvD.getD a cv0).1 := by
  obtain ⟨hq, hmem, hdense, hD⟩ := (chkA_sound _ _ _ _ _ _ _ chk_A').2 a (by rw [coords_len]; exact ha)
  have hts := tsem_eq_dsem _ _ hmem (nodupW_sound _ chk_nodup) chk_lens'.2.2.1 hdense
  rw [← hts, ← hD]
  unfold coordT coordD
  unfold cd
  by_cases hc : (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code = QC
  · have hb : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC = true := (beq_iff _ _).mpr hc
    rw [hb, cond_true, cond_true, tsem_srtT, tsem_lq _ _ _ chk_pos'.2.2.2.2.2.2.2.2, hc, keyKern_q, Psi_qtil,
      smul_smul]
    congr 1
    have hs := chk_pos'.2.2.2.2.2.2.1
    have hse := chk_pos'.2.2.2.2.2.2.2.1
    have hcast : ((D.cert.sig.1.toNat : ℕ) : ℝ) = (D.cert.sig.1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hs.le
    rw [ddN_eq]
    simp only [Nat.mul_eq, Nat.sub_eq]
    push_cast
    rw [hcast, dy]
    push_cast
    have h2 : (2 : ℝ) ^ GQ = 2 ^ (GQ - D.cert.sig.2) * 2 ^ D.cert.sig.2 := by
      rw [← pow_add, Nat.sub_add_cancel hse]
    rw [h2]
    have : (D.cert.sig.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hA : (aDq : ℝ) ≠ 0 := by norm_num [aDq]
    field_simp
  · have hb : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC = false := by
      cases h : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC
      · rfl
      · exact absurd ((beq_iff _ _).mp h) hc
    have h27 : dg 257 (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code 27 = 0 := hq.resolve_left hc
    rw [hb, cond_false, cond_false, tsem_srtT, tsem_expK_code, keyKern_noq _ h27, smul_smul, ddN_eq]
    simp only [Nat.mul_eq]
    have hc1 : (1 : ℝ) / ((1 * 2 ^ (EF * (fsOf (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code).length) : ℕ) : ℝ) *
        ((2 : ℝ) ^ EF) ^ (fsOf (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code).length = 1 := by
      push_cast
      rw [← pow_mul]
      field_simp
    rw [hc1, one_smul]
theorem oval_entry (h : RawOK) (a b : ℕ) (hab : a ≤ b) (hb : b < 249) :
    pairing (PP.keyKern (kd (cd a))) (PP.keyKern (kd (cd b))) =
      ((eI ((D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow.getD (b - a) (0, 0)) : ℤ) : ℝ) / D.cert.QO := by
  have ha : a < 249 := lt_of_le_of_lt hab hb
  have hal : a < (D.cert.coords.map (·.orow)).length := by rw [List.length_map, coords_len]; exact ha
  have hbc : b < cvD.length := by rw [chk_lens'.2.2.2.1]; exact hb
  have hrm : (rD.getD a []).length ≤ 2 ^ 9 := by rw [rD_len a ha]; norm_num
  have hvm : (cvD.getD b cv0).1.length ≤ 2 ^ 9 := by rw [cv_len b hb]; norm_num
  have hent : (∑ z ∈ Finset.range (cvD.getD b cv0).1.length,
        eI ((cvD.getD b cv0).1.getD z (0, 0)) * eI ((rD.getD a []).getD z (0, 0))) * D.cert.QO =
      eI (((D.cert.coords.map (·.orow)).getD a []).getD (b - a) (0, 0)) *
        ((ddN (cvD.getD a cv0).2 * ddN (cvD.getD b cv0).2 * oDen : ℕ) : ℤ) := by
    by_cases h1 : a < 13
    · exact allOFast_slice _ _ 0 13 _ _ _ chk_O0' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h2 : a < 27
    · exact allOFast_slice _ _ 13 14 _ _ _ chk_O1' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h3 : a < 42
    · exact allOFast_slice _ _ 27 15 _ _ _ chk_O2' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h4 : a < 58
    · exact allOFast_slice _ _ 42 16 _ _ _ chk_O3' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h5 : a < 75
    · exact allOFast_slice _ _ 58 17 _ _ _ chk_O4' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h6 : a < 94
    · exact allOFast_slice _ _ 75 19 _ _ _ chk_O5' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h7 : a < 115
    · exact allOFast_slice _ _ 94 21 _ _ _ chk_O6' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h8 : a < 140
    · exact allOFast_slice _ _ 115 25 _ _ _ chk_O7' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h9 : a < 171
    · exact allOFast_slice _ _ 140 31 _ _ _ chk_O8' a b (by omega) (by omega) hal hab hbc hrm hvm
    · exact allOFast_slice _ _ 171 78 _ _ _ chk_O9' a b (by omega) (by omega) hal hab hbc hrm hvm
  have horow : (D.cert.coords.map (·.orow)).getD a [] = (D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow := by
    rw [show ([] : List (ℤ × ℕ)) = (fun c : Coord => c.orow) ⟨0, 1, 0, []⟩ from rfl, List.getD_map]
  rw [horow] at hent
  have hr := vecOK_sound _ _ (allR_sound _ _ _ _ chk_R a (by rw [chk_lens'.2.2.2.1]; exact ha))
  have hS : (∑ z ∈ Finset.range (cvD.getD b cv0).1.length,
        eI ((cvD.getD b cv0).1.getD z (0, 0)) * eI ((rD.getD a []).getD z (0, 0))) =
      ∑ y ∈ Finset.range 259, ∑ z ∈ Finset.range 259,
        eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((cvD.getD b cv0).1.getD z (0, 0)) * Ofull y z := by
    rw [cv_len b hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hr z, rvecPN_getD _ _ _ (by rw [cv_len a ha, chk_lens'.1]) (by rw [cv_len a ha, chk_lens'.2.1]) z,
      cv_len a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ofull; ring
  rw [hS] at hent
  rw [keyKern_cd a ha, keyKern_cd b hb, pairing_smul_left, pairing_smul_right, pairing_dsem]
  set S : ℤ := ∑ y ∈ Finset.range 259, ∑ z ∈ Finset.range 259,
    eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((cvD.getD b cv0).1.getD z (0, 0)) * Ofull y z with hSdef
  have key : (∑ y ∈ Finset.range 259, ∑ z ∈ Finset.range 259,
      ((eI ((cvD.getD a cv0).1.getD y (0, 0)) : ℤ) : ℝ) * ((eI ((cvD.getD b cv0).1.getD z (0, 0)) : ℤ) : ℝ) *
        pairing (Wy y) (Wy z)) = (S : ℝ) / oDen := by
    rw [hSdef, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [pairing_Wy h facts_low y z (Finset.mem_range.mp hy) (Finset.mem_range.mp hz)]
    push_cast; ring
  rw [key]
  have hent' : (S : ℝ) * D.cert.QO = ((eI ((D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow.getD (b - a) (0, 0)) : ℤ) : ℝ) *
      ((ddN (cvD.getD a cv0).2 : ℝ) * (ddN (cvD.getD b cv0).2 : ℝ) * (oDen : ℝ)) := by
    exact_mod_cast hent
  have hQ : (0 : ℝ) < D.cert.QO := by exact_mod_cast chk_pos'.1
  have hO : (0 : ℝ) < oDen := by exact_mod_cast chk_pos'.2.1
  have hda : (0 : ℝ) < ddN (cvD.getD a cv0).2 := by exact_mod_cast dd_pos a ha
  have hdb : (0 : ℝ) < ddN (cvD.getD b cv0).2 := by exact_mod_cast dd_pos b hb
  field_simp
  linear_combination hent'
theorem lmat_entry (h : RawOK) (i : ℕ) (hi : i < 6) (a : ℕ) (ha : a < 249) :
    Delta (tap i) (1 / 2) 1 (PP.keyKern (kd (cd a))) = (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
  have hrow := allL_sound _ _ _ _ _ chk_L' i (by rw [chk_lens'.2.2.2.2.2.2.1]; exact hi)
  have hent := lrowOK_sound _ _ _ _ _ hrow a (by rw [chk_lens'.2.2.2.1]; exact ha)
  rw [dotPN_eq, cv_len a ha] at hent
  rw [keyKern_cd a ha, Delta_smul, Delta_dsem]
  set S : ℤ := ∑ y ∈ Finset.range 259,
    eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((lTab.getD i []).getD y (0, 0)) with hSdef
  have key : ∑ y ∈ Finset.range 259, ((eI ((cvD.getD a cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
      Delta (tap i) (1 / 2) 1 (Wy y) = (S : ℝ) / lDen := by
    rw [hSdef, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hd := h.det i hi y (Finset.mem_range.mp hy) trivial
    rw [Wy, ← hd, lVal, ev_eq]
    push_cast; ring
  rw [key]
  have hent' : (S : ℝ) * D.cert.QL = (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) *
      ((ddN (cvD.getD a cv0).2 : ℝ) * (lDen : ℝ)) := by
    exact_mod_cast hent
  have hQ : (0 : ℝ) < D.cert.QL := by exact_mod_cast chk_pos'.2.2.1
  have hL : (0 : ℝ) < lDen := by exact_mod_cast chk_pos'.2.2.2.1
  have hda : (0 : ℝ) < ddN (cvD.getD a cv0).2 := by exact_mod_cast dd_pos a ha
  field_simp
  linear_combination hent'
theorem pairing_tsem_left (l : List (ℤ × List ℕ)) (C : Kern) (hC : C.Regular) :
    pairing (tsem l) C = (l.map fun s => (s.1 : ℝ) * pairing (wkern s.2) C).sum := by
  induction l with
  | nil => simp [tsem_nil, pairing_zero_left]
  | cons s l ih =>
    rw [tsem_cons, pairing_add_left (Kern.Regular.smul _ (wkern_regular _)) (tsem_regular l) hC,
      pairing_smul_left, ih, List.map_cons, List.sum_cons]
theorem pairing_tsem (l l' : List (ℤ × List ℕ)) : pairing (tsem l) (tsem l') =
    (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * pairing (wkern s.2) (wkern t.2)).sum).sum := by
  rw [pairing_tsem_left _ _ (tsem_regular l')]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [pairing_comm, pairing_tsem_left _ _ (wkern_regular _), ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [pairing_comm]; ring
theorem lsum2_mul (c : ℝ) (l l' : List (ℤ × List ℕ)) (f : (ℤ × List ℕ) → (ℤ × List ℕ) → ℝ) :
    (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * (c * f s t)).sum).sum =
      c * (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * f s t).sum).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  ring
theorem msq_entry (h : RawOK) (nm : NormE) (hnm : nm ∈ D.cert.norms) (hk : nm.kind = 2) :
    PP.msq (kd nm.code) = (nm.pn : ℝ) / nm.qn := by
  obtain ⟨hs, h1⟩ := chkN_sound _ _ _ _ _ chk_N' nm hnm
  unfold chkN1 at h1
  rw [(beq_iff _ _).mpr hk, cond_true] at h1
  simp only [Bool.and_eq_true, beq_iff, ieq_iff] at h1
  obtain ⟨h23, hB, hE⟩ := h1
  have hK : PP.keyKern (kd nm.code) =
      (1 / ((2 : ℝ) ^ EF) ^ (fsOf nm.code).length) • tsem (srtT (expK (fsOf nm.code))) := by
    rw [keyKern_noq _ h23, tsem_srtT, tsem_expK_code, smul_smul, one_div,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hnD : (0 : ℝ) < nDen := by exact_mod_cast chk_pos'.2.2.2.2.1
  have hV : ∀ x ∈ nTab, ((eI x.2.2 : ℤ) : ℝ) = (nDen : ℝ) * pairing (wkern x.1) (wkern x.2.1) := by
    intro x hx
    rw [← h.norm x hx, ev_eq]
    field_simp
  have hS := nOutS_sound nTab nTab.length le_rfl
    (fun A C => (nDen : ℝ) * pairing (wkern A) (wkern C)) hV _ _ hs hB
  rw [lsum2_mul] at hS
  show pairing (PP.keyKern (kd nm.code)) (PP.keyKern (kd nm.code)) = _
  rw [hK, pairing_smul_left, pairing_smul_right, pairing_tsem]
  have hE' : (nOutS nTab (srtT (expK (fsOf nm.code))) (srtT (expK (fsOf nm.code))) hs : ℤ) * (nm.qn : ℤ) =
      nm.pn * ((2 ^ (2 * (EF * (fsOf nm.code).length)) * nDen : ℕ) : ℤ) := hE
  have hE'' := congrArg (fun x : ℤ => (x : ℝ)) hE'
  simp only [Int.cast_mul, Int.cast_natCast] at hE''
  rw [hS] at hE''
  have hq : (0 : ℝ) < nm.qn := by exact_mod_cast chk_pos'.2.2.2.2.2.1 nm hnm
  push_cast at hE''
  rw [show (2 : ℝ) ^ (2 * (EF * (fsOf nm.code).length)) = 2 ^ (EF * (fsOf nm.code).length * 2) by
    ring_nf] at hE''
  set T := (List.map (fun s => (List.map (fun t => (s.1 : ℝ) * t.1 * pairing (wkern s.2) (wkern t.2))
    (srtT (expK (fsOf nm.code)))).sum) (srtT (expK (fsOf nm.code)))).sum with hT
  have hfin : T * nm.qn = nm.pn * 2 ^ (EF * (fsOf nm.code).length * 2) := by
    apply mul_left_cancel₀ hnD.ne'
    linear_combination hE''
  field_simp
  rw [← pow_mul, ← pow_mul]
  linear_combination hfin
theorem integral_pow_succ01 (k : ℕ) : ∫ x in (0 : ℝ)..1, x ^ (k + 1) = 1 / ((k : ℝ) + 2) := by
  rw [integral_pow]; push_cast; ring
theorem Dgram_X (i l : ℕ) : Dgram (Polynomial.X ^ (i + 1)) (Polynomial.X ^ (l + 1)) (1 / 2) =
    (1 / 2 + 1 / 2 * (1 / ((i : ℝ) + 2))) * (1 / 2 + 1 / 2 * (1 / ((l : ℝ) + 2))) +
      (1 + 2 * (((i : ℝ) + 1) * ((l : ℝ) + 1) / ((i : ℝ) + (l : ℝ) + 1))) / 12 := by
  unfold Dgram mP
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Nat.add_sub_cancel]
  have h2 : ∫ x in (0 : ℝ)..1, ((i + 1 : ℕ) : ℝ) * x ^ i * (((l + 1 : ℕ) : ℝ) * x ^ l) =
      ((i : ℝ) + 1) * ((l : ℝ) + 1) / ((i : ℝ) + l + 1) := by
    have : (fun x : ℝ => ((i + 1 : ℕ) : ℝ) * x ^ i * (((l + 1 : ℕ) : ℝ) * x ^ l)) =
        fun x => (((i : ℝ) + 1) * ((l : ℝ) + 1)) * x ^ (i + l) := by
      funext x; push_cast; ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    push_cast; ring
  rw [integral_pow_succ01 i, integral_pow_succ01 l, h2]
  ring
theorem chk_DD : D.cert.DDN = [[18918900, 17463600, 16735950, 16299360, 16008300, 15800400],
    [17463600, 17463600, 17463600, 17463600, 17463600, 17463600],
    [16735950, 17463600, 18021465, 18433800, 18745650, 18988200],
    [16299360, 17463600, 18433800, 19193328, 19792080, 20272560],
    [16008300, 17463600, 18745650, 19792080, 20643700, 21344400],
    [15800400, 17463600, 18988200, 20272560, 21344400, 22244400]] ∧ D.cert.QDD = 23284800 := by
  decide +kernel
theorem dmat_entry (i l : Fin 6) :
    Dgram (Polynomial.X ^ ((i : ℕ) + 1)) (Polynomial.X ^ ((l : ℕ) + 1)) (1 / 2) =
      ((lget 0 (lget [] D.cert.DDN i) l : ℤ) : ℝ) / D.cert.QDD := by
  rw [Dgram_X, chk_DD.1, chk_DD.2]
  fin_cases i <;> fin_cases l <;> simp [lget] <;> norm_num
end Distinct67.WPF.MT
end
end Src_Distinct67_WPF_MomTMain
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
