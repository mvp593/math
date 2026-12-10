/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part29
import Lean
section Src_Distinct67_WPF_SoundBounds

open MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

variable (ce : Cert) (bd : Base)

theorem check_parts (hc : check ce = true) :
    (UC ce).all evOK = true ∧ alignOK (UC ce) (Xc ce 0) = true ∧ alignOK (UC ce) (Xc ce 1) = true ∧
      alignOK (UC ce) (Xc ce 2) = true ∧ alignOK (UC ce) (Yc ce 0) = true ∧ alignOK (UC ce) (Yc ce 1) = true ∧
      alignOK (UC ce) (Yc ce 2) = true ∧ normsOK ce.QO (ctC ce) ce.norms = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2⟩

theorem TS_of (hs : StructOK ce) : ∀ b ∈ ce.blocks, ∀ g ∈ b.groups ++ b.rest, TS g.u :=
  fun b hb g hg t ht => hs.codes.1 b hb g hg t ht

theorem outs_codes (hs : StructOK ce) : ∀ o ∈ outsC ce, ∀ x ∈ o, PSmall 45 x.1 := by
  intro o ho
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
  exact blockOut_codes ce b hs.codes.2.2.2 (TS_of ce hs b hb)

theorem cps_code_small (hs : StructOK ce) : ∀ c ∈ cpsC ce, PSmall 45 c.code := by
  intro c hc
  obtain ⟨x, hx, y, hy, h, -⟩ := cpList_mem ce.coords ce.coords (fun d hd => hd) _ c hc
  rw [h]
  exact ⟨x.code, y.code, (hs.codes.2.1 x hx).mono (by norm_num [dB]), (hs.codes.2.1 y hy).mono (by norm_num [dB]), rfl⟩

theorem codes_props (hc : check ce = true) (hs : StructOK ce) :
    ∀ n ∈ codesC ce, PSmall 45 n ∧ ∃ e ∈ UC ce, e.code = n := by
  obtain ⟨-, a0, a1, a2, b0, b1, b2, -⟩ := check_parts ce hc
  have hX : ∀ (c : ℕ) (l : Bool), ∀ x ∈ classList c l ce.blocks (outsC ce), PSmall 45 x.1 :=
    fun c l => classList_codes _ c l _ _ (outs_codes ce hs)
  intro n hn
  unfold codesC at hn
  rw [List.mem_toFinset] at hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    simp only [List.mem_append] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · exact ⟨hX 0 false x hx, alignOK_mem _ _ a0 x hx⟩
    · exact ⟨hX 1 false x hx, alignOK_mem _ _ a1 x hx⟩
    · exact ⟨hX 2 false x hx, alignOK_mem _ _ a2 x hx⟩
    · exact ⟨hX 0 true x hx, alignOK_mem _ _ b0 x hx⟩
    · exact ⟨hX 1 true x hx, alignOK_mem _ _ b1 x hx⟩
    · exact ⟨hX 2 true x hx, alignOK_mem _ _ b2 x hx⟩
  · obtain ⟨c, hcp, rfl⟩ := List.mem_map.mp hn
    refine ⟨cps_code_small ce hs c hcp, ?_⟩
    exact mergeEv_code_left _ _ (evCP c) (List.mem_map_of_mem hcp)

theorem support_sub (c : Fin 3) {t : Sym2 K24} (ht : t ∈ (kapW ce c).support) : ∃ n ∈ codesC ce, dp n = t := by
  by_contra hne
  push_neg at hne
  apply Finsupp.mem_support_iff.mp ht
  unfold kapW
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finsupp.single_apply, if_neg (hne n hn)]

theorem keyKern_zero : (toProgramme bd ce).keyKern 0 = 1 := by
  unfold Programme.keyKern; exact Finsupp.prod_zero_index

theorem msq_zero : (toProgramme bd ce).msq 0 = 1 := by
  unfold Programme.msq; rw [keyKern_zero]; exact pairing_one_one

theorem keyLen_kd (n : ℕ) : (toProgramme bd ce).keyLen (kd n) = (len16 n : ℝ) / 16 := by
  unfold Programme.keyLen
  rw [len16_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (kd n i : ℝ) * (((flen16 i : ℚ) / 16 : ℚ) : ℝ) = _
  push_cast; ring

theorem keyLen_le (n : ℕ) (h : len16 n ≤ 16) : (toProgramme bd ce).keyLen (kd n) ≤ 1 := by
  rw [keyLen_kd]
  have : (len16 n : ℝ) ≤ 16 := by exact_mod_cast h
  linarith

theorem lget_zero_headD {α : Type} (d : α) (l : List α) : lget d l 0 = l.headD d := by cases l <;> rfl

theorem msq_coord (hm : MomentHyp bd ce) {x : Coord} (hx : x ∈ ce.coords) :
    (toProgramme bd ce).msq (kd x.code) =
      ((x.orow.headD (0, 0)).1 : ℝ) * 2 ^ (x.orow.headD (0, 0)).2 / ce.QO := by
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hx
  have h := hm.oval a a le_rfl
  rw [Nat.sub_self, lget_zero_headD] at h
  exact h

theorem le_sq_of_fact {QO : ℕ} (hQO : 0 < QO) {p : ℤ} {t m e : ℕ} (hp : 0 ≤ p)
    (h : Int.toNat p * 2 ^ (t + 2 * e) ≤ m * m * QO) : (p : ℝ) * 2 ^ t / QO ≤ ((m : ℝ) / 2 ^ e) ^ 2 := by
  have h' : (p : ℝ) * 2 ^ t * 4 ^ e ≤ (m : ℝ) * m * QO := by
    have : ((Int.toNat p * 2 ^ (t + 2 * e) : ℕ) : ℝ) ≤ ((m * m * QO : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [show ((p.toNat : ℕ) : ℝ) = (p : ℝ) by exact_mod_cast Int.toNat_of_nonneg hp, pow_add, pow_mul] at this
    norm_num at this
    linarith
  have hq : (0 : ℝ) < QO := by exact_mod_cast hQO
  rw [div_le_iff₀ hq, div_pow, ← pow_mul, show (2 : ℝ) ^ (e * 2) = 4 ^ e by rw [pow_mul']; norm_num]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem side_coord (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {x : Coord}
    (hx : x ∈ ce.coords) : (toProgramme bd ce).SideOK (kd x.code) (((x.m : ℝ) / 2 ^ x.e) ^ 2) := by
  obtain ⟨h0, h1, -, h3⟩ := coordsOK_facts' (check_coordsOK ce hc) x hx
  refine ⟨by positivity, keyLen_le ce bd _ h3, Or.inl ?_⟩
  rw [msq_coord ce bd hm hx]
  exact le_sq_of_fact hs.dims.2.2.2.2.2.2.1 h0 h1

set_option maxHeartbeats 2000000 in
theorem side_empty {m e : ℕ} (h : 2 ^ e ≤ m) : (toProgramme bd ce).SideOK (kd 0) (((m : ℝ) / 2 ^ e) ^ 2) := by
  have hk0 : kd (0 : ℕ) = 0 := by ext i; simp [kd, dg]
  refine ⟨by positivity, ?_, Or.inl ?_⟩
  · have hz (fp : Programme) : fp.keyLen 0 = 0 := by
      unfold Programme.keyLen
      simp only [Finsupp.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    calc
      (toProgramme bd ce).keyLen (kd 0) = (toProgramme bd ce).keyLen (0 : K24) :=
        congrArg (fun k : K24 => (toProgramme bd ce).keyLen k) hk0
      _ = 0 := hz (toProgramme bd ce)
      _ ≤ 1 := zero_le_one
  · have hm0 : (toProgramme bd ce).msq (kd 0) = 1 := by
      rw [hk0]
      exact msq_zero ce bd
    have : (1 : ℝ) ≤ (m : ℝ) / 2 ^ e := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h
    calc (toProgramme bd ce).msq (kd 0) = 1 := hm0
      _ ≤ ((m : ℝ) / 2 ^ e) ^ 2 := by nlinarith

def halfK (K : K24) : K24 := Finsupp.equivFunOnFinite.symm fun i => K i / 2

theorem halfK_apply (K : K24) (i : Fin 24) : halfK K i = K i / 2 := rfl

theorem halfK_add {K : K24} (h : ∀ i, 2 ∣ K i) : halfK K + halfK K = K := by
  ext i; rw [Finsupp.add_apply, halfK_apply]
  obtain ⟨k, hk⟩ := h i; rw [hk]; omega

theorem side_norm (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {nm : NormE}
    (hn : nm ∈ ce.norms) : (toProgramme bd ce).SideOK (kd nm.code) (((nm.m : ℝ) / 2 ^ nm.e) ^ 2) := by
  have hf := normsOK_facts _ _ ce.norms (check_parts ce hc).2.2.2.2.2.2.2 nm hn
  obtain ⟨-, hl, h2, h4⟩ := hf
  refine ⟨by positivity, keyLen_le ce bd _ hl, ?_⟩
  by_cases hk : nm.kind = 2
  · left
    obtain ⟨hp, hle⟩ := h2 hk
    rw [hm.msq nm hn hk]
    rcases Nat.eq_zero_or_pos nm.qn with hq | hq
    · rw [hq]; simp; positivity
    · have h' := le_sq_of_fact (t := 0) hq hp (by simpa using hle)
      simpa using h'
  · right
    obtain ⟨-, hcode, hla, hlb, hprod⟩ := h4 hk
    obtain ⟨hia, hib, hea, heb⟩ := hs.even nm hn hk
    have hia' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ia).orow ≠ [] := hia
    have hib' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ib).orow ≠ [] := hib
    have hea' : ∀ i : Fin 24, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ia).code i := hea
    have heb' : ∀ i : Fin 24, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ib).code i := heb
    have hamem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ia ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 8 nm.ia with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hia'
    have hbmem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ib ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 8 nm.ib with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hib'
    clear hia hib hea heb
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ia = a at hcode hla hprod hia' hea' hamem
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 8 nm.ib = b at hcode hlb hprod hib' heb' hbmem
    have hea := hea'
    have heb := heb'
    have sa := hs.codes.2.1 a hamem
    have sb := hs.codes.2.1 b hbmem
    have sg := hs.codes.2.2.1 nm hn

    have e1 := (kd_add sg sg (by norm_num [dB])).1
    have e2 := (kd_add sa sb (by norm_num [dB])).1
    have hsum : kd nm.code + kd nm.code = kd a.code + kd b.code := by
      rw [← e1, ← e2, ← hcode, two_mul]
    have hG : (kd nm.code : K24) = halfK (kd a.code) + halfK (kd b.code) := by
      ext i
      have := congrArg (fun K : K24 => K i) hsum
      simp only [Finsupp.add_apply] at this
      rw [Finsupp.add_apply, halfK_apply, halfK_apply]
      obtain ⟨k, hk⟩ := hea i; obtain ⟨k', hk'⟩ := heb i
      omega
    refine ⟨halfK (kd a.code), halfK (kd b.code), hG, ?_, ?_, ?_⟩
    · have h1 := keyLen_le ce bd _ hla
      have h2 : (toProgramme bd ce).keyLen ((halfK (kd a.code) + halfK (kd a.code) : K24)) =
          (toProgramme bd ce).keyLen (halfK (kd a.code)) + (toProgramme bd ce).keyLen (halfK (kd a.code)) :=
        (toProgramme bd ce).keyLen_add _ _
      rw [halfK_add hea] at h2; linarith
    · have h1 := keyLen_le ce bd _ hlb
      have h2 : (toProgramme bd ce).keyLen ((halfK (kd b.code) + halfK (kd b.code) : K24)) =
          (toProgramme bd ce).keyLen (halfK (kd b.code)) + (toProgramme bd ce).keyLen (halfK (kd b.code)) :=
        (toProgramme bd ce).keyLen_add _ _
      rw [halfK_add heb] at h2; linarith
    · show (toProgramme bd ce).msq ((halfK (kd a.code) + halfK (kd a.code) : K24)) *
        (toProgramme bd ce).msq ((halfK (kd b.code) + halfK (kd b.code) : K24)) ≤ _
      rw [halfK_add hea, halfK_add heb, msq_coord ce bd hm hamem, msq_coord ce bd hm hbmem]
      obtain ⟨ha0, -, -, -⟩ := coordsOK_facts' (check_coordsOK ce hc) a hamem
      obtain ⟨hb0, -, -, -⟩ := coordsOK_facts' (check_coordsOK ce hc) b hbmem
      have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
      have h' : ((a.orow.headD (0, 0)).1 : ℝ) * ((b.orow.headD (0, 0)).1 : ℝ) *
          2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) * 16 ^ nm.e ≤
          (nm.m : ℝ) * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) := by
        have hN : Int.toNat (a.orow.headD (0, 0)).1 * Int.toNat (b.orow.headD (0, 0)).1 *
            2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) * 16 ^ nm.e ≤
            nm.m * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) := by
          have e16 : (16 : ℕ) ^ nm.e = 2 ^ (4 * nm.e) := by rw [pow_mul]; norm_num
          rw [e16, mul_assoc _ (2 ^ _), ← pow_add]; exact hprod
        have := (Nat.cast_le (α := ℝ)).mpr hN
        push_cast at this
        rwa [show ((Int.toNat (a.orow.headD (0, 0)).1 : ℕ) : ℝ) = ((a.orow.headD (0, 0)).1 : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg ha0,
          show ((Int.toNat (b.orow.headD (0, 0)).1 : ℕ) : ℝ) = ((b.orow.headD (0, 0)).1 : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg hb0] at this
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      calc ((a.orow.headD (0, 0)).1 : ℝ) * 2 ^ (a.orow.headD (0, 0)).2 * (((b.orow.headD (0, 0)).1 : ℝ) *
            2 ^ (b.orow.headD (0, 0)).2) = ((a.orow.headD (0, 0)).1 : ℝ) * ((b.orow.headD (0, 0)).1 : ℝ) *
            2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) := by rw [pow_add]; ring
        _ ≤ (nm.m : ℝ) * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) / 16 ^ nm.e := by
            rw [le_div_iff₀ (by positivity)]; exact h'
        _ = (((nm.m : ℝ) / 2 ^ nm.e) ^ 2) ^ 2 * (ce.QO * ce.QO) := by
            rw [show (16 : ℝ) ^ nm.e = ((2 : ℝ) ^ nm.e) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            field_simp

theorem side_of (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) (k i : ℕ) :
    Small 15 (sideOf (ctC ce) (ntC ce) k i).1 ∧
      (toProgramme bd ce).SideOK (kd (sideOf (ctC ce) (ntC ce) k i).1)
        ((((sideOf (ctC ce) (ntC ce) k i).2.1 : ℕ) / 2 ^ (sideOf (ctC ce) (ntC ce) k i).2.2 : ℝ) ^ 2) := by
  unfold sideOf
  by_cases h0 : k = 0
  · rw [show Nat.beq k 0 = true from Nat.beq_eq.mpr h0, cond_true]
    exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
  rw [show Nat.beq k 0 = false from by
    rcases h' : Nat.beq k 0 with _ | _
    · rfl
    · exact absurd (Nat.beq_eq.mp h') h0, cond_false]
  by_cases h1 : k = 1
  · rw [show Nat.beq k 1 = true from Nat.beq_eq.mpr h1, cond_true]
    dsimp only
    rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 8 i with h | h
    · exact ⟨hs.codes.2.1 _ h, side_coord ce bd hs hm hc h⟩
    · unfold ctC; rw [h]; exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
  · rw [show Nat.beq k 1 = false from by
      rcases h' : Nat.beq k 1 with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h1, cond_false]
    dsimp only
    rcases btGet_mkBT_mem ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms 8 i with h | h
    · exact ⟨hs.codes.2.2.1 _ h, side_norm ce bd hs hm hc h⟩
    · unfold ntC; rw [h]; exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩

theorem bnd_eq (m1 e1 m2 e2 : ℕ) (h : e1 + e2 ≤ EB) :
    ((Nat.mul (Nat.mul m1 m2) (Nat.shiftLeft 1 (Nat.sub EB (Nat.add e1 e2))) : ℕ) : ℝ) / 2 ^ EB =
      ((m1 : ℝ) / 2 ^ e1) * ((m2 : ℝ) / 2 ^ e2) := by
  rw [shiftLeft_one, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  have e : (2 : ℝ) ^ EB = 2 ^ (EB - (e1 + e2)) * 2 ^ e1 * 2 ^ e2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp

theorem bound_cp (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {c : CPE} (hcp : c ∈ cpsC ce)
    {e : Ev} (hcode : e.code = c.code) (hcpe : e.cp = true) (hma : e.ma = c.ma) (hea : e.ea = c.ea)
    (hmb : e.mb = c.mb) (heb : e.eb = c.eb) (hok : evOK e = true) :
    (toProgramme bd ce).BoundOK (dp e.code) (bndE e) := by
  obtain ⟨x, hx, y, hy, h, h1, h2, h3, h4⟩ := cpList_mem ce.coords ce.coords (fun d hd => hd) _ c hcp
  unfold evOK at hok
  rw [hcpe, cond_true, Nat.ble_eq, Nat.add_eq] at hok
  have hb : bndE e = ((x.m : ℝ) / 2 ^ x.e) * ((y.m : ℝ) / 2 ^ y.e) := by
    unfold bndE Ev.bnd
    rw [hcpe, cond_true, hma, hmb, hea, heb, ← h1, ← h2, ← h3, ← h4]
    exact bnd_eq _ _ _ _ (by first | exact hok | (rw [hea, heb] at hok; exact hok))
  rw [hb, hcode, h, dp_pc ((hs.codes.2.1 x hx).lt_PM) ((hs.codes.2.1 y hy).lt_PM)]
  refine ⟨by positivity, kd x.code, kd y.code, kd x.code, kd y.code, _, _, rfl, rfl,
    side_coord ce bd hs hm hc hx, side_coord ce bd hs hm hc hy, ?_⟩
  exact le_of_eq (mul_pow _ _ _).symm

theorem bound_split (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {p : Split}
    (hP : PSmall 45 (evSplit (ctC ce) (ntC ce) p).code) (hok : evOK (evSplit (ctC ce) (ntC ce) p) = true) :
    (toProgramme bd ce).BoundOK (dp (evSplit (ctC ce) (ntC ce) p).code) (bndE (evSplit (ctC ce) (ntC ce) p)) := by
  obtain ⟨s1, o1⟩ := side_of ce bd hs hm hc p.k1 p.i1
  obtain ⟨s2, o2⟩ := side_of ce bd hs hm hc p.k2 p.i2
  set g1 := sideOf (ctC ce) (ntC ce) p.k1 p.i1
  set g2 := sideOf (ctC ce) (ntC ce) p.k2 p.i2
  have hcode : (evSplit (ctC ce) (ntC ce) p).code = p.code := rfl
  have hcp : (evSplit (ctC ce) (ntC ce) p).cp = false := rfl
  unfold evOK at hok
  rw [hcp, cond_false] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨-, hsum⟩, hle⟩ := hok
  have hsum' : p.code / PM + p.code % PM = g1.1 + g2.1 := Nat.beq_eq.mp hsum
  have hle' : g1.2.2 + g2.2.2 ≤ EB := Nat.ble_eq.mp hle
  have hb : bndE (evSplit (ctC ce) (ntC ce) p) = ((g1.2.1 : ℝ) / 2 ^ g1.2.2) * ((g2.2.1 : ℝ) / 2 ^ g2.2.2) :=
    bnd_eq _ _ _ _ hle'
  rw [hb]
  rw [hcode] at hP ⊢
  obtain ⟨a, c', ha, hc', hpc⟩ := hP
  obtain ⟨hmod, hdiv⟩ := pc_mod_div ha.lt_PM hc'.lt_PM
  have hdp : dp p.code = s(kd (max a c'), kd (min a c')) := by unfold dp; rw [hpc, hmod, hdiv]
  have hmx : Small 45 (max a c') := by rcases le_total a c' with h | h <;> simp [h, ha, hc']
  have hmn : Small 45 (min a c') := by rcases le_total a c' with h | h <;> simp [h, ha, hc']
  have hkey : kd (max a c') + kd (min a c') = kd g1.1 + kd g2.1 := by
    rw [← (kd_add hmx hmn (by norm_num)).1, ← (kd_add s1 s2 (by norm_num)).1]
    congr 1
    rw [← hsum', hpc, hmod, hdiv, Nat.add_comm]
  rw [hdp]
  refine ⟨by positivity, kd (max a c'), kd (min a c'), kd g1.1, kd g2.1, _, _, rfl, hkey, o1, o2, ?_⟩
  exact le_of_eq (mul_pow _ _ _).symm

theorem bound_event (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {e : Ev} (he : e ∈ UC ce)
    (hP : PSmall 45 e.code) : (toProgramme bd ce).BoundOK (dp e.code) (bndE e) := by
  have hok : evOK e = true := List.all_eq_true.mp (check_parts ce hc).1 e he
  rcases mergeEv_mem _ _ e he with h | h | ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h
    exact bound_cp ce bd hs hm hc hc' rfl rfl rfl rfl rfl rfl hok
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact bound_split ce bd hs hm hc hP hok
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    exact bound_cp ce bd hs hm hc hc' rfl rfl rfl rfl rfl rfl hok

theorem bounds_ok (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (c : Fin 3) :
    ∀ t ∈ (kapW ce c).support, (toProgramme bd ce).BoundOK t (BW ce c t) := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := support_sub ce c ht
  obtain ⟨hP, e, he, hcode⟩ := codes_props ce hc hs n hn
  have h : ∃ e ∈ UC ce, dp e.code = dp n ∧ PSmall 45 e.code := ⟨e, he, by rw [hcode], by rw [hcode]; exact hP⟩
  unfold BW
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  have key := bound_event ce bd hs hm hc h1 h3
  rw [h2] at key
  exact key

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundBounds

section Src_Distinct67_WPF_SoundTr

open Finset

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

theorem lget_eq {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by rw [lget, lget_eq d l k]; rfl

theorem dotI_nil (v : List ℤ) : dotI [] v = 0 := rfl
theorem dotI_cons_nil (x : ℤ) (u : List ℤ) : dotI (x :: u) [] = 0 := rfl
theorem dotI_cons (x y : ℤ) (u v : List ℤ) : dotI (x :: u) (y :: v) = x * y + dotI u v := rfl

theorem dotI_eq_sum : ∀ (u v : List ℤ), dotI u v = ∑ k ∈ range u.length, u.getD k 0 * v.getD k 0
  | [], v => by simp [dotI_nil]
  | x :: u, [] => by simp [dotI_cons_nil]
  | x :: u, y :: v => by
    rw [dotI_cons, dotI_eq_sum u v, List.length_cons, sum_range_succ']
    simp [add_comm]

theorem dotI_append : ∀ (a b a' b' : List ℤ), a.length = b.length →
    dotI (a ++ a') (b ++ b') = dotI a b + dotI a' b'
  | [], [], a', b', _ => by simp [dotI_nil]
  | x :: a, y :: b, a', b', h => by
    simp only [List.cons_append, dotI_cons]
    rw [dotI_append a b a' b' (by simpa using h)]; ring
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem dotI_flatten : ∀ (A B : List (List ℤ)), A.length = B.length →
    (∀ i < A.length, (A.getD i []).length = (B.getD i []).length) →
    dotI A.flatten B.flatten = ∑ i ∈ range A.length, dotI (A.getD i []) (B.getD i [])
  | [], [], _, _ => by simp [dotI_nil]
  | r :: A, s :: B, h1, h2 => by
    simp only [List.flatten_cons, List.length_cons]
    have h0 : r.length = s.length := by simpa using h2 0 (by simp)
    rw [dotI_append _ _ _ _ h0, dotI_flatten A B (by simpa using h1)
      (fun i hi => by simpa using h2 (i + 1) (by simp; omega)), sum_range_succ']
    simp [add_comm]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem dotI_map_range (n : ℕ) (f g : ℕ → ℤ) :
    dotI ((List.range n).map f) ((List.range n).map g) = ∑ k ∈ range n, f k * g k := by
  rw [dotI_eq_sum]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (e : β) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem WG_eq : WG = 400 := rfl

theorem dg_succ (B x k : ℕ) : dg B x (k + 1) = dg B (x / B) k := by
  unfold dg; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem spread_state (B : ℕ) : ∀ j : ℕ,
    (Nat.rec (motive := fun _ => ℕ × ℕ) (B, 0)
      (fun _ p => (Nat.shiftRight p.1 wF, Nat.add (Nat.shiftLeft p.2 WG) (Nat.mod p.1 (Nat.shiftLeft 1 wF)))) j) =
      (B / BF ^ j, ∑ k ∈ range j, dg BF B k * (2 ^ WG) ^ (j - 1 - k))
  | 0 => by simp
  | j + 1 => by
    simp only
    rw [spread_state B j]
    refine Prod.ext ?_ ?_
    · show Nat.shiftRight (B / BF ^ j) wF = B / BF ^ (j + 1)
      rw [shr_eq, Nat.div_div_eq_div_mul, pow_succ BF j]; rfl
    · show Nat.add (Nat.shiftLeft (∑ k ∈ range j, dg BF B k * (2 ^ WG) ^ (j - 1 - k)) WG)
        (Nat.mod (B / BF ^ j) (Nat.shiftLeft 1 wF)) = _
      rw [shl_eq, shiftLeft_one, nmod, Nat.add_eq, sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, dg]
        rfl

theorem spread_eq (n B : ℕ) : spread n B = ∑ k ∈ range n, dg BF B k * (2 ^ WG) ^ (n - 1 - k) := by
  unfold spread; rw [spread_state]

theorem dg_rev {n A k : ℕ} (hk : k < n) : dg BF (rev wF n A) k = dg BF A (n - 1 - k) := by
  rw [rev_eq, wF_eq]
  have e : ∑ i ∈ range n, dg (2 ^ 78) A i * (2 ^ 78) ^ (n - 1 - i) =
      ∑ j ∈ range n, dg BF A (n - 1 - j) * BF ^ j := by
    refine (sum_range_reflect (fun i => dg BF A i * BF ^ (n - 1 - i)) n).symm.trans ?_
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    show dg BF A (n - 1 - j) * BF ^ (n - 1 - (n - 1 - j)) = _
    congr 2
    omega
  rw [e, dg_sum (B := BF) (by norm_num) (fun j => dg BF A (n - 1 - j)) n k hk
    (fun i _ => Nat.mod_lt _ (by norm_num))]

theorem spread_rev (n A : ℕ) : spread n (rev wF n A) = ∑ k ∈ range n, dg BF A k * (2 ^ WG) ^ k := by
  rw [spread_eq]
  refine Eq.trans ?_ (sum_range_reflect (fun k => dg BF A k * (2 ^ WG) ^ k) n)
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [dg_rev hk]

theorem dg_slot {W n m : ℕ} (hW : 0 < W) (c : ℕ → ℕ) (d : ℕ → ℕ → ℕ)
    (hc : ∀ k < n, ∑ a ∈ range m, c a * d a k < W) {k : ℕ} (hk : k < n) :
    dg W (∑ a ∈ range m, c a * ∑ j ∈ range n, d a j * W ^ j) k = ∑ a ∈ range m, c a * d a k := by
  have e : ∑ a ∈ range m, c a * ∑ j ∈ range n, d a j * W ^ j =
      ∑ j ∈ range n, (∑ a ∈ range m, c a * d a j) * W ^ j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  rw [e, dg_sum hW _ n k hk hc]

theorem gPack_eq : ∀ (Ss : List ℕ) (li : List ℤ), Ss.length = li.length →
    gPack Ss li = (∑ a ∈ range li.length, (li.getD a 0).toNat * Ss.getD a 0,
      ∑ a ∈ range li.length, (-(li.getD a 0)).toNat * Ss.getD a 0, ∑ a ∈ range li.length, li.getD a 0)
  | [], [], _ => rfl
  | S :: Ss, c :: li, h => by
    have ih := gPack_eq Ss li (by simpa using h)
    show (Int.casesOn (motive := fun _ => ℕ × ℕ × ℤ) c
        (fun m => (Nat.add (Nat.mul m S) (gPack Ss li).1, (gPack Ss li).2.1,
          Int.add (Int.ofNat m) (gPack Ss li).2.2))
        (fun m => ((gPack Ss li).1, Nat.add (Nat.mul (Nat.add m 1) S) (gPack Ss li).2.1,
          Int.add (Int.negSucc m) (gPack Ss li).2.2))) = _
    rw [ih]
    simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    cases c with
    | ofNat m =>
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Int.toNat_natCast]; ring
      · simp
      · simp only [Int.add_def, Int.ofNat_eq_natCast]; ring
    | negSucc m =>
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only [Nat.add_eq, Nat.mul_eq, Int.neg_negSucc]
        rw [show (((m + 1 : ℕ) : ℤ)).toNat = m + 1 from Int.toNat_natCast _]; ring
      · simp only [Int.add_def]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem gInts_aux (s : ℤ) (w : ℕ) : ∀ (n P M : ℕ),
    (Nat.rec (motive := fun _ => ℕ → ℕ → List ℤ) (fun _ _ => [])
      (fun _ ih P M => Int.sub (Int.subNatNat (Nat.mod P (Nat.shiftLeft 1 w)) (Nat.mod M (Nat.shiftLeft 1 w)))
        (Int.mul (Int.ofNat offF) s) :: ih (Nat.shiftRight P w) (Nat.shiftRight M w)) n P M) =
      (List.range n).map fun k => ((dg (2 ^ w) P k : ℕ) : ℤ) - (dg (2 ^ w) M k : ℕ) - 2 ^ 33 * s
  | 0, _, _ => rfl
  | n + 1, P, M => by
    simp only
    rw [gInts_aux s w n, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl,
        show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, Int.subNatNat_eq_coe,
        show Int.ofNat offF = ((2 ^ 33 : ℕ) : ℤ) by rw [offF_eq]; rfl]
      simp only [dg, pow_zero, Nat.div_one, nmod, shiftLeft_one]
      push_cast; ring
    · refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, dg_succ, shr_eq]

theorem gInts_eq (n : ℕ) (g : ℕ × ℕ × ℤ) : gInts n g = (List.range n).map fun k =>
    ((dg (2 ^ WG) g.1 k : ℕ) : ℤ) - (dg (2 ^ WG) g.2.1 k : ℕ) - 2 ^ 33 * g.2.2 :=
  gInts_aux g.2.2 WG n g.1 g.2.1

def gv (rows : List ℕ) (n : ℕ) (li : List ℤ) (k : ℕ) : ℤ := ∑ a ∈ range n, li.getD a 0 * fint (rows.getD a 0) k

theorem gRow_eq {n : ℕ} {rows : List ℕ} {li : List ℤ} (hn : n ≤ 1000) (hrl : rows.length = n)
    (hr : ∀ A ∈ rows, rowOK n A = true) (hll : li.length = n) (hlb : ∀ x ∈ li, x.natAbs < 2 ^ 350) :
    gInts n (gPack (rows.map fun A => spread n (rev wF n A)) li) = (List.range n).map (gv rows n li) := by
  rw [gPack_eq _ _ (by simp [hrl, hll]), gInts_eq]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [hll]
  have hS : ∀ a ∈ range n, (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j := by
    intro a ha
    rw [mem_range] at ha
    rw [getD_map_lt _ _ 0 0 (by omega), spread_rev]
  have hd : ∀ a < n, ∀ j < n, dg BF (rows.getD a 0) j < 2 ^ 34 := fun a ha j hj =>
    (rowOK_digits (hr _ (getD_mem _ _ (by omega)))).2 j hj
  have hab : ∀ a < n, (li.getD a 0).natAbs < 2 ^ 350 := fun a ha => hlb _ (getD_mem _ _ (by omega))
  have hbound : ∀ c : ℕ → ℕ, (∀ a < n, c a < 2 ^ 350) →
      ∀ j < n, ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j < 2 ^ WG := by
    intro c hc j hj
    calc ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j ≤ ∑ _a ∈ range n, 2 ^ 350 * 2 ^ 34 := by
          refine sum_le_sum fun a ha => ?_
          rw [mem_range] at ha
          exact Nat.mul_le_mul (hc a ha).le (hd a ha j hj).le
      _ = n * 2 ^ 384 := by rw [sum_const, card_range, smul_eq_mul, ← pow_add]
      _ ≤ 1000 * 2 ^ 384 := Nat.mul_le_mul_right _ hn
      _ < 2 ^ 16 * 2 ^ 384 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ WG := by rw [← pow_add, WG_eq]
  have hP : ∑ a ∈ range n, (li.getD a 0).toNat * (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ a ∈ range n, (li.getD a 0).toNat * ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j :=
    sum_congr rfl fun a ha => by rw [hS a ha]
  have hM : ∑ a ∈ range n, (-(li.getD a 0)).toNat * (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ a ∈ range n, (-(li.getD a 0)).toNat * ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j :=
    sum_congr rfl fun a ha => by rw [hS a ha]
  rw [hP, hM, dg_slot (by positivity) _ _ (hbound _ fun a ha => by have := hab a ha; omega) hk,
    dg_slot (by positivity) _ _ (hbound _ fun a ha => by have := hab a ha; omega) hk]
  unfold gv fint
  push_cast
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := Int.toNat_sub_toNat_neg (li.getD a 0)
  linear_combination ((dg BF (rows.getD a 0) k : ℕ) : ℤ) * h

theorem trN2_eq {n : ℕ} {rows : List ℕ} {LN DN : List (List ℤ)} (hn : n ≤ 1000) (hrl : rows.length = n)
    (hr : ∀ A ∈ rows, rowOK n A = true) (hLl : LN.length = 4) (hLr : ∀ r ∈ LN, r.length = n)
    (hLb : ∀ r ∈ LN, ∀ x ∈ r, x.natAbs < 2 ^ 350) (hDl : DN.length = 4) (hDr : ∀ r ∈ DN, r.length = 4) :
    trN2 n rows LN DN = ∑ i ∈ range 4, ∑ j ∈ range 4, (DN.getD i []).getD j 0 *
      ∑ k ∈ range n, gv rows n (LN.getD i []) k * gv rows n (LN.getD j []) k := by
  unfold trN2
  simp only
  have hG : (LN.map fun li => gInts n (gPack (rows.map fun A => spread n (rev wF n A)) li)) =
      LN.map fun li => (List.range n).map (gv rows n li) :=
    List.map_congr_left fun li hli => gRow_eq hn hrl hr (hLr li hli) (hLb li hli)
  rw [hG, List.map_map]
  have hGG : ((fun gi => (LN.map fun li => (List.range n).map (gv rows n li)).map fun gj => dotI gi gj) ∘
      fun li => (List.range n).map (gv rows n li)) =
      fun li => LN.map fun lj => ∑ k ∈ range n, gv rows n li k * gv rows n lj k := by
    funext li
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun lj _ => ?_
    simp only [Function.comp_apply, dotI_map_range]
  rw [hGG, dotI_flatten _ _ (by simp [hDl, hLl]) ?_, hDl]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [getD_map_lt _ _ [] [] (by omega), dotI_eq_sum, hDr _ (getD_mem _ _ (by omega))]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [getD_map_lt _ _ [] 0 (by omega)]
  · intro i hi
    rw [getD_map_lt _ _ [] [] (by omega), hDr _ (getD_mem _ _ hi), List.length_map, hLl]

theorem sum_rev3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun a _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := sum_congr rfl fun c _ => sum_comm

theorem sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := sum_comm

theorem trace_alg {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ] (F : ι → δ → ℝ) (L : κ → ι → ℝ)
    (E : κ → κ → ℝ) :
    ∑ a, ∑ b, (∑ d, F a d * F b d) * ∑ l, (∑ i, L i a * E i l) * L l b =
      ∑ i, ∑ l, E i l * ∑ d, (∑ a, L i a * F a d) * (∑ b, L l b * F b d) := by
  have h1 : ∀ a b, (∑ d, F a d * F b d) * ∑ l, (∑ i, L i a * E i l) * L l b =
      ∑ l, ∑ i, (∑ d, F a d * F b d) * (L i a * E i l * L l b) := by
    intro a b
    generalize (∑ d, F a d * F b d) = Z
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul, mul_sum]
  have h2 : ∀ i l, E i l * ∑ d, (∑ a, L i a * F a d) * (∑ b, L l b * F b d) =
      ∑ a, ∑ b, (∑ d, F a d * F b d) * (L i a * E i l * L l b) := by
    intro i l
    simp only [sum_mul, mul_sum]
    rw [sum_rev3]
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun d _ => ?_
    ring
  simp only [h1, h2]
  exact sum_comm4 _

variable (ce : Cert) (bd : Base)

theorem check_blocks (hc : check ce = true) : ce.blocks.all (blockOK ce) = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem check_dinv (hc : check ce = true) : dinvOK ce.QDD ce.QD ce.DDN ce.DN = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem y1m_facts (hc : check ce = true) (hs : StructOK ce) :
    ce.coords.length ≤ 1000 ∧ ∀ A ∈ ce.y1m, rowOK ce.coords.length A = true := by
  obtain ⟨hne, -, hmom, -, hn, -, hg, hyl⟩ := hs.z0
  have hb0 : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    cases h : ce.blocks with
    | nil => exact absurd h hne
    | cons b l => simp
  have hok : blockOK ce (ce.blocks.headD dfltBlock) = true := List.all_eq_true.mp (check_blocks ce hc) _ hb0
  refine ⟨?_, ?_⟩
  · have := (hs.mom _ hb0 hmom).2.1
    omega
  · intro A hA
    have hA' : A ∈ (ce.coords.zip ce.y1m).map Prod.snd := by
      rw [List.map_snd_zip (by omega)]; exact hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA'
    have hmem : ((0 : ℕ), [(false, p.1.code, (0 : ℕ))], [p.2]) ∈ (ce.blocks.headD dfltBlock).groups.map
        (fun g => (g.lo, g.u.map (fun t => (t.neg, t.A, t.C)), g.rows)) := by
      rw [hg]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨g, hgm, hgeq⟩ := List.mem_map.mp hmem
    have hrows : g.rows = [p.2] := congrArg (fun x => x.2.2) hgeq
    unfold blockOK at hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    have := (hok.1.1 g (List.mem_append_left _ hgm)).1 p.2 (by rw [hrows]; simp)
    rwa [hn] at this

theorem dinvOK_spec {QDD QD : ℕ} {DDN DN : List (List ℤ)} (h : dinvOK QDD QD DDN DN = true) {i j : ℕ}
    (hi : i < 4) (hj : j < 4) :
    dotI (DDN.getD i []) (DN.map fun r => r.getD j 0) = if i = j then ((QDD * QD : ℕ) : ℤ) else 0 := by
  unfold dinvOK at h
  rw [List.all_eq_true] at h
  have h1 := h i (by simp; omega)
  rw [List.all_eq_true] at h1
  have h2 := h1 j (by simp; omega)
  rw [decide_eq_true_eq] at h2
  rw [h2]
  cases hb : Nat.beq i j
  · rw [if_neg (Nat.ne_of_beq_eq_false hb)]; rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true hb)]; rfl

theorem dinv_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) :
    (toProgramme bd ce).Dmat⁻¹ = Matrix.of fun i l : Fin (toProgramme bd ce).K =>
      ((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD := by
  obtain ⟨-, -, hDl, hDr, hDDl, hDDr, -, -, hQD, hQDD, -, -⟩ := hs.dims
  have hD : (toProgramme bd ce).Dmat = Matrix.of fun i l : Fin (toProgramme bd ce).K =>
      ((lget 0 (lget [] ce.DDN i) l : ℤ) : ℝ) / ce.QDD := by
    ext i l; exact hm.dmat i l
  rw [hD]
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, lget_eq]
  have hi : (i : ℕ) < 4 := i.2
  have hj : (j : ℕ) < 4 := j.2
  have h := dinvOK_spec (check_dinv ce hc) hi hj
  rw [dotI_eq_sum, hDDr _ (getD_mem _ _ (by omega))] at h
  have h' : ∑ k : Fin (toProgramme bd ce).K, (ce.DDN.getD i []).getD k 0 * (ce.DN.getD k []).getD j 0 =
      if (i : ℕ) = j then ((ce.QDD * ce.QD : ℕ) : ℤ) else 0 := by
    rw [← h, Finset.sum_range]
    exact sum_congr rfl fun k _ => by
      have hk : (k : ℕ) < 4 := k.2
      rw [getD_map_lt _ _ [] 0 (by omega)]
  have hQ : (ce.QDD : ℝ) * ce.QD ≠ 0 := by positivity
  have e : ∑ k : Fin (toProgramme bd ce).K, (((ce.DDN.getD i []).getD k 0 : ℤ) : ℝ) / ce.QDD *
      ((((ce.DN.getD k []).getD j 0 : ℤ) : ℝ) / ce.QD) =
      ((∑ k : Fin (toProgramme bd ce).K, (ce.DDN.getD i []).getD k 0 * (ce.DN.getD k []).getD j 0 : ℤ) : ℝ) /
        (ce.QDD * ce.QD) := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [e, h']
  by_cases hij : i = j
  · rw [if_pos (congrArg Fin.val hij), if_pos hij]
    push_cast
    exact div_self hQ
  · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
    simp

theorem tr_eq_of (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce)
    (hLb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 350) :
    ((trN2 ce.coords.length ce.y1m ce.LN ce.DN : ℤ) : ℝ) /
      ((Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64) : ℕ) : ℝ) =
      ∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b := by
  obtain ⟨hLl, hLr, hDl, hDr, -, -, -, hQL, hQD, -, -, -⟩ := hs.dims
  obtain ⟨hn, hr⟩ := y1m_facts ce hc hs
  have hyl : ce.y1m.length = ce.coords.length := hs.z0.2.2.2.2.2.2.2
  rw [trN2_eq hn hyl hr hLl hLr hLb hDl hDr]
  have hL : (toProgramme bd ce).Lmat =
      Matrix.of fun (i : Fin (toProgramme bd ce).K) (a : Fin (toProgramme bd ce).N) =>
        ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL := by
    ext i a; exact hm.lmat i a
  have hMt' : ∀ a b : Fin (toProgramme bd ce).N, (toProgramme bd ce).Mtap a b =
      ∑ l : Fin (toProgramme bd ce).K, (∑ i : Fin (toProgramme bd ce).K,
        ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL * (((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD)) *
          (((lget 0 (lget [] ce.LN l) b : ℤ) : ℝ) / ce.QL) := by
    intro a b
    rw [Programme.Mtap, hL, dinv_eq ce bd hc hs hm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hMt : ∀ a b : Fin ce.coords.length, (toProgramme bd ce).Mtap a b =
      ∑ l : Fin 4, (∑ i : Fin 4, ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL *
        (((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD)) * (((lget 0 (lget [] ce.LN l) b : ℤ) : ℝ) / ce.QL) :=
    hMt'
  simp only [hMt, Z0W, Matrix.of_apply]
  rw [trace_alg]
  simp only [lget_eq, Finset.sum_range, Nat.mul_eq, shiftLeft_one, gv]
  push_cast
  have hQL' : (ce.QL : ℝ) ≠ 0 := by positivity
  have hQD' : (ce.QD : ℝ) ≠ 0 := by positivity
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun l _ => ?_
  have e1 : ∀ (i : Fin 4) (d : Fin ce.coords.length), ∑ a : Fin ce.coords.length,
      (((ce.LN.getD i []).getD a 0 : ℤ) : ℝ) / ce.QL * ((fint (ce.y1m.getD a 0) d : ℝ) / 2 ^ 32) =
      (∑ a : Fin ce.coords.length, (((ce.LN.getD i []).getD a 0 : ℤ) : ℝ) * (fint (ce.y1m.getD a 0) d : ℝ)) /
        (ce.QL * 2 ^ 32) := by
    intro i d
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    field_simp
  simp only [e1]
  rw [mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun d _ => ?_
  field_simp
  ring

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundTr

section Src_Distinct67_WPF_SoundBP

open MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ OVB

section Offset

variable (O : ℕ)

def ivO (x : Item) : ℤ := (x.2 : ℤ) - (O : ℤ)

def lfO (f : ℕ → ℤ) (l : List Item) : ℤ := (l.map fun x => ivO O x * f x.1).sum

def massO (l : List Item) : ℕ := (l.map fun x => (ivO O x).natAbs).sum

variable {O}

@[simp] theorem lfO_nil (f : ℕ → ℤ) : lfO O f [] = 0 := rfl

@[simp] theorem lfO_cons (f : ℕ → ℤ) (x : Item) (l : List Item) :
    lfO O f (x :: l) = ivO O x * f x.1 + lfO O f l := by simp [lfO]

@[simp] theorem lfO_append (f : ℕ → ℤ) (l l' : List Item) : lfO O f (l ++ l') = lfO O f l + lfO O f l' := by
  simp [lfO]

@[simp] theorem massO_nil : massO O [] = 0 := rfl

@[simp] theorem massO_cons (x : Item) (l : List Item) : massO O (x :: l) = (ivO O x).natAbs + massO O l := by
  simp [massO]

@[simp] theorem massO_append (l l' : List Item) : massO O (l ++ l') = massO O l + massO O l' := by
  simp [massO]

theorem mergeO_nil (ys : List Item) : mergeO O [] ys = ys := rfl

theorem mergeO_cons_nil (x : Item) (xs : List Item) : mergeO O (x :: xs) [] = x :: xs := rfl

theorem mergeO_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    mergeO O (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) O) :: mergeO O xs ys) (x :: mergeO O xs (y :: ys)))
      (y :: mergeO O (x :: xs) ys) := rfl

theorem mergeO_lf (f : ℕ → ℤ) :
    ∀ (xs ys : List Item), massO O xs + massO O ys ≤ O →
      lfO O f (mergeO O xs ys) = lfO O f xs + lfO O f ys ∧ massO O (mergeO O xs ys) ≤ massO O xs + massO O ys ∧
        (mergeO O xs ys).length ≤ xs.length + ys.length
  | [], ys, _ => by simp [mergeO_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [mergeO_cons_nil]
    | cons y ys ihy =>
      rw [mergeO_cons_cons]
      simp only [massO_cons] at h
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs ys (by omega)
          have hc : ivO O (x.1, Nat.sub (Nat.add x.2 y.2) O) = ivO O x + ivO O y := by
            have e : Nat.sub (Nat.add x.2 y.2) O = x.2 + y.2 - O := rfl
            unfold ivO at h ⊢
            dsimp only
            rw [e]
            omega
          refine ⟨?_, ?_, ?_⟩
          · rw [lfO_cons, hc, h1]; simp only [lfO_cons, heq]; ring
          · rw [massO_cons, hc, massO_cons, massO_cons]
            have := Int.natAbs_add_le (ivO O x) (ivO O y)
            omega
          · simp only [List.length_cons]; omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs (y :: ys) (by rw [massO_cons]; omega)
          refine ⟨?_, ?_, ?_⟩
          · simp only [lfO_cons, h1]; ring
          · simp only [massO_cons] at h2 ⊢; omega
          · simp only [List.length_cons] at h3 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2, h3⟩ := ihy (by rw [massO_cons]; omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [lfO_cons] at h1 ⊢; rw [h1]; ring
        · simp only [massO_cons] at h2 ⊢; omega
        · simp only [List.length_cons] at h3 ⊢; omega

def lfsO (f : ℕ → ℤ) (ls : List (List Item)) : ℤ := (ls.map (lfO O f)).sum
def masssO (ls : List (List Item)) : ℕ := (ls.map (massO O)).sum
def lensO (ls : List (List Item)) : ℕ := (ls.map List.length).sum

@[simp] theorem lfsO_nil (f : ℕ → ℤ) : lfsO (O := O) f [] = 0 := rfl
@[simp] theorem lfsO_cons (f : ℕ → ℤ) (l : List Item) (ls : List (List Item)) :
    lfsO (O := O) f (l :: ls) = lfO O f l + lfsO (O := O) f ls := by simp [lfsO]
@[simp] theorem masssO_nil : masssO (O := O) [] = 0 := rfl
@[simp] theorem masssO_cons (l : List Item) (ls : List (List Item)) :
    masssO (O := O) (l :: ls) = massO O l + masssO (O := O) ls := by simp [masssO]
@[simp] theorem lensO_nil : lensO [] = 0 := rfl
@[simp] theorem lensO_cons (l : List Item) (ls : List (List Item)) : lensO (l :: ls) = l.length + lensO ls := by
  simp [lensO]

def mpO (O : ℕ) (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO O a l :: ih none) o) ls

theorem mpO_lf (f : ℕ → ℤ) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masssO (O := O) (optL o) + masssO (O := O) ls ≤ O →
      lfsO (O := O) f (mpO O ls o) = lfsO (O := O) f (optL o) + lfsO (O := O) f ls ∧
        masssO (O := O) (mpO O ls o) ≤ masssO (O := O) (optL o) + masssO (O := O) ls ∧
        lensO (mpO O ls o) ≤ lensO (optL o) + lensO ls
  | [], none, _ => by simp [mpO, optL]
  | [], some a, _ => by simp [mpO, optL]
  | l :: ls, none, h => by
    have := mpO_lf f ls (some l) (by simpa [optL] using h)
    have e : mpO O (l :: ls) none = mpO O ls (some l) := rfl
    rw [e]
    simpa [optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masssO_cons, masssO_nil, add_zero] at h
    obtain ⟨h1, h2, h5⟩ := mergeO_lf (O := O) f a l (by omega)
    obtain ⟨h3, h4, h6⟩ := mpO_lf f ls none (by simp [optL]; omega)
    have e : mpO O (l :: ls) (some a) = mergeO O a l :: mpO O ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfsO_cons, lfsO_nil, masssO_cons, masssO_nil, lensO_cons, lensO_nil, zero_add,
      add_zero] at h3 h4 h6 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h3]; ring
    · omega
    · omega

theorem iterO_lf (f : ℕ → ℤ) : ∀ (k : ℕ) (ls : List (List Item)), masssO (O := O) ls ≤ O →
    lfsO (O := O) f (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) =
        lfsO (O := O) f ls ∧
      masssO (O := O) (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤
        masssO (O := O) ls ∧
      lensO (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤ lensO ls
  | 0, ls, _ => ⟨rfl, le_rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2, h3⟩ := iterO_lf f k ls h
    obtain ⟨h4, h5, h6⟩ := mpO_lf f
      (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) none
      (by simp [optL]; omega)
    simp only [optL, Option.elim, lfsO_nil, masssO_nil, lensO_nil, zero_add] at h4 h5 h6
    exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩

theorem singles_lfO (f : ℕ → ℤ) : ∀ l : List Item,
    lfsO (O := O) f (singles l) = lfO O f l ∧ masssO (O := O) (singles l) = massO O l ∧ lensO (singles l) = l.length
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2, h3⟩ := singles_lfO f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfsO_cons, masssO_cons, lensO_cons, h1, h2, h3]
    simp [add_comm]

theorem flat_lfO (f : ℕ → ℤ) : ∀ ls : List (List Item),
    lfO O f (flat ls) = lfsO (O := O) f ls ∧ massO O (flat ls) = masssO (O := O) ls ∧ (flat ls).length = lensO ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2, h3⟩ := flat_lfO f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lfO_append, massO_append, List.length_append, h1, h2, h3]
    simp

theorem msortO_eq (l : List Item) :
    msortO O l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20) :=
  rfl

theorem msortO_lf (f : ℕ → ℤ) (l : List Item) (h : massO O l ≤ O) :
    lfO O f (msortO O l) = lfO O f l ∧ (msortO O l).length ≤ l.length := by
  obtain ⟨s1, s2, s3⟩ := singles_lfO (O := O) f l
  obtain ⟨r1, r2, r3⟩ := iterO_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2, f3⟩ := flat_lfO (O := O) f
    (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20)
  rw [msortO_eq]
  exact ⟨by rw [f1, r1, s1], by rw [f3]; omega⟩

end Offset

def psA {α : Type} (add : α → α → α) (l : List α) : Option α → List α :=
  List.rec (motive := fun _ => Option α → List α) (fun o => Option.rec [] (fun a => [a]) o)
    (fun t _ ih o => Option.rec (ih (some t)) (fun a => add a t :: ih none) o) l

theorem psA_sum {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) :
    ∀ (l : List α), (psA add l none).sum = l.sum ∧ (psA add l none).length * 2 ≤ l.length + 1 ∧
      ∀ a, (psA add l (some a)).sum = a + l.sum ∧ (psA add l (some a)).length * 2 ≤ l.length + 2
  | [] => by
    refine ⟨rfl, by simp [psA], fun a => ?_⟩
    have e : psA add [] (some a) = [a] := rfl
    rw [e]; simp
  | t :: l => by
    obtain ⟨h1, h2, h3⟩ := psA_sum add hadd l
    have e1 : psA add (t :: l) none = psA add l (some t) := rfl
    refine ⟨?_, ?_, fun a => ?_⟩
    · rw [e1, (h3 t).1, List.sum_cons]
    · rw [e1]; have := (h3 t).2; simp only [List.length_cons]; omega
    · have e2 : psA add (t :: l) (some a) = add a t :: psA add l none := rfl
      rw [e2, List.sum_cons, h1, hadd, List.sum_cons, add_assoc]
      refine ⟨rfl, ?_⟩
      simp only [List.length_cons]; omega

theorem bsum_iter_succ {β : Type} (s : β → β) (x : β) : ∀ k : ℕ,
    Nat.rec (motive := fun _ => β) x (fun _ y => s y) (k + 1) = Nat.rec (motive := fun _ => β) (s x) (fun _ y => s y) k
  | 0 => rfl
  | k + 1 => by
    show s (Nat.rec (motive := fun _ => β) x (fun _ y => s y) (k + 1)) = s (Nat.rec (motive := fun _ => β) (s x) (fun _ y => s y) k)
    rw [bsum_iter_succ s x k]

theorem bsum_iter {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) :
    ∀ (k : ℕ) (l : List α), l.length ≤ 2 ^ k →
      (Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) k).sum = l.sum ∧
        (Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) k).length ≤ 1
  | 0, l, h => ⟨rfl, by simpa using h⟩
  | k + 1, l, h => by
    rw [bsum_iter_succ]
    obtain ⟨h1, h2, -⟩ := psA_sum add hadd l
    have e : pairSum add l = psA add l none := rfl
    obtain ⟨h3, h4⟩ := bsum_iter add hadd k (pairSum add l) (by rw [e, pow_succ] at *; omega)
    rw [h3, e, h1]
    exact ⟨rfl, h4⟩

theorem bsum_eq_sum {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) (l : List α)
    (hl : l.length ≤ 2 ^ 24) : bsum 0 add l = l.sum := by
  obtain ⟨h1, h2⟩ := bsum_iter add hadd 24 l hl
  unfold bsum
  generalize Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) 24 = r at h1 h2
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at h1 ⊢; exact h1
  · simp at h1 ⊢; exact h1
  · simp at h2

theorem sortedStrict_aux : ∀ (l : List Item) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun x _ ih lo => Nat.ble lo x.1 && ih (Nat.add x.1 1)) l) lo = true →
      (l.map Prod.fst).Pairwise (· < ·) ∧ ∀ x ∈ l, lo ≤ x.1
  | [], _, _ => by simp
  | x :: l, lo, h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : lo ≤ x.1 := Nat.ble_eq.mp h1
    obtain ⟨ih1, ih2⟩ := sortedStrict_aux l (Nat.add x.1 1) h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih1⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := ih2 y hy; rw [Nat.add_eq] at this; omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1'
      · have := ih2 y hy; rw [Nat.add_eq] at this; omega

theorem sortedStrict_pw {l : List Item} (h : sortedStrict l = true) : (l.map Prod.fst).Pairwise (· < ·) :=
  (sortedStrict_aux l 0 h).1

variable (ce : Cert) (bd : Base)

def clC : ℕ := Nat.div (Tsc ce) ce.Sloc
def qC : ℕ := Nat.div ce.Sloc ce.Smom
def cmC : ℕ := Nat.mul (clC ce) (qC ce)
def cmeC : ℕ := v2n (cmC ce)
def cmoC : ℕ := Nat.shiftRight (cmC ce) (cmeC ce)

noncomputable def evsC : List Ev :=
  fill (UC ce) (alignV (UC ce) (Xc ce 0)) (alignV (UC ce) (Xc ce 1)) (alignV (UC ce) (Xc ce 2))
    (alignV (UC ce) (Yc ce 0)) (alignV (UC ce) (Yc ce 1)) (alignV (UC ce) (Yc ce 2))

noncomputable def csC : List (Item × ℕ × ℕ) := (evsC ce).map (evC (clC ce) (qC ce) (cmoC ce) (cmeC ce))

noncomputable def BPC : ℤ := bsum 0 Int.add ((msortO OVB ((csC ce).map fun x => x.1)).map fun x =>
  Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))

noncomputable def EIC : ℕ :=
  Nat.add (bsum 0 Nat.add ((csC ce).map fun x => x.2.1)) (Nat.mul (bsum 0 Nat.add ((csC ce).map fun x => x.2.2)) (cmC ce))

def bpW (cl q cmo : ℕ) (e : Ev) : ℤ :=
  cond e.pure (cond e.cp (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on) 0)
    (cond e.cp (Int.mul (vval cl q e.k2 e.x2 e.y2) e.on) 0)

def bpK (cme : ℕ) (e : Ev) : ℕ := cond e.cp (cond e.pure (Nat.add e.ot cme) e.ot) 0

noncomputable def finalOKWith (ce : Cert) (outs : List (List Item)) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let q := Nat.div ce.Sloc ce.Smom
  let cm := Nat.mul cl q
  let cmo := Nat.shiftRight cm (v2n cm)
  let ct := mkBT 8 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 8 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
  let evs := fill U (alignV U (classList 0 false ce.blocks outs)) (alignV U (classList 1 false ce.blocks outs))
    (alignV U (classList 2 false ce.blocks outs)) (alignV U (classList 0 true ce.blocks outs))
    (alignV U (classList 1 true ce.blocks outs)) (alignV U (classList 2 true ce.blocks outs))
  Nat.ble ce.splits.length (Nat.shiftLeft 1 23) &&
    evs.all fun e => Nat.ble (Int.natAbs (bpW cl q cmo e)) (Nat.shiftLeft 1 2376)

noncomputable def finalOK (ce : Cert) : Bool := finalOKWith ce (ce.blocks.map (blockOut ce))

theorem finalOK_facts (hf : finalOK ce = true) : ce.splits.length ≤ 2 ^ 23 ∧
    ∀ e ∈ evsC ce, (bpW (clC ce) (qC ce) (cmoC ce) e).natAbs ≤ 2 ^ 2376 := by
  have h := hf
  unfold finalOK finalOKWith at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, fun e he => ?_⟩
  · have := Nat.ble_eq.mp h.1; rwa [shiftLeft_one] at this
  · have := Nat.ble_eq.mp (h.2 e he); rwa [shiftLeft_one] at this

theorem check_more_bp (hc : check ce = true) :
    sortedStrict ((UC ce).map fun e => (e.code, 0)) = true ∧
      sortedStrict (Xc ce 0) = true ∧ sortedStrict (Xc ce 1) = true ∧ sortedStrict (Xc ce 2) = true ∧
      sortedStrict (Yc ce 0) = true ∧ sortedStrict (Yc ce 1) = true ∧ sortedStrict (Yc ce 2) = true ∧
      Nat.beq (Nat.mod ce.Sloc ce.Smom) 0 = true ∧ Nat.beq (Nat.mod (Tsc ce) ce.Sloc) 0 = true ∧
      Nat.ble 1 (cmC ce) = true ∧ Nat.beq (Nat.shiftLeft (cmoC ce) (cmeC ce)) (cmC ce) = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

theorem UC_sorted (hc : check ce = true) : ((UC ce).map Ev.code).Pairwise (· < ·) := by
  have h := sortedStrict_pw (check_more_bp ce hc).1
  have e : ((UC ce).map fun e => (e.code, 0)).map Prod.fst = (UC ce).map Ev.code := by rw [List.map_map]; rfl
  rw [e] at h; exact h

theorem UC_nodup (hc : check ce = true) : ((UC ce).map Ev.code).Nodup := (UC_sorted ce hc).imp ne_of_lt

theorem UC_inj (hc : check ce = true) {e u : Ev} (he : e ∈ UC ce) (hu : u ∈ UC ce) (h : e.code = u.code) : e = u :=
  List.inj_on_of_nodup_map (UC_nodup ce hc) he hu h

theorem clq_eq (hc : check ce = true) (hs : StructOK ce) : clC ce * qC ce = cmS ce := by
  obtain ⟨-, -, -, -, -, -, -, h20, h21, -⟩ := check_more_bp ce hc
  have hd1 : ce.Sloc ∣ Tsc ce := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h21)
  have hd2 : ce.Smom ∣ ce.Sloc := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h20)
  have hp1 : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  have hp2 : 0 < ce.Sloc := hs.dims.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨b, hb⟩ := hd2
  unfold clC qC cmS
  rw [ndiv, ndiv, ndiv, ha, Nat.mul_div_cancel_left _ hp2, hb, Nat.mul_div_cancel_left _ hp1, mul_assoc,
    Nat.mul_div_cancel_left _ hp1, mul_comm]

theorem cmo_eq (hc : check ce = true) : cmoC ce * 2 ^ cmeC ce = clC ce * qC ce := by
  have h := Nat.beq_eq.mp (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.2
  rw [shl_eq] at h
  rw [h]; rfl

theorem Tsc_pos_bp (hc : check ce = true) : 0 < Tsc ce := by
  have h := Nat.ble_eq.mp (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.1
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  unfold cmC clC at h
  rw [hT, ndiv, Nat.zero_div, Nat.mul_eq, zero_mul] at h
  omega

def nval : List Item → ℕ → ℕ
  | [], _ => OV
  | x :: l, n => if x.1 = n then x.2 else nval l n

theorem nval_of_forall {l : List Item} {n : ℕ} (h : ∀ x ∈ l, x.1 ≠ n) : nval l n = OV := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [nval, if_neg (h x List.mem_cons_self)]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem valAt_zero_of_forall {l : List Item} {n : ℕ} (h : ∀ x ∈ l, x.1 ≠ n) : valAt l n = 0 := by
  unfold valAt
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simpa using h x hx)]
  rfl

theorem nval_sub {l : List Item} (hl : (l.map Prod.fst).Pairwise (· < ·)) (n : ℕ) :
    ((nval l n : ℕ) : ℤ) - (OV : ℤ) = valAt l n := by
  induction l with
  | nil => simp [nval, valAt]
  | cons x l ih =>
    rw [List.map_cons, List.pairwise_cons] at hl
    by_cases hx : x.1 = n
    · have h0 : valAt l n = 0 := valAt_zero_of_forall fun y hy => by
        have := hl.1 _ (List.mem_map_of_mem hy); omega
      simp only [nval, if_pos hx]
      unfold valAt at h0 ⊢
      rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.sum_cons, h0, add_zero]
      rfl
    · simp only [nval, if_neg hx]
      rw [ih hl.2]
      unfold valAt
      rw [List.filter_cons_of_neg (by simpa using hx)]

theorem alignV_nil' : ∀ U : List Ev, alignV U [] = U.map fun u => nval [] u.code
  | [] => rfl
  | u :: U => by
    show OV :: alignV U [] = _
    rw [alignV_nil' U]; rfl

theorem alignV_eq : ∀ (U : List Ev) (l : List Item), (U.map Ev.code).Pairwise (· < ·) →
    (l.map Prod.fst).Pairwise (· < ·) → alignOK U l = true → alignV U l = U.map fun u => nval l u.code
  | [], l, _, _, _ => rfl
  | u :: U, [], _, _, _ => alignV_nil' _
  | u :: U, x :: l, hU, hl, h => by
    have eV : alignV (u :: U) (x :: l) =
        cond (Nat.beq x.1 u.code) (x.2 :: alignV U l) (OV :: alignV U (x :: l)) := rfl
    have eO : alignOK (u :: U) (x :: l) =
        cond (Nat.beq x.1 u.code) (alignOK U l) (Nat.blt u.code x.1 && alignOK U (x :: l)) := rfl
    have hl' := hl
    rw [List.map_cons, List.pairwise_cons] at hU hl'
    rw [eV, List.map_cons]
    rw [eO] at h
    by_cases hx : x.1 = u.code
    · rw [show Nat.beq x.1 u.code = true from Nat.beq_eq.mpr hx, cond_true] at h ⊢
      rw [alignV_eq U l hU.2 hl'.2 h]
      congr 1
      · simp [nval, hx]
      · refine List.map_congr_left fun u' hu' => ?_
        have : u.code < u'.code := hU.1 _ (List.mem_map_of_mem hu')
        simp only [nval]; rw [if_neg (by omega)]
    · rw [show Nat.beq x.1 u.code = false from by
        rcases h' : Nat.beq x.1 u.code with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hx, cond_false] at h ⊢
      rw [Bool.and_eq_true] at h
      have hlt : u.code < x.1 := Nat.blt_eq.mp h.1
      rw [alignV_eq U (x :: l) hU.2 hl h.2]
      congr 1
      simp only [nval, if_neg hx]
      refine (nval_of_forall fun y hy => ?_).symm
      have := hl'.1 _ (List.mem_map_of_mem hy); omega

def withV (u : Ev) (a b c d e f : ℕ) : Ev :=
  ⟨u.code, u.cp, u.ma, u.ea, u.mb, u.eb, u.on, u.ot, u.k0, u.k1, u.k2, a, b, c, d, e, f, u.sp, u.g1c, u.g1m,
    u.g1e, u.g2c, u.g2m, u.g2e⟩

theorem fill_map (g0 g1 g2 g3 g4 g5 : Ev → ℕ) : ∀ U : List Ev,
    fill U (U.map g0) (U.map g1) (U.map g2) (U.map g3) (U.map g4) (U.map g5) =
      U.map fun u => withV u (g0 u) (g1 u) (g2 u) (g3 u) (g4 u) (g5 u)
  | [] => rfl
  | u :: U => by
    show withV u (g0 u) (g1 u) (g2 u) (g3 u) (g4 u) (g5 u) ::
      fill U (U.map g0) (U.map g1) (U.map g2) (U.map g3) (U.map g4) (U.map g5) = _
    rw [fill_map g0 g1 g2 g3 g4 g5 U]; rfl

def wv (u : Ev) : Ev := withV u (nval (Xc ce 0) u.code) (nval (Xc ce 1) u.code) (nval (Xc ce 2) u.code)
  (nval (Yc ce 0) u.code) (nval (Yc ce 1) u.code) (nval (Yc ce 2) u.code)

theorem evsC_eq (hc : check ce = true) : evsC ce = (UC ce).map (wv ce) := by
  obtain ⟨-, a0, a1, a2, b0, b1, b2, -⟩ := check_parts ce hc
  obtain ⟨-, s0, s1, s2, t0, t1, t2, -⟩ := check_more_bp ce hc
  have hU := UC_sorted ce hc
  unfold evsC
  rw [alignV_eq _ _ hU (sortedStrict_pw s0) a0, alignV_eq _ _ hU (sortedStrict_pw s1) a1,
    alignV_eq _ _ hU (sortedStrict_pw s2) a2, alignV_eq _ _ hU (sortedStrict_pw t0) b0,
    alignV_eq _ _ hU (sortedStrict_pw t1) b1, alignV_eq _ _ hU (sortedStrict_pw t2) b2, fill_map]
  rfl

theorem UC_cases {e : Ev} (he : e ∈ UC ce) :
    (∃ c ∈ cpsC ce, e.code = c.code ∧ e.cp = true ∧ e.on = c.on ∧ e.ot = c.ot ∧ e.k0 = c.k0 ∧ e.k1 = c.k1 ∧
      e.k2 = c.k2) ∨ (e.cp = false ∧ e.k0 = 0 ∧ e.k1 = 0 ∧ e.k2 = 0) := by
  rcases mergeEv_mem _ _ e he with h | h | ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mergeEv_keep : ∀ (xs ys : List Ev), ∀ x ∈ xs, ∃ e ∈ mergeEv xs ys, e = x ∨ ∃ y, e = Ev.comb x y
  | [], ys, x, h => by simp at h
  | x :: xs, ys, z, hz => by
    induction ys with
    | nil => exact ⟨z, hz, Or.inl rfl⟩
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases hb : Nat.ble x.code y.code
      · obtain ⟨e, he, hc⟩ := ihy
        exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · cases he : Nat.beq x.code y.code
        · simp only [cond_false, cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨z, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_keep xs (y :: ys) z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
        · simp only [cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨Ev.comb z y, List.mem_cons_self, Or.inr ⟨y, rfl⟩⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_keep xs ys z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩

theorem cps_nodup (hc : check ce = true) (hs : StructOK ce) : ((cpsC ce).map CPE.code).Nodup := by
  unfold cpsC
  rw [cpList_codes _ _ hs.orow]
  exact pairCodes_nodup _ (coordsOK_sorted' (check_coordsOK ce hc)) fun x hx => (hs.codes.2.1 x hx).lt_PM

theorem UC_cp_iff (hc : check ce = true) {u : Ev} (hu : u ∈ UC ce) : u.cp = true ↔ u.code ∈ cpCodes ce := by
  constructor
  · intro h
    rcases UC_cases ce hu with ⟨c, hc', hcode, -⟩ | ⟨h', -⟩
    · unfold cpCodes; rw [List.mem_toFinset, hcode]; exact List.mem_map_of_mem hc'
    · rw [h] at h'; exact absurd h' Bool.noConfusion
  · intro h
    unfold cpCodes at h
    rw [List.mem_toFinset] at h
    obtain ⟨c, hc', hcode⟩ := List.mem_map.mp h
    obtain ⟨e, he, h'⟩ := mergeEv_keep _ ((ce.splits).map (evSplit (ctC ce) (ntC ce))) (evCP c)
      (List.mem_map_of_mem hc')
    have heU : e ∈ UC ce := he
    have hpe : e.code = c.code ∧ e.cp = true := by
      rcases h' with rfl | ⟨y, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have := UC_inj ce hc heU hu (hpe.1.trans hcode)
    rw [← this]; exact hpe.2

def kF (c : ℕ) (e : Ev) : ℤ := if c = 0 then e.k0 else if c = 1 then e.k1 else e.k2
def xF (c : ℕ) (e : Ev) : ℕ := if c = 0 then e.x0 else if c = 1 then e.x1 else e.x2
def yF (c : ℕ) (e : Ev) : ℕ := if c = 0 then e.y0 else if c = 1 then e.y1 else e.y2

def Vev (cl q c : ℕ) (e : Ev) : ℤ := vval cl q (kF c e) (xF c e) (yF c e)

theorem filter_code_sum {l : List CPE} (hl : (l.map CPE.code).Nodup) {x : CPE} (hx : x ∈ l) (g : CPE → ℤ) :
    ((l.filter fun e => e.code = x.code).map g).sum = g x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
      rw [List.filter_eq_nil_iff.mpr (fun z hz => by
        simp only [decide_eq_true_eq]
        intro h; exact hl.1 (h ▸ List.mem_map_of_mem hz))]
      simp
    · have hne : y.code ≠ x.code := fun h => hl.1 (h ▸ List.mem_map_of_mem hx')
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hl.2 hx'

theorem kF_eq (hc : check ce = true) (hs : StructOK ce) {u : Ev} (hu : u ∈ UC ce) (c : ℕ) :
    kF c u = corrAt ce c u.code := by
  rcases UC_cases ce hu with ⟨x, hx, hcode, -, -, -, h0, h1, h2⟩ | ⟨hcp, h0, h1, h2⟩
  · unfold corrAt
    rw [hcode, filter_code_sum (cps_nodup ce hc hs) hx]
    unfold kF kOf; rw [h0, h1, h2]
  · have hn : u.code ∉ cpCodes ce := fun h => by
      have := (UC_cp_iff ce hc hu).mpr h; rw [hcp] at this; exact Bool.noConfusion this
    unfold corrAt
    rw [List.filter_eq_nil_iff.mpr (fun z hz => by
      simp only [decide_eq_true_eq]
      intro h; apply hn; unfold cpCodes; rw [List.mem_toFinset, ← h]; exact List.mem_map_of_mem hz)]
    unfold kF; rw [h0, h1, h2]; split_ifs <;> rfl

theorem vval_eq_sub (cl q : ℕ) (k : ℤ) (x y : ℕ) :
    vval cl q k x y = k - (cl : ℤ) * q * ((x : ℤ) - OV) - (cl : ℤ) * ((y : ℤ) - OV) := by
  unfold vval
  rw [Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
  show k - (cl : ℤ) * (((y : ℤ) - OV) + (q : ℤ) * ((x : ℤ) - OV)) = _
  ring

theorem Vev_wv (hc : check ce = true) (hs : StructOK ce) {u : Ev} (hu : u ∈ UC ce) {c : ℕ} (hc3 : c < 3) :
    Vev (clC ce) (qC ce) c (wv ce u) = Vc ce c u.code := by
  obtain ⟨-, s0, s1, s2, t0, t1, t2, -⟩ := check_more_bp ce hc
  have hk : kF c (wv ce u) = kF c u := rfl
  have hx : xF c (wv ce u) = nval (Xc ce c) u.code := by
    unfold xF wv withV
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rfl
  have hy : yF c (wv ce u) = nval (Yc ce c) u.code := by
    unfold yF wv withV
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rfl
  have hsX : ((Xc ce c).map Prod.fst).Pairwise (· < ·) := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact sortedStrict_pw s0
    · exact sortedStrict_pw s1
    · exact sortedStrict_pw s2
  have hsY : ((Yc ce c).map Prod.fst).Pairwise (· < ·) := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact sortedStrict_pw t0
    · exact sortedStrict_pw t1
    · exact sortedStrict_pw t2
  unfold Vev
  rw [vval_eq_sub, hk, hx, hy, kF_eq ce hc hs hu, nval_sub hsX, nval_sub hsY, Vc]
  have hq : ((clC ce : ℕ) : ℤ) * (qC ce : ℕ) = (cmS ce : ℕ) := by exact_mod_cast clq_eq ce hc hs
  rw [hq]
  rfl

theorem pure_facts {e : Ev} (h : e.pure = true) :
    e.y0 = OV ∧ e.y1 = OV ∧ e.y2 = OV ∧ e.k0 = 0 ∧ e.k1 = 0 ∧ e.k2 = 0 := by
  unfold Ev.pure at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h4),
    Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h5), Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h6)⟩

theorem Vev_pure (cl q c : ℕ) {e : Ev} (h : e.pure = true) :
    Vev cl q c e = -(((cl * q : ℕ) : ℤ) * Int.subNatNat (xF c e) OV) := by
  obtain ⟨y0, y1, y2, k0, k1, k2⟩ := pure_facts h
  have hk : kF c e = 0 := by unfold kF; split_ifs <;> assumption
  have hy : yF c e = OV := by unfold yF; split_ifs <;> assumption
  unfold Vev
  rw [vval_eq_sub, hk, hy, Int.subNatNat_eq_coe]
  push_cast
  ring

theorem mergeEv_length : ∀ (xs ys : List Ev), (mergeEv xs ys).length ≤ xs.length + ys.length
  | [], ys => le_of_eq (by simp [show mergeEv [] ys = ys from rfl])
  | x :: xs, ys => by
    induction ys with
    | nil => simp [show mergeEv (x :: xs) [] = x :: xs from rfl]
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases Nat.ble x.code y.code
      · simp only [cond_false, List.length_cons] at ihy ⊢; omega
      · cases Nat.beq x.code y.code
        · simp only [cond_false, cond_true, List.length_cons]
          have := mergeEv_length xs (y :: ys); simp only [List.length_cons] at this; omega
        · simp only [cond_true, List.length_cons]
          have := mergeEv_length xs ys; omega

theorem cpRow_length (x : Coord) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ))
    (tail : List CPE), (cpRow x ks ys os tail).length ≤ ys.length + tail.length
  | [], ks, os, tail => le_of_eq (by simp [show cpRow x ks [] os tail = tail from rfl])
  | y :: ys, ks, [], tail => by
    rw [show cpRow x ks (y :: ys) [] tail = tail from rfl]; simp
  | y :: ys, [], o :: os, tail => by
    rw [show cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail from rfl]
    have := cpRow_length x ys [] os tail; simp only [List.length_cons]; omega
  | y :: ys, k :: ks, o :: os, tail => by
    rw [show cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail from rfl]
    have := cpRow_length x ys ks os tail; simp only [List.length_cons]; omega

theorem cpList_length : ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), (cpList cs ks).length ≤ cs.length * cs.length
  | [], ks => by simp [show cpList [] ks = [] from rfl]
  | x :: ys, ks => by
    rw [show cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) from rfl]
    have h1 := cpRow_length x (x :: ys) ks x.orow (cpList ys [])
    have h2 := cpList_length ys []
    simp only [List.length_cons] at h1 ⊢
    nlinarith

theorem coords_le_1000 (hs : StructOK ce) : ce.coords.length ≤ 1000 := by
  obtain ⟨hne, -, hmom, -, hn, -⟩ := hs.z0
  have hmem : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    cases h : ce.blocks with
    | nil => exact absurd h hne
    | cons b bs => simp
  rw [← hn]; exact (hs.mom _ hmem hmom).2.1

theorem evsC_length (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 23) :
    (evsC ce).length ≤ 2 ^ 24 := by
  rw [evsC_eq ce hc, List.length_map]
  have h1 := mergeEv_length ((cpsC ce).map evCP) (ce.splits.map (evSplit (ctC ce) (ntC ce)))
  have h2 := cpList_length ce.coords (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq)
  have h3 := coords_le_1000 ce hs
  have h4 : ce.coords.length * ce.coords.length ≤ 1000 * 1000 := Nat.mul_le_mul h3 h3
  simp only [List.length_map] at h1
  have h5 : (UC ce).length ≤ (cpsC ce).length + ce.splits.length := h1
  unfold cpsC at h5
  norm_num at hsp ⊢
  omega

theorem bp_imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem bp_isub (a b : ℤ) : Int.sub a b = a - b := rfl

theorem ivO_toNat (k : ℕ) (w : ℤ) (hw : w.natAbs ≤ OVB) :
    ivO OVB (k, Int.toNat (Int.add w (Int.ofNat OVB))) = w := by
  have h0 : (0 : ℤ) ≤ Int.add w (Int.ofNat OVB) := by
    show (0 : ℤ) ≤ w + (OVB : ℤ)
    omega
  unfold ivO
  dsimp only
  rw [Int.toNat_of_nonneg h0]
  show w + (OVB : ℤ) - OVB = w
  ring

theorem ivO_OVB (k : ℕ) : ivO OVB (k, OVB) = 0 := by unfold ivO; exact sub_self _

theorem evC_fst_cp (cl q cmo cme : ℕ) (e : Ev) (hcp : e.cp = true) :
    (evC cl q cmo cme e).1 = (bpK cme e, Int.toNat (Int.add (bpW cl q cmo e) (Int.ofNat OVB))) := by
  unfold evC bpK bpW
  rw [hcp]
  cases e.pure <;> repeat (first | rw [cond_true] | rw [cond_false])

theorem evC_fst_ncp (cl q cmo cme : ℕ) (e : Ev) (hcp : e.cp = false) : (evC cl q cmo cme e).1 = (0, OVB) := by
  unfold evC
  rw [hcp]
  cases e.pure <;> repeat (first | rw [cond_true] | rw [cond_false])

theorem bpW_ncp (cl q cmo : ℕ) (e : Ev) (hcp : e.cp = false) : bpW cl q cmo e = 0 := by
  unfold bpW
  rw [hcp]
  cases e.pure <;> repeat (first | rw [cond_true] | rw [cond_false])

theorem bpK_ncp (cme : ℕ) (e : Ev) (hcp : e.cp = false) : bpK cme e = 0 := by
  unfold bpK; rw [hcp, cond_false]

theorem bpW_cp_pure (cl q cmo : ℕ) (e : Ev) (hcp : e.cp = true) (hp : e.pure = true) :
    bpW cl q cmo e = Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on := by
  unfold bpW; rw [hp, hcp, cond_true, cond_true]

theorem bpW_cp_npure (cl q cmo : ℕ) (e : Ev) (hcp : e.cp = true) (hp : e.pure = false) :
    bpW cl q cmo e = Int.mul (vval cl q e.k2 e.x2 e.y2) e.on := by
  unfold bpW; rw [hp, hcp, cond_false, cond_true]

theorem bpK_cp_pure (cme : ℕ) (e : Ev) (hcp : e.cp = true) (hp : e.pure = true) : bpK cme e = Nat.add e.ot cme := by
  unfold bpK; rw [hp, hcp, cond_true, cond_true]

theorem bpK_cp_npure (cme : ℕ) (e : Ev) (hcp : e.cp = true) (hp : e.pure = false) : bpK cme e = e.ot := by
  unfold bpK; rw [hp, hcp, cond_true, cond_false]

theorem evC_bp (cl q cmo cme : ℕ) (e : Ev) (h : (bpW cl q cmo e).natAbs ≤ OVB) :
    (evC cl q cmo cme e).1.1 = bpK cme e ∧ ivO OVB (evC cl q cmo cme e).1 = bpW cl q cmo e := by
  cases hcp : e.cp
  · rw [evC_fst_ncp _ _ _ _ _ hcp, bpK_ncp _ _ hcp, bpW_ncp _ _ _ _ hcp]
    exact ⟨rfl, ivO_OVB 0⟩
  · rw [evC_fst_cp _ _ _ _ _ hcp]
    exact ⟨rfl, ivO_toNat _ _ h⟩

theorem kF_zero (e : Ev) : kF 0 e = e.k0 := by unfold kF; rw [if_pos rfl]
theorem kF_one (e : Ev) : kF 1 e = e.k1 := by
  unfold kF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem kF_two (e : Ev) : kF 2 e = e.k2 := by
  unfold kF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]
theorem xF_zero (e : Ev) : xF 0 e = e.x0 := by unfold xF; rw [if_pos rfl]
theorem xF_one (e : Ev) : xF 1 e = e.x1 := by
  unfold xF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem xF_two (e : Ev) : xF 2 e = e.x2 := by
  unfold xF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]
theorem yF_zero (e : Ev) : yF 0 e = e.y0 := by unfold yF; rw [if_pos rfl]
theorem yF_one (e : Ev) : yF 1 e = e.y1 := by
  unfold yF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem yF_two (e : Ev) : yF 2 e = e.y2 := by
  unfold yF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]

theorem Vev_zero (cl q : ℕ) (e : Ev) : Vev cl q 0 e = vval cl q e.k0 e.x0 e.y0 := by
  unfold Vev; rw [kF_zero, xF_zero, yF_zero]
theorem Vev_one (cl q : ℕ) (e : Ev) : Vev cl q 1 e = vval cl q e.k1 e.x1 e.y1 := by
  unfold Vev; rw [kF_one, xF_one, yF_one]
theorem Vev_two (cl q : ℕ) (e : Ev) : Vev cl q 2 e = vval cl q e.k2 e.x2 e.y2 := by
  unfold Vev; rw [kF_two, xF_two, yF_two]

theorem bp_event (cl q cmo cme : ℕ) (hcm : cmo * 2 ^ cme = cl * q) (e : Ev) :
    bpW cl q cmo e * 2 ^ bpK cme e = if e.cp then Vev cl q 2 e * e.on * 2 ^ e.ot else 0 := by
  cases hcp : e.cp
  · rw [bpW_ncp _ _ _ _ hcp, bpK_ncp _ _ hcp, zero_mul, if_neg Bool.false_ne_true]
  · rw [if_pos rfl]
    cases hp : e.pure
    · rw [bpW_cp_npure _ _ _ _ hcp hp, bpK_cp_npure _ _ hcp hp, Vev_two, bp_imul]
    · rw [bpW_cp_pure _ _ _ _ hcp hp, bpK_cp_pure _ _ hcp hp, Vev_pure cl q 2 hp, xF_two, bp_imul, bp_imul,
        Int.ofNat_eq_natCast, Nat.add_eq, pow_add, Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
      have hcm' : (cmo : ℤ) * 2 ^ cme = ((cl * q : ℕ) : ℤ) := by exact_mod_cast hcm
      linear_combination ((OV : ℤ) - e.x2) * e.on * 2 ^ e.ot * hcm'

theorem mergeEv_cpSum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) :
    ∀ (xs ys : List Ev), (∀ x ∈ xs, x.cp = true) → (∀ y ∈ ys, y.cp = false) →
      ((mergeEv xs ys).map fun e => if e.cp then F e.code e.on e.ot else 0).sum =
        (xs.map fun e => if e.cp then F e.code e.on e.ot else 0).sum
  | [], ys, _, hy => by
    rw [show mergeEv [] ys = ys from rfl]
    simp only [List.map_nil, List.sum_nil]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hz
    rw [hy y hy']; rfl
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      have hx0 := hx x List.mem_cons_self
      have hy0 := hy y List.mem_cons_self
      cases Nat.ble x.code y.code
      · rw [cond_false, List.map_cons, List.sum_cons, ihy fun z hz => hy z (List.mem_cons_of_mem _ hz), hy0]
        simp
      · cases Nat.beq x.code y.code
        · rw [cond_true, cond_false, List.map_cons, List.sum_cons,
            mergeEv_cpSum F xs (y :: ys) (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy, List.map_cons,
            List.sum_cons]
        · rw [cond_true, cond_true, List.map_cons, List.sum_cons,
            mergeEv_cpSum F xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
              (fun z hz => hy z (List.mem_cons_of_mem _ hz)), List.map_cons, List.sum_cons]
          have h1 : (Ev.comb x y).cp = true := by simp [Ev.comb, hx0]
          have h2 : (Ev.comb x y).code = x.code := rfl
          have h3 : (Ev.comb x y).on = x.on := by simp [Ev.comb, hx0]
          have h4 : (Ev.comb x y).ot = x.ot := by simp [Ev.comb, hx0]
          rw [h1, h2, h3, h4, hx0]

theorem cpRow_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) (x : Coord) :
    ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE), os.length = ys.length →
      ((cpRow x ks ys os tail).map fun c => F c.code c.on c.ot).sum =
        (∑ j : Fin ys.length, F (pc x.code (ys.get j).code) (lget (0, 0) os j).1 (lget (0, 0) os j).2) +
          (tail.map fun c => F c.code c.on c.ot).sum
  | [], ks, os, tail, _ => by simp [show cpRow x ks [] os tail = tail from rfl]
  | y :: ys, ks, [], tail, h => by simp at h
  | y :: ys, ks, o :: os, tail, h => by
    have e : ((cpRow x ks (y :: ys) (o :: os) tail).map fun c => F c.code c.on c.ot) =
        F (pc x.code y.code) o.1 o.2 :: ((cpRow x ks.tail ys os tail).map fun c => F c.code c.on c.ot) := by
      cases ks <;> rfl
    rw [e, List.sum_cons, cpRow_sum F x ys ks.tail os tail (by simpa using h)]
    show _ = (∑ j : Fin (ys.length + 1), F (pc x.code ((y :: ys).get j).code) (lget (0, 0) (o :: os) j).1
      (lget (0, 0) (o :: os) j).2) + _
    rw [Fin.sum_univ_succ, add_assoc]
    rfl

theorem cpList_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) :
    ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), OrowOK cs = true →
      ((cpList cs ks).map fun c => F c.code c.on c.ot).sum =
        ∑ a : Fin cs.length, ∑ b : Fin cs.length, if a ≤ b then
          F (pc (cs.get a).code (cs.get b).code) (lget (0, 0) (cs.get a).orow ((b : ℕ) - a)).1
            (lget (0, 0) (cs.get a).orow ((b : ℕ) - a)).2 else 0
  | [], ks, _ => by rw [show cpList [] ks = [] from rfl]; simp
  | x :: ys, ks, h => by
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [show cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) from rfl,
      cpRow_sum F x (x :: ys) ks x.orow _ (by rw [h.1]; rfl), cpList_sum F ys [] h.2]
    show _ = ∑ a : Fin (ys.length + 1), ∑ b : Fin (ys.length + 1), if a ≤ b then
      F (pc ((x :: ys).get a).code ((x :: ys).get b).code) (lget (0, 0) ((x :: ys).get a).orow ((b : ℕ) - a)).1
        (lget (0, 0) ((x :: ys).get a).orow ((b : ℕ) - a)).2 else 0
    rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (a.succ ≤ (0 : Fin (ys.length + 1))) := by
      rw [Fin.le_def]; simp
    rw [if_neg h0, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.succ_le_succ_iff, Fin.val_succ, Nat.add_sub_add_right]
    rfl

theorem wv_cp (u : Ev) : (wv ce u).cp = u.cp := rfl
theorem wv_on (u : Ev) : (wv ce u).on = u.on := rfl
theorem wv_ot (u : Ev) : (wv ce u).ot = u.ot := rfl
theorem wv_bnd (u : Ev) : (wv ce u).bnd = u.bnd := by unfold Ev.bnd; rfl

theorem BPC_eq (hc : check ce = true) (hs : StructOK ce) (hf : finalOK ce = true) :
    BPC ce = ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, if a ≤ b then
      Vc ce 2 (cpc ce a b) * (lget (0, 0) (ce.coords.get a).orow ((b : ℕ) - a)).1 *
        2 ^ (lget (0, 0) (ce.coords.get a).orow ((b : ℕ) - a)).2 else 0 := by
  obtain ⟨hsp, hbp⟩ := finalOK_facts ce hf
  have hlen := evsC_length ce hc hs hsp
  have hOVB : OVB = 2 ^ 2400 := by unfold OVB; exact shiftLeft_one _
  have hbp' : ∀ e ∈ evsC ce, (bpW (clC ce) (qC ce) (cmoC ce) e).natAbs ≤ OVB := fun e he =>
    (hbp e he).trans (by rw [hOVB]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hL : (csC ce).map (fun x => x.1) =
      (evsC ce).map fun e => (evC (clC ce) (qC ce) (cmoC ce) (cmeC ce) e).1 := by
    unfold csC; rw [List.map_map]; rfl
  have hmass : massO OVB ((csC ce).map fun x => x.1) ≤ OVB := by
    rw [hL]; unfold massO; rw [List.map_map]
    have e1 : ((evsC ce).map ((fun x => (ivO OVB x).natAbs) ∘
        fun e => (evC (clC ce) (qC ce) (cmoC ce) (cmeC ce) e).1)) =
        (evsC ce).map fun e => (bpW (clC ce) (qC ce) (cmoC ce) e).natAbs := by
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      rw [(evC_bp _ _ _ _ e (hbp' e he)).2]
    rw [e1]
    have h2 := List.sum_le_card_nsmul ((evsC ce).map fun e => (bpW (clC ce) (qC ce) (cmoC ce) e).natAbs)
      (2 ^ 2376) (by intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hbp e he)
    rw [List.length_map, smul_eq_mul] at h2
    calc _ ≤ (evsC ce).length * 2 ^ 2376 := h2
      _ ≤ 2 ^ 24 * 2 ^ 2376 := Nat.mul_le_mul_right _ hlen
      _ = OVB := by rw [hOVB, ← pow_add]
  obtain ⟨hlf, hlen'⟩ := msortO_lf (O := OVB) (fun n => (2 : ℤ) ^ n) _ hmass

  have s1 : BPC ce = lfO OVB (fun n => (2 : ℤ) ^ n) (msortO OVB ((csC ce).map fun x => x.1)) := by
    unfold BPC
    rw [bsum_eq_sum (α := ℤ) Int.add (fun _ _ => rfl) _ (by
      rw [List.length_map]; refine hlen'.trans ?_; rw [hL, List.length_map]; exact hlen)]
    unfold lfO
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [bp_imul, Int.subNatNat_eq_coe, shiftLeft_one, Int.ofNat_eq_natCast]
    unfold ivO
    push_cast
    rfl

  have s2 : lfO OVB (fun n => (2 : ℤ) ^ n) ((csC ce).map fun x => x.1) =
      ((UC ce).map fun u => if u.cp then Vc ce 2 u.code * u.on * 2 ^ u.ot else 0).sum := by
    rw [hL]
    unfold lfO
    rw [List.map_map]
    have e1 : ((evsC ce).map ((fun x => ivO OVB x * (2 : ℤ) ^ x.1) ∘
        fun e => (evC (clC ce) (qC ce) (cmoC ce) (cmeC ce) e).1)) =
        (evsC ce).map fun e => bpW (clC ce) (qC ce) (cmoC ce) e * 2 ^ bpK (cmeC ce) e := by
      refine List.map_congr_left fun e he => ?_
      obtain ⟨h1, h2⟩ := evC_bp (clC ce) (qC ce) (cmoC ce) (cmeC ce) e (hbp' e he)
      simp only [Function.comp]
      rw [h1, h2]
    rw [e1, evsC_eq ce hc, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp]
    rw [bp_event _ _ _ _ (cmo_eq ce hc), Vev_wv ce hc hs hu (by norm_num : 2 < 3), wv_cp, wv_on, wv_ot]

  have s3 : ((UC ce).map fun u => if u.cp then Vc ce 2 u.code * u.on * 2 ^ u.ot else 0).sum =
      ((cpsC ce).map fun c => Vc ce 2 c.code * c.on * 2 ^ c.ot).sum := by
    have := mergeEv_cpSum (fun n o t => Vc ce 2 n * o * 2 ^ t) ((cpsC ce).map evCP)
      (ce.splits.map (evSplit (ctC ce) (ntC ce)))
      (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; rfl)
      (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl)
    refine this.trans ?_
    rw [List.map_map]
    rfl
  rw [s1, hlf, s2, s3]
  unfold cpsC
  rw [cpList_sum (fun n o t => Vc ce 2 n * o * 2 ^ t) ce.coords _ hs.orow]
  rfl

theorem BP_eq_of (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (BPC ce : ℝ) / ((Tsc ce : ℝ) * ce.QO) =
      ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
        if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0 := by
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos_bp ce hc
  have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
  rw [BPC_eq ce hc hs hf]
  push_cast
  rw [Finset.sum_div]
  show _ = ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length,
    if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [hm.oval a b hab, sW]
    field_simp
  · exact zero_div _

theorem absSum_neg_mul (cp : Bool) (m : ℕ) (a b c : ℤ) :
    absSum cp (-((m : ℤ) * a)) (-((m : ℤ) * b)) (-((m : ℤ) * c)) = absSum cp a b c * m := by
  have h1 : ∀ x y : ℤ, Int.natAbs (Int.sub (-((m : ℤ) * x)) (-((m : ℤ) * y))) = Int.natAbs (Int.sub x y) * m := by
    intro x y
    have : Int.sub (-((m : ℤ) * x)) (-((m : ℤ) * y)) = -((m : ℤ) * Int.sub x y) := by
      rw [bp_isub, bp_isub]; ring
    rw [this, Int.natAbs_neg, Int.natAbs_mul, mul_comm]
    simp
  have h2 : ∀ x : ℤ, Int.natAbs (-((m : ℤ) * x)) = Int.natAbs x * m := by
    intro x; rw [Int.natAbs_neg, Int.natAbs_mul, mul_comm]; simp
  unfold absSum
  cases cp
  · simp only [cond_false, Nat.add_eq, h2]; ring
  · simp only [cond_true, Nat.add_eq, h1]; ring

theorem evC_EI (cl q cmo cme : ℕ) (e : Ev) :
    (evC cl q cmo cme e).2.1 + (evC cl q cmo cme e).2.2 * (cl * q) =
      absSum e.cp (Vev cl q 0 e) (Vev cl q 1 e) (Vev cl q 2 e) * e.bnd := by
  rcases hp : e.pure with _ | _
  · have h : (evC cl q cmo cme e).2 = (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1)
        (vval cl q e.k2 e.x2 e.y2)) e.bnd, 0) := by
      unfold evC; rw [hp, cond_false]
    rw [h, Vev_zero, Vev_one, Vev_two]
    show Nat.mul _ e.bnd + 0 * (cl * q) = _
    rw [zero_mul, add_zero]
    rfl
  · have h : (evC cl q cmo cme e).2 = (0, Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd) := by
      unfold evC; rw [hp, cond_true]
    rw [h, Vev_pure cl q 0 hp, Vev_pure cl q 1 hp, Vev_pure cl q 2 hp, xF_zero, xF_one, xF_two]
    have e0 : Int.subNatNat e.x0 OV = mval e.x0 := rfl
    have e1 : Int.subNatNat e.x1 OV = mval e.x1 := rfl
    have e2 : Int.subNatNat e.x2 OV = mval e.x2 := rfl
    rw [e0, e1, e2, absSum_neg_mul]
    show 0 + Nat.mul _ e.bnd * (cl * q) = _
    rw [Nat.mul_eq]; ring

theorem EIC_eq (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 23) :
    EIC ce = ((UC ce).map fun u => absSum u.cp (Vc ce 0 u.code) (Vc ce 1 u.code) (Vc ce 2 u.code) * u.bnd).sum := by
  have hlen := evsC_length ce hc hs hsp
  have hl : ∀ f : Item × ℕ × ℕ → ℕ, ((csC ce).map f).length ≤ 2 ^ 24 := fun f => by
    unfold csC; rw [List.length_map, List.length_map]; exact hlen
  unfold EIC
  rw [bsum_eq_sum (α := ℕ) Nat.add (fun _ _ => rfl) _ (hl _), bsum_eq_sum (α := ℕ) Nat.add (fun _ _ => rfl) _ (hl _)]
  show (((csC ce).map fun x => x.2.1).sum + ((csC ce).map fun x => x.2.2).sum * cmC ce) = _
  rw [← List.sum_map_mul_right, ← List.sum_map_add]
  unfold csC
  rw [List.map_map, evsC_eq ce hc, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp]
  have h := evC_EI (clC ce) (qC ce) (cmoC ce) (cmeC ce) (wv ce u)
  rw [show cmC ce = clC ce * qC ce from rfl, h, Vev_wv ce hc hs hu (by norm_num : 0 < 3),
    Vev_wv ce hc hs hu (by norm_num : 1 < 3), Vev_wv ce hc hs hu (by norm_num : 2 < 3), wv_cp, wv_bnd]

theorem absSum_real (cp : Bool) (a b c : ℤ) : ((absSum cp a b c : ℕ) : ℝ) =
    if cp then |(a : ℝ) - c| + |(b : ℝ) - c| else |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| := by
  unfold absSum
  cases cp
  · simp only [cond_false, Nat.add_eq, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  · simp only [cond_true, Nat.add_eq, if_true, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, bp_isub,
      Int.cast_sub]

theorem Vc_off_codes {n : ℕ} (hn : n ∉ codesC ce) {c : ℕ} (hc3 : c < 3) : Vc ce c n = 0 := by
  have hcorr : corrAt ce c n = 0 := by
    unfold corrAt
    rw [List.filter_eq_nil_iff.mpr fun e he => by
      simp only [decide_eq_true_eq]
      intro h; apply hn; unfold codesC; rw [List.mem_toFinset]
      exact List.mem_append_right _ (h ▸ List.mem_map_of_mem he)]
    rfl
  have hmem : ∀ x : Item, x ∈ Xc ce c ∨ x ∈ Yc ce c → x.1 ∈ codesC ce := by
    intro x hx
    unfold codesC; rw [List.mem_toFinset]; apply List.mem_append_left; apply List.mem_map_of_mem
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rcases hx with hx | hx <;> simp [hx]
  have hX : valAt (Xc ce c) n = 0 := valAt_zero_of_forall fun x hx h => hn (h ▸ hmem x (Or.inl hx))
  have hY : valAt (Yc ce c) n = 0 := valAt_zero_of_forall fun x hx h => hn (h ▸ hmem x (Or.inr hx))
  unfold Vc; rw [hcorr, hX, hY]; simp

theorem kapN_off_codes {n : ℕ} (hn : n ∉ codesC ce) (c : ℕ) (hc3 : c < 3) : kapN ce c n = 0 := by
  have hcp : n ∉ cpCodes ce := fun h => hn (cpCodes_sub ce h)
  unfold kapN; rw [if_neg hcp, Vc_off_codes ce hn hc3, Int.cast_zero, sub_zero, zero_div]

theorem kap_sum (hT : (0 : ℝ) < Tsc ce) (n : ℕ) :
    ∑ c : Fin 3, |kapN ce c n| = (if n ∈ cpCodes ce then |(Vc ce 0 n : ℝ) - Vc ce 2 n| + |(Vc ce 1 n : ℝ) - Vc ce 2 n|
      else |(Vc ce 0 n : ℝ)| + |(Vc ce 1 n : ℝ)| + |(Vc ce 2 n : ℝ)|) / Tsc ce := by
  rw [Fin.sum_univ_three]
  unfold kapN
  have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [e0, e1, e2, abs_div, abs_div, abs_div, abs_of_pos hT]
  split_ifs
  · rw [sub_self, abs_zero]; ring
  · simp only [sub_zero]; ring

theorem BW_nonneg (c : Fin 3) (t : Sym2 K24) : 0 ≤ BW ce c t := by
  unfold BW
  split_ifs
  · unfold bndE; positivity
  · exact le_rfl

theorem kap_lhs (hc : check ce = true) (hs : StructOK ce) (c : Fin 3) :
    ((kapW ce c).sum fun t k => |k| * BW ce c t) = ∑ n ∈ codesC ce, |kapN ce c n| * BW ce 0 (dp n) := by
  have hinj : ∀ n ∈ codesC ce, ∀ m ∈ codesC ce, dp n = dp m → n = m := fun n hn m hm h =>
    dp_injOn (codes_props ce hc hs n hn).1 (codes_props ce hc hs m hm).1 h
  have hval : ∀ n ∈ codesC ce, kapW ce c (dp n) = kapN ce c n := by
    intro n hn
    unfold kapW
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single n]
    · rw [Finsupp.single_eq_same]
    · intro m hm hmn; rw [Finsupp.single_apply, if_neg]; intro h; exact hmn (hinj m hm n hn h)
    · intro h; exact absurd hn h
  rw [Finsupp.sum_of_support_subset (kapW ce c) (s := (codesC ce).image dp) (fun t ht => by
    obtain ⟨n, hn, rfl⟩ := support_sub ce c ht
    exact Finset.mem_image_of_mem _ hn) _ (fun _ _ => by simp)]
  rw [Finset.sum_image (fun n hn m hm h => hinj n hn m hm h)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hval n hn]; rfl

theorem bp_list_sum_div {α : Type*} (L : List α) (f : α → ℝ) (D : ℝ) :
    (L.map f).sum / D = (L.map fun u => f u / D).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [add_div, ih]

theorem EI_ge_of (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 23) :
    ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) ≤ (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) := by
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos_bp ce hc
  let H : ℕ → ℝ := fun n => (∑ c : Fin 3, |kapN ce c n|) * BW ce 0 (dp n)
  have hH0 : ∀ n, 0 ≤ H n := fun n =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (BW_nonneg ce 0 _)

  have hA : ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) = ∑ n ∈ codesC ce, H n := by
    simp only [kap_lhs ce hc hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    show _ = (∑ c : Fin 3, |kapN ce c n|) * BW ce 0 (dp n)
    rw [Finset.sum_mul]

  have hsub : codesC ce ⊆ ((UC ce).map Ev.code).toFinset := fun n hn => by
    obtain ⟨-, e, he, rfl⟩ := codes_props ce hc hs n hn
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he

  have hC : ∀ u ∈ UC ce, H u.code ≤ (∑ c : Fin 3, |kapN ce c u.code|) * bndE u := by
    intro u hu
    by_cases hn : u.code ∈ codesC ce
    · have hP := (codes_props ce hc hs _ hn).1
      have h : ∃ e ∈ UC ce, dp e.code = dp u.code ∧ PSmall 45 e.code := ⟨u, hu, rfl, hP⟩
      have hb : BW ce 0 (dp u.code) = bndE u := by
        unfold BW; rw [dif_pos h]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
        rw [UC_inj ce hc h1 hu (dp_injOn h3 hP h2)]
      show (∑ c : Fin 3, |kapN ce c u.code|) * BW ce 0 (dp u.code) ≤ _
      rw [hb]
    · have h0 : ∑ c : Fin 3, |kapN ce c u.code| = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [kapN_off_codes ce hn c c.2, abs_zero]
      show (∑ c : Fin 3, |kapN ce c u.code|) * BW ce 0 (dp u.code) ≤ _
      rw [h0, zero_mul, zero_mul]

  have hD : (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) =
      ((UC ce).map fun u => (∑ c : Fin 3, |kapN ce c u.code|) * bndE u).sum := by
    rw [EIC_eq ce hc hs hsp, Nat.cast_list_sum, List.map_map, bp_list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp]
    rw [kap_sum ce hT, Nat.cast_mul, absSum_real]
    unfold bndE
    have hcp := UC_cp_iff ce hc hu
    rcases hu' : u.cp with _ | _
    · have hn : u.code ∉ cpCodes ce := fun h => by have := hcp.mpr h; rw [hu'] at this; exact Bool.noConfusion this
      rw [if_neg hn]
      simp only [Bool.false_eq_true, if_false]
      field_simp
    · have hn : u.code ∈ cpCodes ce := hcp.mp hu'
      rw [if_pos hn]
      simp only [if_true]
      field_simp
  rw [hA, hD]
  calc ∑ n ∈ codesC ce, H n ≤ ∑ n ∈ ((UC ce).map Ev.code).toFinset, H n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hH0 n
    _ = (((UC ce).map Ev.code).map H).sum := List.sum_toFinset _ (UC_nodup ce hc)
    _ ≤ ((UC ce).map fun u => (∑ c : Fin 3, |kapN ce c u.code|) * bndE u).sum := by
        rw [List.map_map]
        exact List.sum_le_sum fun u hu => hC u hu

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundBP

section Src_Distinct67_WPF_SoundFinal

open MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

variable (ce : Cert) (bd : Base)

def D1C : ℕ := Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64)

noncomputable def trC : ℤ := trN2 ce.coords.length ce.y1m ce.LN ce.DN

theorem check_final (hc : check ce = true) :
    Int.mul 85669 (Int.ofNat (Nat.mul (Nat.mul (D1C ce) (Tsc ce)) (Nat.shiftLeft ce.QO EB))) ≤
      Int.mul 100000 (Int.sub (Int.add (Int.mul (trC ce) (Int.ofNat (Nat.mul (Tsc ce) (Nat.shiftLeft ce.QO EB))))
        (Int.mul (BPC ce) (Int.ofNat (Nat.shiftLeft (D1C ce) EB))))
        (Int.ofNat (Nat.mul (EIC ce) (Nat.mul (D1C ce) ce.QO)))) := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem check_cm (hc : check ce = true) : 1 ≤ cmC ce := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact Nat.ble_eq.mp h.1.1.1.1.1.1.1.1.2

theorem Tsc_pos (hc : check ce = true) : 0 < Tsc ce := by
  have h := check_cm ce hc
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  unfold cmC clC at h
  rw [hT, ndiv, Nat.zero_div, Nat.mul_eq, zero_mul] at h
  omega

theorem tr_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) :
    (trC ce : ℝ) / (D1C ce : ℝ) = ∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b :=
  tr_eq_of ce bd hc hs hm hs.lnb

theorem BP_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (BPC ce : ℝ) / ((Tsc ce : ℝ) * ce.QO) =
      ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
        if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0 :=
  BP_eq_of ce bd hc hs hm hf

theorem EI_ge (hc : check ce = true) (hs : StructOK ce) (hf : finalOK ce = true) :
    ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) ≤ (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) :=
  EI_ge_of ce hc hs (finalOK_facts ce hf).1

theorem frac_ineq {tr BP EI D1 T QO E : ℝ} (hD1 : 0 < D1) (hT : 0 < T) (hQO : 0 < QO) (hE : 0 < E)
    (h : 85669 * (D1 * T * (QO * E)) ≤ 100000 * (tr * (T * (QO * E)) + BP * (D1 * E) - EI * (D1 * QO))) :
    (85669 / 100000 : ℝ) ≤ tr / D1 + BP / (T * QO) - EI / (T * E) := by
  have e : tr / D1 + BP / (T * QO) - EI / (T * E) =
      (tr * (T * (QO * E)) + BP * (D1 * E) - EI * (D1 * QO)) / (D1 * T * (QO * E)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl

theorem final_ineq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (85669 / 100000 : ℝ) ≤ betaW ce bd - ∑ c, (kapW ce c).sum fun t k => |k| * BW ce c t := by
  have h := check_final ce hc
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos ce hc
  have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
  have hD1n : 0 < D1C ce := by
    have h1 : 0 < ce.QD := hs.dims.2.2.2.2.2.2.2.2.1
    have h2 : 0 < ce.QL := hs.dims.2.2.2.2.2.2.2.1
    unfold D1C
    rw [Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, shiftLeft_one]
    positivity
  have hD1 : (0 : ℝ) < D1C ce := by exact_mod_cast hD1n
  have hE : (0 : ℝ) < 2 ^ EB := by positivity
  have hR : (85669 : ℝ) * ((D1C ce : ℝ) * Tsc ce * (ce.QO * 2 ^ EB)) ≤
      100000 * ((trC ce : ℝ) * (Tsc ce * (ce.QO * 2 ^ EB)) + (BPC ce : ℝ) * ((D1C ce : ℝ) * 2 ^ EB) -
        (EIC ce : ℝ) * ((D1C ce : ℝ) * ce.QO)) := by
    have h' := (Int.cast_le (R := ℝ)).mpr h
    simp only [imul, iadd, isub, Int.ofNat_eq_natCast, Nat.mul_eq, shl_eq] at h'
    push_cast at h'
    linarith
  have key := frac_ineq hD1 hT hQO hE hR
  rw [betaW, ← tr_eq ce bd hc hs hm, ← BP_eq ce bd hc hs hm hf]
  have hE' := EI_ge ce hc hs hf
  linarith

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundFinal

section Src_Distinct67_WPF_SoundLoc

open Finset

namespace Distinct67.WPF.LB

attribute [local irreducible] PM OV OZ

set_option exponentiation.threshold 2000

abbrev BWS : ℕ := 2 ^ 768

def dW (ws : List ℤ) (i : ℕ) : ℕ := Int.toNat (ws.getD i 0 + 2 ^ 680)

theorem w2loc_eq : Nat.shiftLeft 1 w2loc = BWS := by rw [shiftLeft_one]; rfl
theorem wB_eq : Nat.shiftLeft 1 wB = 2 ^ 680 := by rw [shiftLeft_one]; rfl

theorem dW_cons_zero (v : ℤ) (l : List ℤ) : dW (v :: l) 0 = Int.toNat (v + 2 ^ 680) := rfl
theorem dW_cons_succ (v : ℤ) (l : List ℤ) (i : ℕ) : dW (v :: l) (i + 1) = dW l i := rfl

theorem packS_eq : ∀ ws : List ℤ, packS ws = ∑ i ∈ range ws.length, dW ws i * BWS ^ i
  | [] => rfl
  | v :: l => by
    have e1 : Int.add v (Int.ofNat (Nat.shiftLeft 1 wB)) = v + 2 ^ 680 := by
      rw [wB_eq, Int.ofNat_eq_coe]; push_cast; rfl
    show Nat.add (Int.toNat (Int.add v (Int.ofNat (Nat.shiftLeft 1 wB)))) (Nat.shiftLeft (packS l) w2loc) = _
    rw [e1, shl_eq, packS_eq l, List.length_cons, sum_range_succ']
    simp only [dW_cons_succ, dW_cons_zero, pow_zero, mul_one, Nat.add_eq]
    rw [add_comm, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_assoc]
    rfl

theorem dW_lt {ws : List ℤ} (h : ∀ w ∈ ws, |w| < 2 ^ 680) (i : ℕ) : dW ws i < 2 ^ 681 := by
  unfold dW
  have hb : |ws.getD i 0| < 2 ^ 680 := by
    rcases Nat.lt_or_ge i ws.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]; norm_num
  rw [abs_lt] at hb
  have : (0 : ℤ) ≤ ws.getD i 0 + 2 ^ 680 := by linarith
  have h2 : ((Int.toNat (ws.getD i 0 + 2 ^ 680) : ℕ) : ℤ) < 2 ^ 681 := by
    rw [Int.toNat_of_nonneg this]; linarith
  exact_mod_cast h2

theorem dW_cast {ws : List ℤ} (h : ∀ w ∈ ws, |w| < 2 ^ 680) (i : ℕ) : (dW ws i : ℤ) = ws.getD i 0 + 2 ^ 680 := by
  unfold dW
  have hb : |ws.getD i 0| < 2 ^ 680 := by
    rcases Nat.lt_or_ge i ws.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]; norm_num
  rw [abs_lt] at hb
  exact Int.toNat_of_nonneg (by linarith)

def accL (ps : List (ℕ × List ℤ)) : Acc :=
  ⟨(ps.map fun x => x.1 * packS x.2).sum, (ps.map Prod.fst).sum, (ps.map fun x => packS x.2).sum, ps.length⟩

theorem accL_cons (x : ℕ × List ℤ) (ps : List (ℕ × List ℤ)) :
    accL (x :: ps) = Acc.add ⟨Nat.mul x.1 (packS x.2), x.1, packS x.2, 1⟩ (accL ps) := by
  simp only [accL, Acc.add, List.map_cons, List.sum_cons, List.length_cons, Nat.add_eq, Nat.mul_eq]
  rw [Nat.add_comm ps.length 1]

theorem accL_append (ps qs : List (ℕ × List ℤ)) : accL (ps ++ qs) = Acc.add (accL ps) (accL qs) := by
  simp only [accL, Acc.add, List.map_append, List.sum_append, List.length_append, Nat.add_eq]

theorem list_sum_range_comm {α : Type*} (ps : List α) (m : ℕ) (g : α → ℕ → ℕ) :
    (ps.map fun x => ∑ i ∈ range m, g x i).sum = ∑ i ∈ range m, (ps.map fun x => g x i).sum := by
  induction ps with
  | nil => simp
  | cons x ps ih => simp only [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]

def TermsOK (m : ℕ) (ps : List (ℕ × List ℤ)) : Prop :=
  ps.length ≤ 256 ∧ ∀ x ∈ ps, x.1 < 2 ^ 77 ∧ x.2.length = m ∧ ∀ w ∈ x.2, |w| < 2 ^ 680

theorem list_sum_le_len {α : Type*} (ps : List α) (g : α → ℕ) (M : ℕ) (h : ∀ x ∈ ps, g x ≤ M) :
    (ps.map g).sum ≤ ps.length * M := by
  have := List.sum_le_card_nsmul (ps.map g) M (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx)
  simpa using this

theorem dg_of_eq {x m i : ℕ} (c : ℕ → ℕ) (hi : i < m) (hc : ∀ j < m, c j < BWS)
    (hx : x = ∑ j ∈ range m, c j * BWS ^ j) : dg BWS x i = c i := by
  rw [hx]; exact dg_sum (B := BWS) (Nat.two_pow_pos 768) c m i hi hc

theorem acc_digits {m : ℕ} {ps : List (ℕ × List ℤ)} (h : TermsOK m ps) {i : ℕ} (hi : i < m) :
    dg BWS (accL ps).a i = (ps.map fun x => x.1 * dW x.2 i).sum ∧
      dg BWS (accL ps).p i = (ps.map fun x => dW x.2 i).sum := by
  obtain ⟨hl, hx⟩ := h
  have ea : (accL ps).a = ∑ j ∈ range m, (ps.map fun x => x.1 * dW x.2 j).sum * BWS ^ j := by
    show (ps.map fun x => x.1 * packS x.2).sum = _
    have : ∀ x ∈ ps, x.1 * packS x.2 = ∑ j ∈ range m, x.1 * dW x.2 j * BWS ^ j := by
      intro x hx'
      rw [packS_eq, (hx x hx').2.1, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [List.map_congr_left this, list_sum_range_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
  have ep : (accL ps).p = ∑ j ∈ range m, (ps.map fun x => dW x.2 j).sum * BWS ^ j := by
    show (ps.map fun x => packS x.2).sum = _
    have : ∀ x ∈ ps, packS x.2 = ∑ j ∈ range m, dW x.2 j * BWS ^ j := by
      intro x hx'
      rw [packS_eq, (hx x hx').2.1]
    rw [List.map_congr_left this, list_sum_range_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
  have hba : ∀ j < m, (ps.map fun x => x.1 * dW x.2 j).sum < BWS := by
    intro j _
    refine lt_of_le_of_lt (list_sum_le_len ps _ (2 ^ 77 * 2 ^ 681) fun x hx' => ?_) ?_
    · exact Nat.mul_le_mul (hx x hx').1.le (dW_lt (hx x hx').2.2 j).le
    · calc ps.length * (2 ^ 77 * 2 ^ 681) ≤ 256 * (2 ^ 77 * 2 ^ 681) := Nat.mul_le_mul_right _ hl
        _ < BWS := by norm_num
  have hbp : ∀ j < m, (ps.map fun x => dW x.2 j).sum < BWS := by
    intro j _
    refine lt_of_le_of_lt (list_sum_le_len ps _ (2 ^ 681) fun x hx' => (dW_lt (hx x hx').2.2 j).le) ?_
    calc ps.length * 2 ^ 681 ≤ 256 * 2 ^ 681 := Nat.mul_le_mul_right _ hl
      _ < BWS := by norm_num
  exact ⟨dg_of_eq _ hi hba ea, dg_of_eq _ hi hbp ep⟩

def vAt (acc : Acc) (a p : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc)) (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
    (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))

def SVal (ps : List (ℕ × List ℤ)) (i : ℕ) : ℤ := (ps.map fun x => ((x.1 : ℤ) - OZ) * x.2.getD i 0).sum

theorem SVal_abs {ps : List (ℕ × List ℤ)} {m : ℕ} (h : TermsOK m ps) (i : ℕ) : |SVal ps i| ≤ 2 ^ 765 := by
  obtain ⟨hl, hx⟩ := h
  unfold SVal
  have hb : ∀ x ∈ ps, |((x.1 : ℤ) - OZ) * x.2.getD i 0| ≤ 2 ^ 77 * 2 ^ 680 := by
    intro x hx'
    obtain ⟨h1, -, h3⟩ := hx x hx'
    rw [abs_mul]
    have hw : |x.2.getD i 0| ≤ 2 ^ 680 := by
      rcases Nat.lt_or_ge i x.2.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]; exact (h3 _ (List.getElem_mem hi)).le
      · rw [List.getD_eq_default _ _ hi]; norm_num
    have ht : |((x.1 : ℤ) - OZ)| ≤ 2 ^ 77 := by
      rw [OZ_eq, abs_le]; push_cast
      have : (x.1 : ℤ) < 2 ^ 77 := by exact_mod_cast h1
      constructor <;> linarith [(Nat.cast_nonneg x.1 : (0 : ℤ) ≤ x.1)]
    exact mul_le_mul ht hw (abs_nonneg _) (by norm_num)
  have key : ∀ (l : List (ℕ × List ℤ)), (∀ x ∈ l, |((x.1 : ℤ) - OZ) * x.2.getD i 0| ≤ 2 ^ 77 * 2 ^ 680) →
      |(l.map fun x => ((x.1 : ℤ) - OZ) * x.2.getD i 0).sum| ≤ l.length * (2 ^ 77 * 2 ^ 680) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro hl'
      rw [List.map_cons, List.sum_cons, List.length_cons]
      refine (abs_add_le _ _).trans ?_
      have h1 := hl' y List.mem_cons_self
      have h2 := ih fun x hx' => hl' x (List.mem_cons_of_mem _ hx')
      push_cast; linarith
  refine (key ps hb).trans ?_
  have : (ps.length : ℤ) ≤ 256 := by exact_mod_cast hl
  calc (ps.length : ℤ) * (2 ^ 77 * 2 ^ 680) ≤ 256 * (2 ^ 77 * 2 ^ 680) := by
        exact mul_le_mul_of_nonneg_right this (by norm_num)
    _ = 2 ^ 765 := by norm_num

theorem OV_pow1200 : OV = 2 ^ 1200 := by unfold OV; rw [shiftLeft_one]

theorem vAt_eq {m : ℕ} {ps : List (ℕ × List ℤ)} (h : TermsOK m ps) {i : ℕ} (hi : i < m) :
    ((vAt (accL ps) ((accL ps).a / BWS ^ i) ((accL ps).p / BWS ^ i) : ℕ) : ℤ) = SVal ps i + OV := by
  obtain ⟨da, dp'⟩ := acc_digits h hi
  have ha : Nat.mod ((accL ps).a / BWS ^ i) (Nat.shiftLeft 1 w2loc) = dg BWS (accL ps).a i := by
    rw [w2loc_eq]; rfl
  have hp : Nat.mod ((accL ps).p / BWS ^ i) (Nat.shiftLeft 1 w2loc) = dg BWS (accL ps).p i := by
    rw [w2loc_eq]; rfl
  unfold vAt
  rw [ha, hp, da, dp', wB_eq]
  simp only [Nat.add_eq, Nat.mul_eq]
  have hx := h.2

  have key : (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * (accL ps).c + OV) : ℕ) : ℤ) -
      ((2 ^ 680 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) = SVal ps i + OV := by
    show (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * ps.length + OV) : ℕ) : ℤ) -
      ((2 ^ 680 * (ps.map Prod.fst).sum + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) = SVal ps i + OV
    unfold SVal
    clear da dp' ha hp h
    induction ps with
    | nil => simp
    | cons y l ih =>
      have hy := dW_cast (hx y List.mem_cons_self).2.2 i
      have ih' := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      push_cast at ih' ⊢
      rw [hy]
      linear_combination ih'
  have hS := SVal_abs h i
  rw [abs_le] at hS
  have hpos : (0 : ℤ) ≤ SVal ps i + OV := by rw [OV_pow1200]; push_cast; linarith [hS.1]
  have hle : 2 ^ 680 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum ≤
      (ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * (accL ps).c + OV) := by
    have : (0 : ℤ) ≤ (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * (accL ps).c + OV) : ℕ) : ℤ) -
        ((2 ^ 680 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) := by rw [key]; exact hpos
    exact_mod_cast sub_nonneg.mp this
  rw [show Nat.sub ((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * (accL ps).c + OV))
      (2 ^ 680 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum) =
      (ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 680 * (accL ps).c + OV) -
      (2 ^ 680 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum) from rfl, Nat.cast_sub hle, key]

noncomputable def locRec (mk HA HC : ℕ) (acc : Acc) (tail : List Item) (slots : List (ℕ × ℕ)) : ℕ → ℕ → List Item :=
  List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
    (fun g _ ih a p =>
      cond (Nat.beq (vAt acc a p) OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
        ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
          ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots

theorem locItems_eq (mk HA HC : ℕ) (acc : Acc) (slots : List (ℕ × ℕ)) (tail : List Item) :
    locItems mk HA HC acc slots tail = locRec mk HA HC acc tail slots acc.a acc.p := rfl

theorem locRec_cons (mk HA HC : ℕ) (acc : Acc) (tail : List Item) (g : ℕ × ℕ) (sl : List (ℕ × ℕ)) (a p : ℕ) :
    locRec mk HA HC acc tail (g :: sl) a p = cond (Nat.beq (vAt acc a p) OV)
      (locRec mk HA HC acc tail sl (a / BWS) (p / BWS))
      ((pc (g.1 + HA) (g.2 + HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
        locRec mk HA HC acc tail sl (a / BWS) (p / BWS)) := by
  show cond (Nat.beq (vAt acc a p) OV) (locRec mk HA HC acc tail sl (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
      ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
        locRec mk HA HC acc tail sl (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc)) = _
  rw [shr_eq, shr_eq, show (2 : ℕ) ^ w2loc = BWS from rfl]
  rfl

theorem iv_scaled {mk v : ℕ} {S : ℤ} (hmk : 1 ≤ mk) (hv : (v : ℤ) = S + OV) (hb : |(mk : ℤ) * S| ≤ OV) (c : ℕ) :
    iv (c, Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) = mk * S := by
  unfold iv
  dsimp only
  rw [abs_le] at hb
  have h1 : (mk - 1) * OV ≤ mk * v := by
    have : ((mk - 1 : ℕ) : ℤ) * OV ≤ mk * v := by
      rw [hv, Nat.cast_sub hmk]; push_cast; nlinarith
    exact_mod_cast this
  rw [show Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV) = mk * v - (mk - 1) * OV from rfl, Nat.cast_sub h1]
  push_cast
  rw [Nat.cast_sub hmk, hv]; push_cast; ring

theorem locRec_lf {R : Type*} [CommRing R] (f : ℕ → R) {mk HA HC : ℕ} (hmk : 1 ≤ mk) (acc : Acc) (tail : List Item) :
    ∀ (sl : List (ℕ × ℕ)) (a p : ℕ) (S : ℕ → ℤ),
      (∀ i < sl.length, ((vAt acc (a / BWS ^ i) (p / BWS ^ i) : ℕ) : ℤ) = S i + OV) →
      (∀ i < sl.length, |(mk : ℤ) * S i| ≤ OV) →
      lf f (locRec mk HA HC acc tail sl a p) = ∑ i ∈ range sl.length,
          ((((mk : ℤ) * S i : ℤ) : R) * f (pc ((sl.getD i (0, 0)).1 + HA) ((sl.getD i (0, 0)).2 + HC))) + lf f tail ∧
      mass (locRec mk HA HC acc tail sl a p) ≤ ∑ i ∈ range sl.length, ((mk : ℤ) * S i).natAbs + mass tail
  | [], a, p, S, _, _ => by simp [locRec]
  | g :: sl, a, p, S, hv, hb => by
    have ih := locRec_lf f (HA := HA) (HC := HC) hmk acc tail sl (a / BWS) (p / BWS) (fun i => S (i + 1))
      (fun i hi => by
        have := hv (i + 1) (by rw [List.length_cons]; omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']; exact this)
      (fun i hi => hb (i + 1) (by rw [List.length_cons]; omega))
    obtain ⟨ih1, ih2⟩ := ih
    have hv0 := hv 0 (by simp)
    have hb0 := hb 0 (by simp)
    simp only [pow_zero, Nat.div_one] at hv0
    rw [locRec_cons, List.length_cons, sum_range_succ', sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases h0 : vAt acc a p = OV
    · rw [show Nat.beq (vAt acc a p) OV = true from Nat.beq_eq.mpr h0, cond_true]
      have hS : S 0 = 0 := by rw [h0] at hv0; linarith
      rw [hS]
      refine ⟨?_, ?_⟩
      · rw [ih1]; simp
      · simpa using ih2
    · rw [show Nat.beq (vAt acc a p) OV = false from by
        rcases h' : Nat.beq (vAt acc a p) OV with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') h0, cond_false]
      have hi := iv_scaled (c := pc (g.1 + HA) (g.2 + HC)) hmk hv0 hb0
      refine ⟨?_, ?_⟩
      · rw [lf_cons, ih1, hi]; ring
      · rw [mass_cons, hi]; omega

def FWt (G : ℕ → ℕ → List ℤ) (a : ℕ) : List ℕ := range16.map fun b => packS (G a b)

theorem range16_eq : range16 = List.range 16 := rfl

theorem range16_drop {α : Type*} (F : ℕ → α) {lo : ℕ} (h : lo < 16) :
    (range16.map F).drop lo = F lo :: (range16.map F).drop (lo + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_map, range16_eq, List.length_range]; exact h)]
  congr 1
  rw [List.getElem_map]
  congr 1
  simp [range16_eq]

noncomputable def tzR (n A B : ℕ) : ℕ :=
  zoff (bconst n) (prepRow (bconst n) A []).A (prepRow (bconst n) A []).dsO (prepRow (bconst n) B []).B
    (prepRow (bconst n) B []).dsO

theorem tzR_eq {n A B : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) (h' : rowOK n B = true) :
    (tzR n A B : ℤ) = zint n A B + OZ := by
  rw [tzR, zoff_eq [] [] hn hn2 h h', OZ_eq]; push_cast; ring

theorem prepRows_eq (n : ℕ) (F : ℕ → List ℕ) (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ), lo + rows.length ≤ 16 →
    prepRows (bconst n) rows ((range16.map F).drop lo) =
      (rowsFrom lo u rows).map fun r => prepRow (bconst n) r.A (F r.w)
  | [], _, _ => rfl
  | A :: rows, lo, h => by
    rw [List.length_cons] at h
    rw [range16_drop F (by omega)]
    show prepRow (bconst n) A (F lo) :: prepRows (bconst n) rows ((range16.map F).drop (lo + 1)) = _
    rw [prepRows_eq n F u rows (lo + 1) (by omega)]
    rfl

theorem accRow_eq (n : ℕ) (F : ℕ → List ℕ) (G : ℕ → List ℤ) (A : ℕ) (pwr : List ℕ)
    (hpw : pwr = range16.map fun b => packS (G b)) (u : List UTerm) :
    ∀ (rows : List ℕ) (lo : ℕ), lo + rows.length ≤ 16 →
      accRow (bconst n) (prepRow (bconst n) A pwr) ((rowsFrom lo u rows).map fun r => prepRow (bconst n) r.A (F r.w))
        (pwr.drop lo) = accL ((rowsFrom lo u rows).map fun s => (tzR n A s.A, G s.w))
  | [], _, _ => rfl
  | B :: rows, lo, h => by
    rw [List.length_cons] at h
    have ih := accRow_eq n F G A pwr hpw u rows (lo + 1) (by omega)
    have e : pwr.drop lo = packS (G lo) :: pwr.drop (lo + 1) := by
      rw [hpw]; exact range16_drop (fun b => packS (G b)) (by omega)
    rw [e]
    show Acc.add ⟨Nat.mul (tzR n A B) (packS (G lo)), tzR n A B, packS (G lo), 1⟩
      (accRow (bconst n) (prepRow (bconst n) A pwr) ((rowsFrom (lo + 1) u rows).map fun r =>
        prepRow (bconst n) r.A (F r.w)) (pwr.drop (lo + 1))) = _
    rw [ih, show rowsFrom lo u (B :: rows) = ⟨lo, u, B⟩ :: rowsFrom (lo + 1) u rows from rfl, List.map_cons,
      accL_cons]

noncomputable def accXL (bc : BConst) (rs : List PRow) (Y : PGroup) : Acc :=
  List.rec (motive := fun _ => Acc) ⟨0, 0, 0, 0⟩ (fun r _ ih => Acc.add (accRow bc r Y.rows (r.pw.drop Y.lo)) ih) rs

theorem accXY_eq_XL (bc : BConst) (X Y : PGroup) : accXY bc X Y = accXL bc X.rows Y := rfl

noncomputable def prepG (n : ℕ) (F : ℕ → List ℕ) (g : Group) : PGroup :=
  ⟨g.lo, g.u, prepRows (bconst n) g.rows ((range16.map F).drop g.lo)⟩

def rowsG (g : Group) : List LRow := rowsFrom g.lo g.u g.rows

noncomputable def termsXY (n : ℕ) (G : ℕ → ℕ → List ℤ) (gX gY : Group) : List (ℕ × List ℤ) :=
  (rowsG gX).flatMap fun r => (rowsG gY).map fun s => (tzR n r.A s.A, G r.w s.w)

theorem accXY_eq (n : ℕ) (G : ℕ → ℕ → List ℤ) (gX gY : Group) (hY : gY.lo + gY.rows.length ≤ 16)
    (hX : gX.lo + gX.rows.length ≤ 16) :
    accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY) = accL (termsXY n G gX gY) := by
  rw [accXY_eq_XL]
  show accXL (bconst n) (prepRows (bconst n) gX.rows ((range16.map (FWt G)).drop gX.lo)) (prepG n (FWt G) gY) = _
  rw [prepRows_eq n (FWt G) gX.u gX.rows gX.lo hX]
  unfold termsXY rowsG
  generalize rowsFrom gX.lo gX.u gX.rows = L
  induction L with
  | nil => rfl
  | cons r L ih =>
    show Acc.add (accRow (bconst n) (prepRow (bconst n) r.A (FWt G r.w))
        (prepRows (bconst n) gY.rows ((range16.map (FWt G)).drop gY.lo)) ((FWt G r.w).drop gY.lo))
      (accXL (bconst n) (L.map fun r => prepRow (bconst n) r.A (FWt G r.w)) (prepG n (FWt G) gY)) = _
    rw [ih, List.flatMap_cons, accL_append, prepRows_eq n (FWt G) gY.u gY.rows gY.lo hY,
      accRow_eq n (FWt G) (G r.w) r.A (FWt G r.w) rfl gY.u gY.rows gY.lo hY]

theorem mem_rowsFrom {u : List UTerm} : ∀ {rows : List ℕ} {lo : ℕ} {r : LRow}, r ∈ rowsFrom lo u rows →
    lo ≤ r.w ∧ r.w < lo + rows.length ∧ r.u = u ∧ r.A ∈ rows
  | [], _, _, h => by simp [rowsFrom] at h
  | A :: rows, lo, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := mem_rowsFrom h
      refine ⟨by omega, by rw [List.length_cons]; omega, h3, List.mem_cons_of_mem _ h4⟩

theorem length_rowsFrom (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ), (rowsFrom lo u rows).length = rows.length
  | [], _ => rfl
  | _ :: rows, lo => by simp [rowsFrom, length_rowsFrom u rows (lo + 1)]

def LGroupOK (n : ℕ) (g : Group) : Prop := g.lo + g.rows.length ≤ 16 ∧ ∀ A ∈ g.rows, rowOK n A = true

def SlotsOK (G : ℕ → ℕ → List ℤ) (m : ℕ) : Prop := ∀ a < 16, ∀ b < 16, (G a b).length = m ∧ ∀ w ∈ G a b, |w| < 2 ^ 680

theorem termsXY_ok {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) {G : ℕ → ℕ → List ℤ} {m : ℕ} (hG : SlotsOK G m)
    {gX gY : Group} (hX : LGroupOK n gX) (hY : LGroupOK n gY) : TermsOK m (termsXY n G gX gY) := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold termsXY
    rw [List.length_flatMap]
    have : ∀ r ∈ rowsG gX, ((rowsG gY).map fun s => (tzR n r.A s.A, G r.w s.w)).length ≤ 16 := by
      intro r _; rw [List.length_map, rowsG, length_rowsFrom]; have := hY.1; omega
    refine (list_sum_le_len _ _ 16 this).trans ?_
    rw [rowsG, length_rowsFrom]; have := hX.1; omega
  · unfold termsXY at hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, hr2, -, hr4⟩ := mem_rowsFrom hr
    obtain ⟨-, hs2, -, hs4⟩ := mem_rowsFrom hs
    have hz := zint_abs_le (hX.2 _ hr4) (hY.2 _ hs4)
    have ht := tzR_eq hn hn2 (hX.2 _ hr4) (hY.2 _ hs4)
    obtain ⟨hl, hw⟩ := hG r.w (by have := hX.1; omega) s.w (by have := hY.1; omega)
    refine ⟨?_, hl, hw⟩
    have : (tzR n r.A s.A : ℤ) < 2 ^ 77 := by
      rw [ht, OZ_eq]; rw [abs_le] at hz; push_cast
      have : (n : ℤ) * 2 ^ 66 ≤ 1000 * 2 ^ 66 := by
        have : (n : ℤ) ≤ 1000 := by exact_mod_cast hn2
        nlinarith
      linarith [hz.2]
    exact_mod_cast this

theorem list_sum_flatMap {α β : Type*} {M : Type*} [AddCommMonoid M] (L : List α) (F : α → List β) (g : β → M) :
    ((L.flatMap F).map g).sum = (L.map fun a => ((F a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

section

variable {R : Type*} [CommRing R] (f : ℕ → R)

noncomputable def locT (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) (r s : LRow) : R :=
  ((zint n r.A s.A : ℤ) : R) * ∑ i ∈ range slots.length, (((G r.w s.w).getD i 0 : ℤ) : R) *
    f (pc ((slots.getD i (0, 0)).1 + (uA r.u + uC s.u)) ((slots.getD i (0, 0)).2 + (uC r.u + uA s.u)))

noncomputable def TTp (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) (gX gY : Group) : R :=
  ((rowsG gX).map fun r => ((rowsG gY).map fun s => locT f n G slots r s).sum).sum

theorem regroup_slots (ps : List (ℕ × List ℤ)) (m mk : ℕ) (F : ℕ → R) :
    ∑ i ∈ range m, ((((mk : ℤ) * SVal ps i : ℤ) : R) * F i) =
      (mk : R) * (ps.map fun x => ((((x.1 : ℤ) - OZ : ℤ) : R) * ∑ i ∈ range m, ((x.2.getD i 0 : ℤ) : R) * F i)).sum := by
  induction ps with
  | nil => simp [SVal]
  | cons x ps ih =>
    have e : ∀ i, SVal (x :: ps) i = ((x.1 : ℤ) - OZ) * x.2.getD i 0 + SVal ps i := fun i => by simp [SVal]
    simp only [e, mul_add, Int.cast_add, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring

theorem locPair_lf {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) {mk : ℕ} (hmk : 1 ≤ mk) (hmk2 : mk ≤ 2 ^ 11)
    {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} (hG : SlotsOK G slots.length)
    {gX gY : Group} (hX : LGroupOK n gX) (hY : LGroupOK n gY) (tail : List Item) :
    lf f (locItems mk (Nat.add (uA gX.u) (uC gY.u)) (Nat.add (uC gX.u) (uA gY.u))
      (accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY)) slots tail) =
        (mk : R) * TTp f n G slots gX gY + lf f tail ∧
      mass (locItems mk (Nat.add (uA gX.u) (uC gY.u)) (Nat.add (uC gX.u) (uA gY.u))
        (accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY)) slots tail) ≤
        slots.length * 2 ^ 776 + mass tail := by
  have hT := termsXY_ok hn hn2 hG hX hY
  rw [accXY_eq n G gX gY hY.1 hX.1, locItems_eq]
  have hSb : ∀ i, |(mk : ℤ) * SVal (termsXY n G gX gY) i| ≤ 2 ^ 776 := by
    intro i
    rw [abs_mul, Nat.abs_cast]
    have h1 := SVal_abs hT i
    have h2 : (mk : ℤ) ≤ 2 ^ 11 := by exact_mod_cast hmk2
    calc (mk : ℤ) * |SVal (termsXY n G gX gY) i| ≤ 2 ^ 11 * 2 ^ 765 :=
          mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = 2 ^ 776 := by norm_num
  obtain ⟨h1, h2⟩ := locRec_lf f hmk (accL (termsXY n G gX gY)) tail slots _ _ (SVal (termsXY n G gX gY))
    (fun i hi => vAt_eq hT hi) (fun i _ => (hSb i).trans (by rw [OV_pow1200]; norm_num))
  refine ⟨?_, ?_⟩
  · rw [h1, regroup_slots, termsXY, list_sum_flatMap]
    unfold TTp
    congr 2
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨-, -, hru, hrA⟩ := mem_rowsFrom hr
    obtain ⟨-, -, hsu, hsA⟩ := mem_rowsFrom hs
    simp only [Function.comp, locT, hru, hsu, Nat.add_eq]
    rw [show ((tzR n r.A s.A : ℤ) - OZ) = zint n r.A s.A by rw [tzR_eq hn hn2 (hX.2 _ hrA) (hY.2 _ hsA)]; ring]
  · refine h2.trans ?_
    have : ∑ i ∈ range slots.length, ((mk : ℤ) * SVal (termsXY n G gX gY) i).natAbs ≤
        ∑ _i ∈ range slots.length, 2 ^ 776 := by
      refine sum_le_sum fun i _ => ?_
      have := hSb i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    simp only [sum_const, card_range, smul_eq_mul] at this
    omega

noncomputable def LGsum (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) : List Group → R
  | [] => 0
  | X :: Ys => TTp f n G slots X X + (Ys.map fun Y => 2 * TTp f n G slots X Y).sum + LGsum n G slots Ys

theorem locGroups_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hk : 1 ≤ k) (hk2 : k ≤ 2 ^ 10)
    {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} (hG : SlotsOK G slots.length) :
    ∀ gs : List Group, (∀ g ∈ gs, LGroupOK n g) →
      lf f (locGroups (bconst n) k slots (gs.map (prepG n (FWt G)))) = (k : R) * LGsum f n G slots gs ∧
      mass (locGroups (bconst n) k slots (gs.map (prepG n (FWt G)))) ≤ gs.length ^ 2 * (slots.length * 2 ^ 776)
  | [], _ => by simp [locGroups, LGsum]
  | X :: Ys, h => by
    have hX := h X List.mem_cons_self
    have hYs : ∀ g ∈ Ys, LGroupOK n g := fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨ih1, ih2⟩ := locGroups_lf hn hn2 hk hk2 hG Ys hYs
    have hin : ∀ Zs : List Group, (∀ g ∈ Zs, LGroupOK n g) →
        lf f (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) =
          (k : R) * (Zs.map fun Y => 2 * TTp f n G slots X Y).sum +
            lf f (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G)))) ∧
        mass (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) ≤
          Zs.length * (slots.length * 2 ^ 776) + mass (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G)))) := by
      intro Zs
      induction Zs with
      | nil => intro _; simp
      | cons Z Zs ihZ =>
        intro hZ
        obtain ⟨i1, i2⟩ := ihZ fun g hg => hZ g (List.mem_cons_of_mem _ hg)
        obtain ⟨p1, p2⟩ := locPair_lf f hn hn2 (mk := Nat.mul 2 k) (by rw [Nat.mul_eq]; omega)
          (by rw [Nat.mul_eq]; omega) hG hX (hZ Z List.mem_cons_self)
          (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G))))
        have e : (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) ((Z :: Zs).map (prepG n (FWt G)))) =
            locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Z.u)) (Nat.add (uC X.u) (uA Z.u))
              (accXY (bconst n) (prepG n (FWt G) X) (prepG n (FWt G) Z)) slots
              (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
                (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
                  (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) := rfl
        rw [e]
        refine ⟨?_, ?_⟩
        · rw [p1, i1, List.map_cons, List.sum_cons, Nat.mul_eq]; push_cast; ring
        · rw [List.length_cons]
          have : (Zs.length + 1) * (slots.length * 2 ^ 776) = Zs.length * (slots.length * 2 ^ 776) +
            slots.length * 2 ^ 776 := by ring
          omega
    obtain ⟨h1, h2⟩ := hin Ys hYs
    obtain ⟨p1, p2⟩ := locPair_lf f hn hn2 (mk := k) hk (by omega) hG hX hX
      (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
        (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
          (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Ys.map (prepG n (FWt G))))
    have e : locGroups (bconst n) k slots ((X :: Ys).map (prepG n (FWt G))) =
        locItems k (Nat.add (uA X.u) (uC X.u)) (Nat.add (uC X.u) (uA X.u))
          (accXY (bconst n) (prepG n (FWt G) X) (prepG n (FWt G) X)) slots
          (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Ys.map (prepG n (FWt G)))) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [p1, h1, ih1, LGsum]; ring
    · rw [List.length_cons]
      generalize slots.length * 2 ^ 776 = M at p2 h2 ih2 ⊢
      have : (Ys.length + 1) ^ 2 * M = Ys.length ^ 2 * M + Ys.length * M + Ys.length * M + M := by ring
      omega

theorem prepGroups_eq (n : ℕ) (G : ℕ → ℕ → List ℤ) :
    ∀ gs : List Group, prepGroups (bconst n) (range16.map (FWt G)) gs = gs.map (prepG n (FWt G))
  | [] => rfl
  | g :: gs => by
    show prepG n (FWt G) g :: prepGroups (bconst n) (range16.map (FWt G)) gs = _
    rw [prepGroups_eq n G gs]; rfl

theorem pwTable_eq (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu : ℕ) :
    pwTable DL wid Lint mu = range16.map (FWt (wslots DL wid Lint mu)) := rfl

theorem locOut_lf (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block)
    (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000) (hk : 1 ≤ blk.k) (hk2 : blk.k ≤ 2 ^ 10)
    (hg : ∀ g ∈ blk.groups, LGroupOK blk.n g) (hW : SlotsOK (wslots DL wid Lint blk.mu) (locSlots Gs).length)
    (hOV : blk.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 776) ≤ OV) :
    lf f (locOut DL wid Lint Gs blk) = (blk.k : R) * LGsum f blk.n (wslots DL wid Lint blk.mu) (locSlots Gs) blk.groups ∧
      mass (locOut DL wid Lint Gs blk) ≤ blk.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 776) := by
  obtain ⟨g1, g2⟩ := locGroups_lf f hn hn2 hk hk2 hW blk.groups hg
  show lf f (msort (locGroups (bconst blk.n) blk.k (locSlots Gs)
    (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups))) = _ ∧
    mass (msort (locGroups (bconst blk.n) blk.k (locSlots Gs)
      (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups))) ≤ _
  rw [pwTable_eq, prepGroups_eq]
  obtain ⟨s1, s2⟩ := msort_lf f _ (g2.trans hOV)
  exact ⟨s1.trans g1, s2.trans g2⟩

def DSum {α : Type*} (F : α → α → R) (A B : List α) : R := (A.map fun r => (B.map fun s => F r s).sum).sum

theorem DSum_append {α : Type*} (F : α → α → R) (A B : List α) :
    DSum F (A ++ B) (A ++ B) = DSum F A A + DSum F A B + DSum F B A + DSum F B B := by
  unfold DSum
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  ring

theorem DSum_swap {α : Type*} (F : α → α → R) (A B : List α) (h : ∀ r ∈ A, ∀ s ∈ B, F r s = F s r) :
    DSum F B A = DSum F A B := by
  unfold DSum
  rw [list_sum_comm]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  congr 1
  exact List.map_congr_left fun s hs => (h r hr s hs).symm

theorem LGsum_eq_DSum {n : ℕ} {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} : ∀ gs : List Group,
    (∀ r ∈ gs.flatMap rowsG, ∀ s ∈ gs.flatMap rowsG, locT f n G slots r s = locT f n G slots s r) →
    LGsum f n G slots gs = DSum (locT f n G slots) (gs.flatMap rowsG) (gs.flatMap rowsG)
  | [], _ => by simp [LGsum, DSum]
  | X :: Ys, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [DSum_append, LGsum, LGsum_eq_DSum Ys fun r hr s hs => h r (List.mem_append_right _ hr) s (List.mem_append_right _ hs),
      DSum_swap (locT f n G slots) (rowsG X) (Ys.flatMap rowsG)
        fun r hr s hs => h r (List.mem_append_left _ hr) s (List.mem_append_right _ hs)]
    have e : DSum (locT f n G slots) (rowsG X) (Ys.flatMap rowsG) = (Ys.map fun Y => TTp f n G slots X Y).sum := by
      unfold DSum TTp
      simp only [list_sum_flatMap]
      rw [list_sum_comm]
    have e2 : (Ys.map fun Y => 2 * TTp f n G slots X Y).sum = 2 * (Ys.map fun Y => TTp f n G slots X Y).sum := by
      rw [List.sum_map_mul_left]
    rw [e, e2]
    unfold DSum TTp
    ring

end

end Distinct67.WPF.LB
end Src_Distinct67_WPF_SoundLoc

section Src_Distinct67_WPF_SoundBlock

open Finset MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF.LB

attribute [local irreducible] PM OV OZ

set_option exponentiation.threshold 2000

structure LocExtra (ce : Cert) : Prop where

  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k

  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1

  bq : ce.bq < ce.coords.length

  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 776)).sum ≤ OV

variable (ce : Cert) (bd : Base)

theorem check_facts_blk (hc : check ce = true) :
    ce.blocks.all (blockOK ce) = true ∧ ce.S % ce.Smom = 0 ∧ ce.S % ce.Sloc = 0 ∧
      corrOK (Tsc ce) ce.lam ce.sig ce.cq = true ∧ ce.cq.length = ce.coords.length ∧ ce.lam.length = 3 := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.2,
    Nat.eq_of_beq_eq_true h.1.2⟩

theorem blockOK_mom {b : Block} (h : blockOK ce b = true) (hm : isMom b = true) :
    1 ≤ b.n ∧ ∀ g ∈ b.groups ++ b.rest, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.rows.length = 1 ∧
      g.u.length ≤ 2 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    refine ⟨h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h.1.1 g hg
    exact ⟨h1, h2, h4⟩
  · simp [isMom] at hm

theorem blockOK_loc {b : Block} (h : blockOK ce b = true) (hl : isLoc b = true) :
    b.rest = [] ∧ pwOK ce.DL ce.wid ce.Lint b.mu = true ∧ 1 ≤ b.n ∧
      ∀ g ∈ b.groups, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.u.length = 1 ∧ g.lo + g.rows.length ≤ 16 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq, List.isEmpty_iff] at h
    refine ⟨h.2.1, h.2.2, h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.1.1 g (List.mem_append_left _ hg)
    exact ⟨h1, h2, h3⟩

theorem valAt_cons (x : Item) (l : List Item) (n : ℕ) :
    valAt (x :: l) n = (if x.1 = n then iv x else 0) + valAt l n := by
  unfold valAt
  rw [List.filter_cons]
  by_cases h : x.1 = n
  · simp [h]
  · simp [h]

theorem valAt_sum (S : Finset ℕ) (g : ℕ → ℝ) :
    ∀ l : List Item, (∀ x ∈ l, x.1 ∈ S) → ∑ n ∈ S, (valAt l n : ℝ) * g n = lf g l
  | [], _ => by simp [valAt]
  | x :: l, h => by
    rw [lf_cons, ← valAt_sum S g l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [valAt_cons, Int.cast_add, add_mul, sum_add_distrib]
    congr 1
    have : ∀ n ∈ S, ((if x.1 = n then iv x else 0 : ℤ) : ℝ) * g n = if x.1 = n then (iv x : ℝ) * g n else 0 :=
      fun n _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, if_pos (h x List.mem_cons_self)]

theorem corrAt_cons (c : ℕ) (n : ℕ) (e : CPE) (l : List CPE) :
    ((e :: l).filter fun e => e.code = n).map (kOf c) =
      if e.code = n then kOf c e :: (l.filter fun e => e.code = n).map (kOf c)
      else (l.filter fun e => e.code = n).map (kOf c) := by
  rw [List.filter_cons]
  by_cases h : e.code = n <;> simp [h]

theorem corrAt_sum (S : Finset ℕ) (c : ℕ) (g : ℕ → ℝ) (hS : ∀ e ∈ cpsC ce, e.code ∈ S) :
    ∑ n ∈ S, (corrAt ce c n : ℝ) * g n = ((cpsC ce).map fun e => (kOf c e : ℝ) * g e.code).sum := by
  unfold corrAt
  generalize cpsC ce = l at hS
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun y hy => hS y (List.mem_cons_of_mem _ hy)]
    have : ∀ n ∈ S, ((((e :: l).filter fun e => e.code = n).map (kOf c)).sum : ℝ) * g n =
        (if e.code = n then (kOf c e : ℝ) * g n else 0) +
          ((((l.filter fun e => e.code = n).map (kOf c)).sum : ℤ) : ℝ) * g n := by
      intro n _
      rw [corrAt_cons]
      split_ifs <;> simp [add_mul]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq, if_pos (hS e List.mem_cons_self)]

theorem selOuts_map (c : ℕ) (l : Bool) (F : Block → List Item) :
    ∀ bs : List Block, selOuts c l bs (bs.map F) = (bs.filter (selB c l)).map F
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.filter_cons]
    simp only [selOuts]
    by_cases h : selB c l b = true
    · rw [if_pos h, if_pos h, selOuts_map c l F bs, List.map_cons]
    · rw [if_neg h, if_neg h, selOuts_map c l F bs]

theorem lfs_map {R : Type*} [CommRing R] (g : ℕ → R) (F : Block → List Item) (bs : List Block) :
    lfs g (bs.map F) = (bs.map fun b => lf g (F b)).sum := by
  unfold lfs; rw [List.map_map]; rfl

def bndB (b : Block) : ℕ := ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 776)

theorem locSlots_length (Gs : List ℕ) : (locSlots Gs).length = 2 * Gs.length + 1 := by
  simp [locSlots]; ring

theorem lget_eq_getD {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by rw [List.getD_cons_succ, ← lget_eq_getD d l k]; rfl

theorem lget_mem {α : Type} (d : α) {l : List α} {k : ℕ} (h : k < l.length) : lget d l k ∈ l := by
  rw [lget_eq_getD, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem slotsOK_abs : ∀ l : List ℤ, slotsOK l = true → ∀ v ∈ l, |v| < 2 ^ 680
  | [], _ => by simp
  | v :: l, h => by
    simp only [slotsOK, Bool.and_eq_true, Nat.blt_eq, wB_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have : (w.natAbs : ℤ) < 2 ^ 680 := by exact_mod_cast h.1
      rwa [Int.natCast_natAbs] at this
    · exact slotsOK_abs l h.2 w hw

theorem negL_length : ∀ l : List ℤ, (negL l).length = l.length
  | [] => rfl
  | _ :: l => by simp [negL, negL_length l]

theorem Lint_len (hs : StructOK ce) {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    (lget [] (lget [] ce.Lint a) b).length = ce.Gs.length + 1 := by
  obtain ⟨-, -, -, -, hL, hr⟩ := hs.win
  have h1 := lget_mem [] (show a < ce.Lint.length by rw [hL]; exact ha)
  obtain ⟨hr1, hr2⟩ := hr _ h1
  exact hr2 _ (lget_mem [] (show b < (lget [] ce.Lint a).length by rw [hr1]; exact hb))

theorem wslots_length (hs : StructOK ce) (mu : ℕ) {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    (wslots ce.DL ce.wid ce.Lint mu a b).length = (locSlots ce.Gs).length := by
  simp only [wslots, List.length_cons, List.length_append, negL_length, List.length_drop, Lint_len ce hs ha hb,
    Lint_len ce hs hb ha, locSlots_length]
  omega

theorem slotsOK_of (hs : StructOK ce) {mu : ℕ} (hp : pwOK ce.DL ce.wid ce.Lint mu = true) :
    SlotsOK (wslots ce.DL ce.wid ce.Lint mu) (locSlots ce.Gs).length := by
  intro a ha b hb
  refine ⟨wslots_length ce hs mu ha hb, ?_⟩
  unfold pwOK at hp
  rw [List.all_eq_true] at hp
  have hpa := hp a (by rw [range16_eq]; exact List.mem_range.mpr ha)
  rw [List.all_eq_true] at hpa
  exact slotsOK_abs _ (hpa b (by rw [range16_eq]; exact List.mem_range.mpr hb))

theorem blockOut_of_mom {b : Block} (hm : isMom b = true) : blockOut ce b = momOut b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · rfl
  · simp [isMom] at hm

theorem blockOut_of_loc {b : Block} (hl : isLoc b = true) :
    blockOut ce b = locOut ce.DL ce.wid ce.Lint ce.Gs b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · rfl

theorem isMom_or_isLoc (b : Block) : isMom b = true ∨ isLoc b = true := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · left; rfl
  · right; rfl

theorem bndB_le (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks) : bndB ce b ≤ OV := by
  refine le_trans ?_ hx.tot
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)

section

variable {R : Type*} [CommRing R] (g : ℕ → R)

theorem blockOut_mom (hc : check ce = true) (hs : StructOK ce) {b : Block} (hb : b ∈ ce.blocks)
    (hm : isMom b = true) :
    lf g (blockOut ce b) = TL g b.n b.k ((b.groups ++ b.rest).map mrow) ∧ mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨-, hg⟩ := blockOK_mom ce hbk hm
  obtain ⟨hn, hn2, hlo, hOV⟩ := hs.mom b hb hm
  rw [blockOut_of_mom ce hm]
  have hg' : ∀ g ∈ b.groups ++ b.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK b.n (mrow g) := by
    intro gr hgr
    obtain ⟨h1, h2, h3⟩ := hg gr hgr
    refine ⟨hlo gr hgr, h2, ?_, h3⟩
    show rowOK b.n (gr.rows.headD 0) = true
    match hr : gr.rows, h2 with
    | [A], _ => exact h1 A (by rw [hr]; exact List.mem_singleton_self A)
  obtain ⟨h1, h2⟩ := momOut_lf (f := g) b hn hn2 hg' hOV
  refine ⟨h1, h2.trans ?_⟩
  unfold bndB
  calc (b.groups ++ b.rest).length ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤
      ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem blockOut_loc (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks)
    (hl : isLoc b = true) :
    lf g (blockOut ce b) = (b.k : R) * LGsum g b.n (wslots ce.DL ce.wid ce.Lint b.mu) (locSlots ce.Gs) b.groups ∧
      mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨hrest, hpw, -, hg⟩ := blockOK_loc ce hbk hl
  obtain ⟨hn, hn2, -, hk2, -⟩ := hs.loc b hb hl
  rw [blockOut_of_loc ce hl]
  have hbnd : b.groups.length ^ 2 * ((locSlots ce.Gs).length * 2 ^ 776) ≤ bndB ce b := by
    unfold bndB
    rw [hrest, List.append_nil, locSlots_length]
    calc b.groups.length ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 776) ≤
        (b.groups.length + 1) ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 776) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h1, h2⟩ := locOut_lf (f := g) ce.DL ce.wid ce.Lint ce.Gs b hn hn2 (hx.locK b hb hl) hk2
    (fun gr hgr => ⟨(hg gr hgr).2.2, (hg gr hgr).1⟩) (slotsOK_of ce hs hpw) (hbnd.trans (bndB_le ce hx hb))
  exact ⟨h1, h2.trans hbnd⟩

end

theorem masss_outs (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) : masss (outsC ce) ≤ OV := by
  refine le_trans ?_ hx.tot
  unfold masss outsC
  rw [List.map_map]
  refine List.sum_le_sum fun b hb => ?_
  rcases isMom_or_isLoc b with h | h
  · exact (blockOut_mom ce (g := fun _ => (0 : ℤ)) hc hs hb h).2
  · exact (blockOut_loc ce (g := fun _ => (0 : ℤ)) hc hs hx hb h).2

theorem lf_classList (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : ℕ) (l : Bool)
    {R : Type*} [CommRing R] (g : ℕ → R) :
    lf g (classList c l ce.blocks (outsC ce)) =
      ((ce.blocks.filter (selB c l)).map fun b => lf g (blockOut ce b)).sum := by
  rw [(classList_lf g c l ce.blocks (outsC ce) (masss_outs ce hc hs hx)).1, outsC, selOuts_map, lfs_map]

theorem fin_DSum {α : Type*} {R : Type*} [CommRing R] (L : List α) (F : α → α → R) :
    ∑ i : Fin L.length, ∑ l : Fin L.length, F (L.get i) (L.get l) = DSum F L L := by
  simp only [List.get_eq_getElem]
  unfold DSum
  rw [← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_fun_getElem]

theorem DSum_map {α β : Type*} {R : Type*} [CommRing R] (F : β → β → R) (h : α → β) (L : List α) :
    DSum F (L.map h) (L.map h) = DSum (fun p q => F (h p) (h q)) L L := by
  unfold DSum; simp only [List.map_map]; rfl

theorem DSum_mul {α : Type*} {R : Type*} [CommRing R] (a : R) (F : α → α → R) (L : List α) :
    DSum (fun p q => a * F p q) L L = a * DSum F L L := by
  unfold DSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.sum_map_mul_left]

theorem DSum_congr {α : Type*} {R : Type*} [CommRing R] {F F' : α → α → R} {L : List α}
    (h : ∀ p ∈ L, ∀ q ∈ L, F p q = F' p q) : DSum F L L = DSum F' L L := by
  unfold DSum
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  exact List.map_congr_left fun q hq => h p hp q hq

theorem fin_zip_sum {α β : Type} {R : Type*} [AddCommMonoid R] (d : β) (F : α → β → R) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      ∑ a : Fin xs.length, F (xs.get a) (lget d ys a) = ((xs.zip ys).map fun p => F p.1 p.2).sum
  | [], _, _ => by simp
  | x :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    show ∑ a : Fin (xs.length + 1), F ((x :: xs).get a) (lget d (y :: ys) a) = _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := fin_zip_sum d F xs ys h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

theorem zipIdx_map_fst {α β : Type*} (G : α → β) : ∀ (bs : List α) (k : ℕ),
    (bs.zipIdx k).map (fun bi => G bi.1) = bs.map G
  | [], _ => rfl
  | b :: bs, k => by rw [List.zipIdx_cons, List.map_cons, zipIdx_map_fst G bs (k + 1), List.map_cons]

theorem sum_map_ite_filter {α : Type*} {R : Type*} [AddCommMonoid R] (P : α → Bool) (F : α → R) :
    ∀ bs : List α, (bs.map fun b => if P b = true then F b else 0).sum = ((bs.filter P).map F).sum
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.sum_cons, List.filter_cons, sum_map_ite_filter P F bs]
    by_cases h : P b = true
    · simp [h]
    · simp [h]

theorem DSum_zipIdx {γ : Type*} {R : Type*} [CommRing R] (F : γ → γ → R) (key : γ → ℕ)
    (rowsOf : Block × ℕ → List γ) (hrow : ∀ bi, ∀ r ∈ rowsOf bi, key r = bi.2)
    (hF : ∀ r s, key r ≠ key s → F r s = 0) : ∀ (bs : List Block) (k : ℕ),
      DSum F ((bs.zipIdx k).flatMap rowsOf) ((bs.zipIdx k).flatMap rowsOf) =
        ((bs.zipIdx k).map fun bi => DSum F (rowsOf bi) (rowsOf bi)).sum
  | [], _ => by simp [DSum]
  | b :: bs, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, DSum_append, DSum_zipIdx F key rowsOf hrow hF bs (k + 1),
      List.map_cons, List.sum_cons]
    have hkey : ∀ s ∈ (bs.zipIdx (k + 1)).flatMap rowsOf, k + 1 ≤ key s := by
      intro s hs
      obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
      rw [hrow bi s hs]
      obtain ⟨x, i⟩ := bi
      exact (List.mem_zipIdx hbi).1
    have h1 : DSum F (rowsOf (b, k)) ((bs.zipIdx (k + 1)).flatMap rowsOf) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact hF r s (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    have h2 : DSum F ((bs.zipIdx (k + 1)).flatMap rowsOf) (rowsOf (b, k)) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact hF s r (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    rw [h1, h2]; ring

theorem sum_fin_lt (n : ℕ) (hn : n ≤ 1000) (H : ℕ → ℝ) :
    ∑ d : Fin 1000, (if (d : ℕ) < n then H d else 0) = ∑ d ∈ range n, H d := by
  rw [Fin.sum_univ_eq_sum_range (fun d => if d < n then H d else 0) 1000,
    show 1000 = n + (1000 - n) by omega, sum_range_add]
  rw [sum_congr rfl fun d hd => if_pos (mem_range.mp hd)]
  rw [sum_congr rfl fun d _ => if_neg (by omega : ¬ n + d < n), sum_const_zero, add_zero]

theorem uVec_sum (hSm : 0 < ce.Smom) (r r' : URow) (hbi : r.bi < ce.blocks.length) (hn : r.n ≤ 1000)
    (hk : r.k = r'.k) (hnn : r.n = r'.n) :
    ∑ x, uVec ce r x * uVec ce r' x = if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0 := by
  have hq : (0 : ℝ) ≤ r.k / ce.Smom := by positivity
  have e : ∀ x : Fin ce.blocks.length × Fin 1000, uVec ce r x * uVec ce r' x =
      if (x.1 : ℕ) = r.bi then (if r.bi = r'.bi then
        (if (x.2 : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 x.2 * fint r'.r.2 x.2) else 0) else 0) else 0 := by
    intro x
    unfold uVec
    rw [← hk, ← hnn]
    by_cases h1 : (x.1 : ℕ) = r.bi
    · rw [if_pos h1]
      by_cases h2 : r.bi = r'.bi
      · rw [if_pos h2]
        by_cases h3 : (x.2 : ℕ) < r.n
        · rw [if_pos (show (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n from ⟨h1, h3⟩),
            if_pos (show (x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n from ⟨h1.trans h2, h3⟩), if_pos h3]
          have := Real.mul_self_sqrt hq
          calc √(↑r.k / ↑ce.Smom) * ↑(fint r.r.2 ↑x.2) * (√(↑r.k / ↑ce.Smom) * ↑(fint r'.r.2 ↑x.2)) =
              (√(↑r.k / ↑ce.Smom) * √(↑r.k / ↑ce.Smom)) * (↑(fint r.r.2 ↑x.2) * ↑(fint r'.r.2 ↑x.2)) := by ring
            _ = _ := by rw [this]
        · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h3 h.2), if_neg h3, zero_mul]
      · rw [if_neg h2, if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n) from fun h => h2 (h1.symm.trans h.1)),
          mul_zero]
    · rw [if_neg h1, if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h1 h.1), zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [e]
  have e2 : ∀ a : Fin ce.blocks.length, (∑ y : Fin 1000, if (a : ℕ) = r.bi then (if r.bi = r'.bi then
      (if (y : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y) else 0) else 0) else 0) =
      if (a : ℕ) = r.bi then (if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0 := by
    intro a
    split_ifs
    · rw [sum_fin_lt r.n hn (fun y => (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y)), ← Finset.mul_sum, zint]
      push_cast; rfl
    · simp
    · simp
  simp only [e2]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a = r.bi then (if r.bi = r'.bi then
    (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0) ce.blocks.length, sum_ite_eq',
    if_pos (mem_range.mpr hbi)]

theorem uVec_sum_ne (r r' : URow) (h : r.bi ≠ r'.bi) : ∑ x, uVec ce r x * uVec ce r' x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold uVec
  by_cases h1 : (x.1 : ℕ) = r.bi
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r'.n) from fun h' => h (h1.symm.trans h'.1)), mul_zero]
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h' => h1 h'.1), zero_mul]

def rowsOfC (c : ℕ) (bi : Block × ℕ) : List URow :=
  if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
  else []

theorem uRows_eq (c : ℕ) : uRows ce c = (ce.blocks.tail.zipIdx 1).flatMap (rowsOfC c) := by
  unfold uRows rowsOfC
  rcases ce.blocks with _ | ⟨b, bs⟩
  · rfl
  · rw [List.zipIdx_cons, List.drop_one, List.tail_cons, List.tail_cons]

theorem selB_false (c : ℕ) (b : Block) : selB c false b = true ↔ (b.cls = c ∧ isMom b = true) := by
  unfold selB isMom
  simp [Nat.beq_eq]

theorem selB_true (c : ℕ) (b : Block) : selB c true b = true ↔ (b.cls = c ∧ isLoc b = true) := by
  unfold selB isLoc
  simp [Nat.beq_eq]

theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {k : ℕ} {bi : α × ℕ} (h : bi ∈ l.zipIdx k) : bi.1 ∈ l := by
  obtain ⟨x, i⟩ := bi
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
  rw [h3]; exact List.getElem_mem _

theorem uRows_small (hs : StructOK ce) (c : ℕ) :
    ∀ r ∈ uRows ce c, ∀ t ∈ r.r.1, Small dB t.A ∧ Small dB t.C := by
  intro r hr t ht
  rw [uRows_eq] at hr
  obtain ⟨bi, hbi, hr⟩ := List.mem_flatMap.mp hr
  unfold rowsOfC at hr
  split_ifs at hr with hsel
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact hs.codes.1 bi.1 (List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)) g hg t ht
  · simp at hr

theorem Zu_eq (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (1 / ce.Smom : ℝ) * ((ce.blocks.tail.filter (selB c false)).map fun b =>
        TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow)).sum := by
  have hSm : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hsm := uRows_small ce hs c
  have e1 : ∀ i l : Fin (uRows ce c).length, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1)
        ((uRows ce c).get i) ((uRows ce c).get l) := by
    intro i l
    show (∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x) *
      FPoly.expand (ι c) (FPoly.re (uP ((uRows ce c).get i).r.1 * FPoly.conj (uP ((uRows ce c).get l).r.1))) = _
    rw [expand_uEntry (ι c) _ _ (hsm _ (List.get_mem _ _)) (hsm _ (List.get_mem _ _))]
  simp only [e1]
  rw [fin_DSum (uRows ce c) (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1), uRows_eq,
    DSum_zipIdx _ URow.bi (rowsOfC c) (fun bi r hr => by
      unfold rowsOfC at hr
      split_ifs at hr
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr; rfl
      · simp at hr)
    (fun r s h => by rw [uVec_sum_ne ce r s h, zero_mul])]
  have e2 : ∀ bi ∈ ce.blocks.tail.zipIdx 1, DSum (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) *
      Ent f r.r.1 r'.r.1) (rowsOfC c bi) (rowsOfC c bi) =
      if selB c false bi.1 = true then (1 / ce.Smom : ℝ) * TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow)
      else 0 := by
    intro bi hbi
    have hb : bi.1 ∈ ce.blocks := List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)
    have hlt : bi.2 < ce.blocks.length := by
      obtain ⟨x, i⟩ := bi
      have := (List.mem_zipIdx hbi).2.1
      have h2 : ce.blocks.tail.length + 1 = ce.blocks.length := by
        rcases h : ce.blocks with _ | ⟨b, bs⟩
        · rw [h] at hb; simp at hb
        · simp
      simp only at this ⊢; omega
    unfold rowsOfC
    by_cases hsel : bi.1.cls = c ∧ isMom bi.1 = true
    · rw [if_pos hsel, if_pos ((selB_false c bi.1).mpr hsel), DSum_map]
      have hn2 := (hs.mom bi.1 hb hsel.2).2.1
      rw [DSum_congr (F' := fun p q => (1 / ce.Smom : ℝ) * pairT f bi.1.n bi.1.k (mrow p) (mrow q))
        (fun p _ q _ => by
          dsimp only
          rw [uVec_sum ce hSm ⟨bi.2, bi.1.k, bi.1.n, mrow p⟩ ⟨bi.2, bi.1.k, bi.1.n, mrow q⟩ hlt hn2 rfl rfl,
            if_pos rfl, pairT]
          push_cast; ring), DSum_mul]
      rw [show TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow) = DSum (pairT f bi.1.n bi.1.k)
        ((bi.1.groups ++ bi.1.rest).map mrow) ((bi.1.groups ++ bi.1.rest).map mrow) from rfl, DSum_map]
    · rw [if_neg hsel, if_neg (fun h => hsel ((selB_false c bi.1).mp h))]
      simp [DSum]
  rw [List.map_congr_left e2, zipIdx_map_fst (fun b => if selB c false b = true then
    (1 / ce.Smom : ℝ) * TL f b.n b.k ((b.groups ++ b.rest).map mrow) else 0), sum_map_ite_filter,
    List.sum_map_mul_left]

theorem z0_rows (hs : StructOK ce) :
    ((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow =
      (ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2) := by
  obtain ⟨-, -, -, hrest, -, -, hg, -⟩ := hs.z0
  rw [hrest, List.append_nil]
  generalize (ce.blocks.headD dfltBlock).groups = gs at hg ⊢
  generalize ce.coords.zip ce.y1m = zs at hg ⊢
  induction gs generalizing zs with
  | nil => cases zs <;> simp_all
  | cons g gs ih =>
    cases zs with
    | nil => simp at hg
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hg ⊢
      obtain ⟨⟨-, hu, hr⟩, hrest'⟩ := hg
      refine ⟨?_, ih zs hrest'⟩
      have key : ∀ (u : List UTerm), u.map (fun t => (t.neg, t.A, t.C)) = [(false, z.1.code, 0)] →
          u = [⟨false, z.1.code, 0⟩] := by
        intro u h
        match u, h with
        | [], h => simp at h
        | [t], h =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
          obtain ⟨h1, h2, h3⟩ := h
          cases t; simp_all
        | _ :: _ :: _, h => simp at h
      unfold mrow
      rw [key _ hu, hr]
      rfl

theorem fin_zip_dsum {α β : Type} {R : Type*} [CommRing R] (d : β) (G : α → β → α → β → R) (xs : List α)
    (ys : List β) (h : ys.length = xs.length) :
    ∑ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      DSum (fun p q => G p.1 p.2 q.1 q.2) (xs.zip ys) (xs.zip ys) := by
  have e : ∀ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      ((xs.zip ys).map fun q => G (xs.get a) (lget d ys a) q.1 q.2).sum :=
    fun a => fin_zip_sum d (G (xs.get a) (lget d ys a)) xs ys h
  simp only [e]
  exact fin_zip_sum d (fun x y => ((xs.zip ys).map fun q => G x y q.1 q.2).sum) xs ys h

theorem Ent_single (f : ℕ → ℝ) (a b : ℕ) :
    Ent f [(⟨false, a, 0⟩ : UTerm)] [(⟨false, b, 0⟩ : UTerm)] = f (pc a b) := by
  simp [Ent, sgn, tcode]

theorem Z0_eq (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ a, ∑ b, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := by
  obtain ⟨-, -, -, -, hn0, hSm, -, hy⟩ := hs.z0
  have hSm0 : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  have hk0 : ((ce.blocks.headD dfltBlock).k : ℝ) ≠ 0 := by
    intro h; rw [hSm] at hSm0; have : (ce.blocks.headD dfltBlock).k = 0 := by exact_mod_cast h
    rw [this] at hSm0; simp at hSm0
  rw [z0_rows ce hs, hn0]
  rw [show TL (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) =
    DSum (pairT (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k)
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2))
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) from rfl, DSum_map, ← DSum_mul]
  have e : ∀ a b : Fin ce.coords.length, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
        ι 0 s(kd x.code, kd x'.code)) (ce.coords.get a) (lget 0 ce.y1m a) (ce.coords.get b) (lget 0 ce.y1m b) := by
    intro a b
    show (∑ d : Fin ce.coords.length, ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)) * ι 0 s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) = _
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun d => ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)), zint]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun d _ => by ring
  simp only [e]
  rw [fin_zip_dsum 0 (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
    ι 0 s(kd x.code, kd x'.code)) ce.coords ce.y1m hy]
  refine DSum_congr fun p hp q hq => ?_
  have hpc : p.1.code < PM := (hs.codes.2.1 p.1 (List.of_mem_zip hp).1).lt_PM
  have hqc : q.1.code < PM := (hs.codes.2.1 q.1 (List.of_mem_zip hq).1).lt_PM
  simp only [pairT, Ent_single, dp_pc hpc hqc, hSm]
  push_cast
  field_simp
  ring

theorem conj_conj' (p : FPoly 24) : FPoly.conj (FPoly.conj p) = p := by
  unfold FPoly.conj
  rw [rename_rename, Sum.swap_swap_eq, rename_id_apply]

theorem re_conj' (p : FPoly 24) : FPoly.re (FPoly.conj p) = FPoly.re p := by
  unfold FPoly.re; rw [conj_conj', add_comm]

theorem X_inl_eq (i : Fin 24) : (X (Sum.inl i) : FPoly 24) = monoK (Finsupp.single i 1) 0 := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp

theorem X_inr_eq (i : Fin 24) : (X (Sum.inr i) : FPoly 24) = monoK 0 (Finsupp.single i 1) := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp

theorem expand_neg' (ι : Sym2 K24 → ℝ) (p : FPoly 24) : FPoly.expand ι (-p) = -FPoly.expand ι p := by
  rw [show -p = (-1 : ℚ) • p by simp, expand_smul]; push_cast; ring

theorem expand_sub' (ι : Sym2 K24 → ℝ) (p q : FPoly 24) : FPoly.expand ι (p - q) = FPoly.expand ι p - FPoly.expand ι q := by
  rw [sub_eq_add_neg, expand_add, expand_neg']; ring

theorem expand_CM (ι : Sym2 K24 → ℝ) (x : ℚ) (A C : K24) : FPoly.expand ι (MvPolynomial.C x * monoK A C) = (x : ℝ) * ι s(A, C) := by
  rw [C_mul', expand_smul, expand_monoK]

theorem kd_zero : kd 0 = 0 := by ext i; simp [dg]

theorem fac_eq {G : ℕ} (h : G < 24) : fac G = ⟨G, h⟩ := by ext; simp [fac, Nat.mod_eq_of_lt h]

def locE (c : Fin 3) (r s : LRow) : FPoly 24 :=
  FPoly.re ((-FPoly.holo (qexpC ce (winOf r.w) (winOf s.w)) - FPoly.conj (FPoly.holo (qexpC ce (winOf s.w) (winOf r.w))) -
      MvPolynomial.C ((classMu c : ℚ) * cvalC ce (winOf r.w) * cvalC ce (winOf s.w))) * locP r.u * FPoly.conj (locP s.u))

theorem locE_symm (c : Fin 3) (r s : LRow) : locE ce c r s = locE ce c s r := by
  unfold locE
  conv_lhs => rw [← re_conj']
  congr 1
  simp only [FPoly.conj, map_mul, map_sub, map_neg, rename_C]
  rw [rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply,
    rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply]
  ring

theorem winOf_eq {a : ℕ} (h : a < 16) : winOf a = Fin.succ ⟨a, h⟩ := by
  ext; simp [winOf]; omega

theorem qexpC_win {a b : ℕ} (ha : a < 16) (hb : b < 16) : qexpC ce (winOf a) (winOf b) = qab ce a b := by
  unfold qexpC
  rw [winOf_eq ha, winOf_eq hb, if_neg (fun h => Fin.succ_ne_zero _ h.1), if_pos ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩]
  simp

theorem cvalC_win {a : ℕ} (ha : a < 16) : cvalC ce (winOf a) = (lget 0 ce.wid a : ℚ) / 16 := by
  rw [winOf_eq ha, cvalC, Fin.cases_succ]

theorem locP_mul (u u' : List UTerm) :
    locP u * FPoly.conj (locP u') = monoK (kd (uA u) + kd (uC u')) (kd (uC u) + kd (uA u')) := by
  unfold locP; rw [conj_monoK, monoK_mul]

theorem kd_pow {G : ℕ} (hG : G < 24) : kd (257 ^ G) = Finsupp.single (⟨G, hG⟩ : Fin 24) 1 := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 24) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 24)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 24) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e, kd_enc _ hK]

theorem dp_slot {x y : ℕ} (hx : Small 1 x) (hy : Small 1 y) {u u' : List UTerm} (hu : TS u) (hu' : TS u') :
    dp (pc (x + (uA u + uC u')) (y + (uC u + uA u'))) =
      s(kd x + (kd (uA u) + kd (uC u')), kd y + (kd (uC u) + kd (uA u'))) := by
  obtain ⟨h1, h1'⟩ := kd_add (uA_small hu) (uC_small hu') (by norm_num)
  obtain ⟨h2, h2'⟩ := kd_add (uC_small hu) (uA_small hu') (by norm_num)
  obtain ⟨h3, h3'⟩ := kd_add hx h1' (by norm_num)
  obtain ⟨h4, h4'⟩ := kd_add hy h2' (by norm_num)
  rw [dp_pc h3'.lt_PM h4'.lt_PM, h3, h4, h1, h2]

theorem zipIdx_sum_range {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∀ (l : List ℕ) (k : ℕ), ((l.zipIdx k).map fun gi => F gi.1 gi.2).sum = ∑ i ∈ range l.length, F (l.getD i 0) (k + i)
  | [], _ => by simp
  | x :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum_range F l (k + 1), List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega

theorem expand_sumX_inl (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 24) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inl (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(Finsupp.single (I gi) 1 + A, C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inl ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inl_eq, monoK_mul, expand_CM, zero_add]

theorem expand_sumX_inr (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 24) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inr (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(A, Finsupp.single (I gi) 1 + C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inr ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inr_eq, monoK_mul, expand_CM, zero_add]

theorem holo_qab (a b : ℕ) : FPoly.holo (qab ce a b) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 32) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inl (fac gi.1))).sum := by
  unfold FPoly.holo qab
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]

theorem conj_holo_qab (a b : ℕ) : FPoly.conj (FPoly.holo (qab ce a b)) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 32) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inr (fac gi.1))).sum := by
  rw [holo_qab]
  unfold FPoly.conj
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]

theorem coe_list_eq (l : List ℕ) : (do let a ← l; pure (a : ℚ) : List ℚ) = l.map (fun a => (a : ℚ)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show [(x : ℚ)] ++ (do let a ← l; pure (a : ℚ) : List ℚ) = _
    rw [ih]; rfl
theorem lget_map_cast (l : List ℕ) (k : ℕ) : lget 0 (l.map (fun a => (a : ℚ))) k = ((lget 0 l k : ℕ) : ℚ) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lget_coe (l : List ℕ) (k : ℕ) : lget 0 (do let a ← l; pure (a : ℚ) : List ℚ) k = ((lget 0 l k : ℕ) : ℚ) := by
  rw [coe_list_eq]; exact lget_map_cast l k

theorem negL_getD : ∀ (l : List ℤ) (i : ℕ), (negL l).getD i 0 = -(l.getD i 0)
  | [], i => by simp [negL]
  | v :: l, 0 => rfl
  | v :: l, i + 1 => by
    show (negL l).getD i 0 = -((v :: l).getD (i + 1) 0)
    rw [List.getD_cons_succ, negL_getD l i]

theorem drop1_getD {α : Type} (l : List α) (d : α) (i : ℕ) : (l.drop 1).getD i d = l.getD (i + 1) d := by
  cases l <;> simp

theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl

theorem W_zero (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) :
    (wslots DL wid Lint mu a b).getD 0 0 =
      Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul 16 (Nat.min (lget 0 wid a) (lget 0 wid b)))) 256))
        (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul mu (Nat.mul (lget 0 wid a) (lget 0 wid b)))) 256)))
        (lget 0 (lget [] (lget [] Lint a) b) 0)) (lget 0 (lget [] (lget [] Lint b) a) 0) := rfl

theorem W_succ (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) (hx : x < g) :
    (wslots DL wid Lint mu a b).getD (x + 1) 0 = -(lget 0 (lget [] (lget [] Lint a) b) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hx), negL_getD, drop1_getD]
  simp only [lget_eq_getD]

theorem W_succ' (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) :
    (wslots DL wid Lint mu a b).getD (g + x + 1) 0 = -(lget 0 (lget [] (lget [] Lint b) a) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, show g + x - g = x by omega, negL_getD, drop1_getD]
  simp only [lget_eq_getD]

theorem slot_zero (Gs : List ℕ) : (locSlots Gs).getD 0 (0, 0) = (0, 0) := rfl

theorem slot_succ (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (x + 1) (0, 0) = (257 ^ Gs.getD x 0, 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [List.length_map]; exact hx),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl

theorem slot_succ' (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (Gs.length + x + 1) (0, 0) = (0, 257 ^ Gs.getD x 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
    show Gs.length + x - Gs.length = x by omega,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl

theorem locE_expand (hs : StructOK ce) (c : Fin 3) (ι : Sym2 K24 → ℝ) (r s : LRow) (hr : r.w < 16) (hs' : s.w < 16)
    (hru : TS r.u) (hsu : TS s.u) :
    (ce.DL : ℝ) * FPoly.expand ι (locE ce c r s) = ∑ i ∈ range (locSlots ce.Gs).length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD i 0 : ℤ) : ℝ) *
        ι (dp (pc (((locSlots ce.Gs).getD i (0, 0)).1 + (uA r.u + uC s.u))
          (((locSlots ce.Gs).getD i (0, 0)).2 + (uC r.u + uA s.u)))) := by
  obtain ⟨hDL, hDL0, -, -, -, -⟩ := hs.win
  obtain ⟨D, hD⟩ : 256 ∣ ce.DL := Nat.dvd_of_mod_eq_zero hDL
  have hG : ∀ G ∈ ce.Gs, G < 24 := hs.codes.2.2.2
  have hla := Lint_len ce hs hr hs'
  have hlb := Lint_len ce hs hs' hr
  unfold locE
  rw [qexpC_win ce hr hs', qexpC_win ce hs' hr, cvalC_win ce hr, cvalC_win ce hs', lget_coe, lget_coe, expand_re, mul_assoc, locP_mul,
    sub_mul, sub_mul, neg_mul, expand_sub', expand_sub', expand_neg', holo_qab, conj_holo_qab, add_mul, add_mul,
    expand_add, expand_add, expand_CM, expand_CM, expand_CM, expand_sumX_inl, expand_sumX_inr,
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(Finsupp.single (fac G) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))))),
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac G) 1 + (kd (uC r.u) + kd (uA s.u))))))]
  simp only [lget_coe]
  rw [locSlots_length, sum_range_succ', two_mul, sum_range_add]
  have hgx : ∀ x < ce.Gs.length, ce.Gs.getD x 0 < 24 := fun x hx =>
    hG _ (by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx)
  have e1 : ∀ x ∈ range ce.Gs.length, (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (x + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ _ _ _ _ _ _ hla hx, slot_succ _ hx, dp_slot (small_pow _ (hgx x hx)) (small_zero 1) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  have e2 : ∀ x ∈ range ce.Gs.length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (ce.Gs.length + x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (x + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uC r.u) + kd (uA s.u)))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ' _ _ _ _ _ _ hla, slot_succ' _ hx, dp_slot (small_zero 1) (small_pow _ (hgx x hx)) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, W_zero, slot_zero, dp_slot (small_zero 1) (small_zero 1) hru hsu, kd_zero,
    zero_add, zero_add, sum_neg_distrib, sum_neg_distrib]
  simp only [zero_add]
  set ι0 := ι s(kd (uA r.u) + kd (uC s.u), kd (uC r.u) + kd (uA s.u))
  have hDLr : (ce.DL : ℝ) ≠ 0 := by positivity
  have hs1 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  have hs2 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  set la0 : ℤ := lget 0 (lget [] (lget [] ce.Lint r.w) s.w) 0 with hla0
  set lb0 : ℤ := lget 0 (lget [] (lget [] ce.Lint s.w) r.w) 0 with hlb0
  set ka : ℕ := lget 0 ce.wid r.w with hka
  set kb : ℕ := lget 0 ce.wid s.w with hkb
  have hc0 : (ce.DL : ℝ) * (-((((la0 : ℚ) / ce.DL - (min (ka : ℚ) (kb : ℚ)) / 32 : ℚ) : ℝ)) -
      ((((lb0 : ℚ) / ce.DL - (min (kb : ℚ) (ka : ℚ)) / 32 : ℚ) : ℝ)) -
      ((((classMu c : ℚ) * ((ka : ℚ) / 16) * ((kb : ℚ) / 16) : ℚ) : ℝ))) =
      ((Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul 16 (Nat.min ka kb))) 256))
        (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 256))) la0) lb0 : ℤ) : ℝ) := by
    have h1 : Nat.div (Nat.mul ce.DL (Nat.mul 16 (Nat.min ka kb))) 256 = D * (16 * min ka kb) := by
      rw [show Nat.mul ce.DL (Nat.mul 16 (Nat.min ka kb)) = 256 * (D * (16 * min ka kb)) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have h2 : Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 256 = D * ((c.val + 1) * (ka * kb)) := by
      rw [show Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb)) = 256 * (D * ((c.val + 1) * (ka * kb))) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [h1, h2]
    simp only [isub, Int.ofNat_eq_natCast]
    rw [min_comm (kb : ℚ)]
    have hD' : (ce.DL : ℝ) = 256 * D := by rw [hD]; push_cast; ring
    unfold classMu
    push_cast [Nat.cast_min]
    rw [hD']
    have hD0 : (D : ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hD'; exact hDLr hD'
    field_simp
    ring
  linear_combination (-1 : ℝ) * hs1 + (-1 : ℝ) * hs2 + ι0 * hc0

theorem lVec_sum (blk : Block) (r s : LRow) (hn : blk.n ≤ 1000) :
    ∑ d, lVec ce blk r d * lVec ce blk s d = (blk.k * ce.DL / ce.Sloc : ℝ) * zint blk.n r.A s.A := by
  have hq : (0 : ℝ) ≤ blk.k * ce.DL / ce.Sloc := by positivity
  have e : ∀ d : Fin 1000, lVec ce blk r d * lVec ce blk s d =
      if (d : ℕ) < blk.n then (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d) else 0 := by
    intro d
    unfold lVec
    split_ifs with h
    · have := Real.mul_self_sqrt hq
      calc √(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint r.A ↑d) * (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint s.A ↑d)) =
          (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * √(↑blk.k * ↑ce.DL / ↑ce.Sloc)) * (↑(fint r.A ↑d) * ↑(fint s.A ↑d)) := by ring
        _ = _ := by rw [this]
    · simp
  simp only [e]
  rw [sum_fin_lt blk.n hn (fun d => (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d)), ← Finset.mul_sum, zint]
  push_cast; rfl

theorem mem_lRows {blk : Block} {r : LRow} (h : r ∈ lRows blk) :
    ∃ g ∈ blk.groups, r.w < g.lo + g.rows.length ∧ r.u = g.u ∧ r.A ∈ g.rows := by
  obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨-, h2, h3, h4⟩ := mem_rowsFrom hr
  exact ⟨g, hg, h2, h3, h4⟩

theorem locB_mem {c : ℕ} {b : Block} (h : b ∈ locB ce c) : b ∈ ce.blocks ∧ b.cls = c ∧ isLoc b = true := by
  unfold locB at h
  rw [List.mem_filter] at h
  simpa using h

theorem H_loc_eq (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ)
    (j : Fin (locB ce c).length) :
    ∑ p, ∑ q, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      lf (fun n => ι c (dp n)) (blockOut ce (locB ce c)[j]) / ce.Sloc := by
  have hmem : (locB ce c)[j] ∈ locB ce c := List.getElem_mem j.2
  set B := (locB ce c)[j] with hB
  obtain ⟨hBb, hBc, hBl⟩ := locB_mem ce hmem
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 B hBb
  obtain ⟨-, -, -, hg⟩ := blockOK_loc ce hbk hBl
  obtain ⟨-, hn2, -, -, -⟩ := hs.loc B hBb hBl
  have hmu : B.mu = c.val + 1 := by rw [hx.mu B hBb hBl, hBc]
  have hSl : 0 < ce.Sloc := hs.dims.2.2.2.2.2.2.2.2.2.2.2
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hrow : ∀ r ∈ lRows B, r.w < 16 ∧ TS r.u ∧ rowOK B.n r.A = true := by
    intro r hr
    obtain ⟨g, hgm, h1, h2, h3⟩ := mem_lRows hr
    obtain ⟨g1, -, g3⟩ := hg g hgm
    exact ⟨by omega, h2 ▸ fun t ht => hs.codes.1 B hBb g (List.mem_append_left _ hgm) t ht, g1 _ h3⟩

  have key : ∀ r ∈ lRows B, ∀ s ∈ lRows B,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        (zint B.n r.A s.A : ℝ) * ((ce.DL : ℝ) * FPoly.expand (ι c) (locE ce c r s)) := by
    intro r hr s hs'
    obtain ⟨h1, h2, -⟩ := hrow r hr
    obtain ⟨h1', h2', -⟩ := hrow s hs'
    rw [locE_expand ce hs c (ι c) r s h1 h1' h2 h2', hmu]
    rfl
  have hsym : ∀ r ∈ B.groups.flatMap rowsG, ∀ s ∈ B.groups.flatMap rowsG,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) s r := by
    intro r hr s hs'
    rw [key r hr s hs', key s hs' r hr, zint_comm, locE_symm]
  obtain ⟨h1, -⟩ := blockOut_loc ce (g := f) hc hs hx hBb hBl
  rw [h1, LGsum_eq_DSum f B.groups hsym]
  have e : ∀ p q : Fin (lRows B).length, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))
        ((lRows B).get p) ((lRows B).get q) := by
    intro p q
    rw [show HW ce c j.succ p q = ∑ d, lVec ce B ((lRows B).get p) d * lVec ce B ((lRows B).get q) d from by
      simp only [HW, Fin.cases_succ]; exact Matrix.of_apply _ _ _]
    rfl
  show ∑ p : Fin (lRows B).length, ∑ q : Fin (lRows B).length, _ = _
  simp only [e]
  rw [fin_DSum (lRows B) (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))]
  rw [DSum_congr (F' := fun r s => (B.k / ce.Sloc : ℝ) * locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu)
    (locSlots ce.Gs) r s) (fun r hr s hs' => by
      rw [lVec_sum ce B r s hn2, key r hr s hs']
      have : (ce.DL : ℝ) ≠ 0 := by have := hs.win.2.1; positivity
      field_simp), DSum_mul]
  show _ = _ / _
  rw [show B.groups.flatMap rowsG = lRows B from rfl]
  ring

theorem monoK_zero : monoK (0 : K24) 0 = 1 := by
  unfold monoK
  rw [show Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : K24), (0 : K24)) = 0 from by ext x; rcases x with i | i <;> simp]
  rfl

theorem mapDomain_inl (K : K24) :
    Finsupp.mapDomain Sum.inl K = Finsupp.sumFinsuppEquivProdFinsupp.symm (K, (0 : K24)) := by
  ext y
  rcases y with i | i
  · rw [Finsupp.mapDomain_apply Sum.inl_injective]; simp
  · rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · simp

theorem holo_CM (x : ℚ) (K : K24) : FPoly.holo (MvPolynomial.C x * monomial K 1) = MvPolynomial.C x * monoK K 0 := by
  unfold FPoly.holo monoK
  rw [map_mul, rename_C, rename_monomial, mapDomain_inl]

theorem expand_C (ι : Sym2 K24 → ℝ) (x : ℚ) : FPoly.expand ι (MvPolynomial.C x) = (x : ℝ) * ι s(0, 0) := by
  rw [← mul_one (MvPolynomial.C x), ← monoK_zero, expand_CM]

theorem expand_holo_q00 (ι : Sym2 K24 → ℝ) : FPoly.expand ι (FPoly.holo (q00 ce)) =
    -ι s(0, 0) + (dy ce.sig : ℝ) * ι s(kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code, 0) +
      ((ce.coords.zip ce.cq).map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
  unfold q00
  have h1 : FPoly.holo (nF := 24) (MvPolynomial.C (-1 : ℚ)) = MvPolynomial.C (-1) := by unfold FPoly.holo; rw [rename_C]
  have hsum : ∀ l : List (Coord × (ℤ × ℕ)), FPoly.expand ι (FPoly.holo ((l.map fun x =>
      MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum)) =
      (l.map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
    intro l
    induction l with
    | nil => simp [FPoly.holo, expand_zero]
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, show FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1 +
        (l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
        FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1) +
          FPoly.holo ((l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from map_add _ _ _,
        expand_add, ih, holo_CM, expand_CM, List.map_cons, List.sum_cons]
  rw [show FPoly.holo (MvPolynomial.C (-1) + MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
      ((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
      FPoly.holo (MvPolynomial.C (-1)) + FPoly.holo (MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1) +
      FPoly.holo (((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from by
        unfold FPoly.holo; rw [map_add, map_add],
    expand_add, expand_add, hsum, h1, expand_C, holo_CM, expand_CM]
  push_cast; ring

def locE0 (c : Fin 3) : FPoly 24 :=
  FPoly.re ((-FPoly.holo (qexpC ce 0 0) - FPoly.conj (FPoly.holo (qexpC ce 0 0)) -
    MvPolynomial.C ((classMu c : ℚ) * cvalC ce 0 * cvalC ce 0)) * 1 * FPoly.conj 1)

theorem locEntry_zero (c : Fin 3) (p q : Fin 1) :
    (toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q = locE0 ce c := rfl

theorem lam_eq (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ p, ∑ q, HW ce c (0 : Fin ((locB ce c).length + 1)) p q *
      FPoly.expand (ι c) ((toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  show ∑ p : Fin 1, ∑ q : Fin 1, _ = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rw [show HW ce c 0 (0 : Fin 1) (0 : Fin 1) = (dy (lget (0, 0) ce.lam c) : ℝ) / 2 from by
    simp only [HW, Fin.cases_zero]; exact Matrix.of_apply _ _ _, locEntry_zero]
  congr 1
  unfold locE0
  rw [show qexpC ce 0 0 = q00 ce from by unfold qexpC; rw [if_pos ⟨rfl, rfl⟩],
    show cvalC ce 0 = 1 from by rw [cvalC, Fin.cases_zero],
    show FPoly.conj (1 : FPoly 24) = 1 from map_one _, mul_one, mul_one, mul_one, mul_one, expand_re, expand_sub',
    expand_sub', expand_neg', expand_conj, expand_C]
  unfold classMu
  push_cast; ring

def kOfT (c : ℕ) (k : ℤ × ℤ × ℤ) : ℤ := if c = 0 then k.1 else if c = 1 then k.2.1 else k.2.2

theorem cpRow_sum (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ))
    (os : List (ℤ × ℕ)) (tail : List CPE), os.length = ys.length → ks.length = ys.length →
    ((cpRow x ks ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      ((ys.zip ks).map fun p => (kOfT c p.2 : ℝ) * F (pc x.code p.1.code)).sum +
        (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], ks, os, tail, _, _ => by
    show (tail.map fun e => (kOf c e : ℝ) * F e.code).sum = _
    simp
  | y :: ys, [], _, _, _, h2 => by simp at h2
  | y :: ys, _ :: _, [], _, h1, _ => by simp at h1
  | y :: ys, k :: ks, o :: os, tail, h1, h2 => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_sum x F c ys ks os tail (by simpa using h1) (by simpa using h2),
      List.zip_cons_cons, List.map_cons, List.sum_cons]
    simp only [kOf, kOfT]
    ring

theorem cpRow_zero (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (os : List (ℤ × ℕ)) (tail : List CPE),
    ((cpRow x [] ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], os, tail => rfl
  | y :: ys, [], tail => rfl
  | y :: ys, o :: os, tail => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_zero x F c ys os tail]
    simp [kOf]

theorem cpList_zero (F : ℕ → ℝ) (c : ℕ) : ∀ ds : List Coord,
    ((cpList ds []).map fun e => (kOf c e : ℝ) * F e.code).sum = 0
  | [] => rfl
  | x :: ys => by
    rw [show cpList (x :: ys) [] = cpRow x [] (x :: ys) x.orow (cpList ys []) from rfl, cpRow_zero, cpList_zero F c ys]

theorem corrRow_eq (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig : ℤ × ℕ) : ∀ (cq : List (ℤ × ℕ)) (b0 : ℕ),
    (List.rec (motive := fun _ => Nat → List (Int × Int × Int)) (fun _ => [])
      (fun cb _ ih b => (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
        corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) :: ih (Nat.add b 1)) cq) b0 =
      (cq.zipIdx b0).map fun p => (corr T (lam.getD 0 (0, 0)) 0 p.2 bq sig p.1,
        corr T (lam.getD 1 (0, 0)) 1 p.2 bq sig p.1, corr T (lam.getD 2 (0, 0)) 2 p.2 bq sig p.1)
  | [], _ => rfl
  | cb :: cq, b0 => by
    rw [List.zipIdx_cons, List.map_cons, ← corrRow_eq T lam bq sig cq (b0 + 1)]

theorem zip_zipIdx_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℕ → ℝ) : ∀ (ys : List α) (cs : List β) (k : ℕ),
    ys.length = cs.length →
    ((ys.zip (cs.zipIdx k)).map fun p => H p.1 p.2.1 p.2.2).sum =
      ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc) (k + b)
  | [], _, _, _ => by simp
  | y :: ys, [], _, h => by simp at h
  | y :: ys, c :: cs, k, h => by
    rw [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_zipIdx_sum dy' dc H ys cs (k + 1) (by simpa using h), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega

theorem zip_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℝ) : ∀ (ys : List α) (cs : List β),
    ys.length = cs.length →
    ((ys.zip cs).map fun p => H p.1 p.2).sum = ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc)
  | [], _, _ => by simp
  | y :: ys, [], h => by simp at h
  | y :: ys, c :: cs, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum dy' dc H ys cs (by simpa using h),
      List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl

theorem cond_beq {α : Type*} (x y : ℕ) (a b : α) : cond (Nat.beq x y) a b = if x = y then a else b := by
  by_cases h : x = y
  · rw [show Nat.beq x y = true from Nat.beq_eq.mpr h, cond_true, if_pos h]
  · rw [show Nat.beq x y = false from by
      rcases h' : Nat.beq x y with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h, cond_false, if_neg h]

theorem div_pow_cast {T e : ℕ} (h : T % 2 ^ e = 0) :
    ((Nat.div T (Nat.shiftLeft 1 e) : ℕ) : ℝ) = (T : ℝ) / 2 ^ e := by
  rw [shiftLeft_one, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]
  push_cast; ring

theorem classA_val (c : Fin 3) : classA c = if (c : ℕ) = 0 then 1 else if (c : ℕ) = 1 then 1 / 2 else 0 := by
  fin_cases c <;> simp [classA]

theorem corr_val (T : ℕ) (lam sig cb : ℤ × ℕ) (c : Fin 3) (b bq : ℕ) (h2 : T % 2 = 0)
    (h1 : T % 2 ^ (lam.2 + 1) = 0) (hs : T % 2 ^ (lam.2 + sig.2) = 0) (hb : T % 2 ^ (lam.2 + cb.2) = 0) :
    (corr T lam c b bq sig cb : ℝ) = T * ((if b = 0 then classA c - (dy lam : ℝ) * (1 - c) / 2 else 0) +
      (if b = bq then (dy lam : ℝ) * dy sig else 0) + (dy lam : ℝ) * dy cb) := by
  unfold corr
  generalize hq1 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 1)) = q1
  generalize hq2 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 sig.2)) = q2
  generalize hq3 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 cb.2)) = q3
  generalize hq4 : Nat.div T 2 = q4
  have e1 : (q1 : ℝ) = T / 2 ^ (lam.2 + 1) := by rw [← hq1]; exact div_pow_cast h1
  have e2 : (q2 : ℝ) = T / 2 ^ (lam.2 + sig.2) := by rw [← hq2]; exact div_pow_cast hs
  have e3 : (q3 : ℝ) = T / 2 ^ (lam.2 + cb.2) := by rw [← hq3]; exact div_pow_cast hb
  have e4 : (q4 : ℝ) = T / 2 := by
    rw [← hq4, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h2) (by norm_num)]; push_cast; ring
  simp only [isub, iadd, imul, cond_beq, Int.subNatNat_eq_coe, Int.ofNat_eq_natCast]
  rw [classA_val]
  unfold dy
  split_ifs <;> push_cast <;> simp only [e1, e2, e3, e4] <;> field_simp <;> ring

theorem check_T_pos (hc : check ce = true) : 0 < Tsc ce := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.ble_eq.mp h.1.1.1.1.1.1.1.1.2
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  rw [show Nat.shiftLeft ce.S KB = Tsc ce from rfl, hT] at h1
  simp [ndiv, Nat.mul_eq] at h1

theorem coords_cons (hs : StructOK ce) : ∃ x0 ys, ce.coords = x0 :: ys ∧ x0.code = 0 := by
  obtain ⟨hne, -, hm, -, hn0, -⟩ := hs.z0
  have hb0 : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    rcases h : ce.blocks with _ | ⟨b, bs⟩
    · exact absurd h hne
    · simp
  have h1 := (hs.mom _ hb0 hm).1
  rw [hn0] at h1
  rcases h : ce.coords with _ | ⟨x0, ys⟩
  · rw [h] at h1; simp at h1
  · refine ⟨x0, ys, rfl, ?_⟩
    have := hs.first
    rw [h] at this
    exact this

theorem kOfT_corr (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig cb : ℤ × ℕ) (b : ℕ) (c : Fin 3) :
    kOfT c (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
      corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) = corr T (lam.getD c (0, 0)) c b bq sig cb := by
  fin_cases c <;> rfl

theorem corr_part (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce =
      classA c * ι c s(0, 0) - (dy (lget (0, 0) ce.lam c) : ℝ) / 2 *
        (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) - ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  obtain ⟨-, -, -, hcorr, hcq, hlam⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  obtain ⟨x0, ys, hco, hx0⟩ := coords_cons ce hs
  have horow : x0.orow.length = (x0 :: ys).length := by
    have := hs.orow; rw [hco] at this
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1, List.length_cons]
  set F : ℕ → ℝ := fun n => ι c (dp n)
  have hks : (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) = (ce.cq.zipIdx 0).map fun p =>
      (corr (Tsc ce) (ce.lam.getD 0 (0, 0)) 0 p.2 ce.bq ce.sig p.1, corr (Tsc ce) (ce.lam.getD 1 (0, 0)) 1 p.2 ce.bq ce.sig p.1,
        corr (Tsc ce) (ce.lam.getD 2 (0, 0)) 2 p.2 ce.bq ce.sig p.1) := corrRow_eq _ _ _ _ ce.cq 0
  have hcq' : ce.cq.length = (x0 :: ys).length := by rw [hcq, hco]
  rw [show cpsC ce = cpRow x0 (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) (x0 :: ys) x0.orow (cpList ys []) from by
      unfold cpsC; rw [hco]; rfl,
    cpRow_sum x0 F c (x0 :: ys) _ x0.orow _ horow (by rw [hks, List.length_map, List.length_zipIdx, hcq']),
    cpList_zero F c ys, add_zero, hks, List.zip_map_right, List.map_map]

  have hl : ce.lam.getD c (0, 0) ∈ ce.lam := by
    rw [List.getD_eq_getElem _ _ (by rw [hlam]; exact c.2)]; exact List.getElem_mem _
  unfold corrOK at hcorr
  simp only [Bool.and_eq_true, List.all_eq_true] at hcorr
  obtain ⟨h2, hall⟩ := hcorr
  obtain ⟨⟨h1, hsg⟩, hcb⟩ := hall _ hl
  have h2' : Tsc ce % 2 = 0 := Nat.beq_eq.mp h2
  have h1' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + 1) = 0 := by
    have := Nat.beq_eq.mp h1; rwa [shiftLeft_one] at this
  have hsg' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + ce.sig.2) = 0 := by
    have := Nat.beq_eq.mp hsg; rwa [shiftLeft_one] at this
  have hcb' : ∀ b < (x0 :: ys).length, Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + (ce.cq.getD b (0, 0)).2) = 0 := by
    intro b hb
    have hm : ce.cq.getD b (0, 0) ∈ ce.cq := by
      rw [List.getD_eq_getElem _ _ (by rw [hcq']; exact hb)]; exact List.getElem_mem _
    have := Nat.beq_eq.mp (hcb _ hm); rwa [shiftLeft_one] at this

  rw [List.map_congr_left (g := fun p => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c p.2.2 ce.bq ce.sig p.2.1 : ℝ) *
      F (pc x0.code p.1.code)) (fun p _ => by simp only [Function.comp, Prod.map, id, kOfT_corr]),
    zip_zipIdx_sum ⟨0, 1, 0, []⟩ (0, 0) (fun y cb b => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c b ce.bq ce.sig cb : ℝ) *
      F (pc x0.code y.code)) (x0 :: ys) ce.cq 0 hcq'.symm, Finset.sum_div]
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set N := (x0 :: ys).length with hN
  have hbqN : ce.bq < N := by rw [hN, ← hco]; exact hx.bq
  have hF : ∀ b, F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) =
      ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) := by
    intro b
    have hP : ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code < PM := by
      rcases Nat.lt_or_ge b N with h | h
      · rw [List.getD_eq_getElem _ _ h]
        exact (hs.codes.2.1 _ (by rw [hco]; exact List.getElem_mem h)).lt_PM
      · rw [List.getD_eq_default _ _ h]; exact (small_zero dB).lt_PM
    simp only [F]
    rw [hx0, dp_pc (small_zero dB).lt_PM hP, kd_zero]
  have hsum : ∀ b ∈ range N, (corr (Tsc ce) (ce.lam.getD c (0, 0)) c (0 + b) ce.bq ce.sig (ce.cq.getD b (0, 0)) : ℝ) *
      F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) / Tsc ce =
      (if b = 0 then classA c - (dy (ce.lam.getD c (0, 0)) : ℝ) * (1 - c) / 2 else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (if b = ce.bq then (dy (ce.lam.getD c (0, 0)) : ℝ) * dy ce.sig else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (dy (ce.lam.getD c (0, 0)) : ℝ) * (dy (ce.cq.getD b (0, 0)) * ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code)) := by
    intro b hb
    rw [zero_add, corr_val _ _ _ _ c b ce.bq h2' h1' hsg' (hcb' b (mem_range.mp hb)), hF]
    field_simp
  rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, if_pos (show 0 < N by simp [hN]), if_pos hbqN]
  rw [← Finset.mul_sum]
  rw [expand_holo_q00, hco, zip_sum ⟨0, 1, 0, []⟩ (0, 0) (fun x y => (dy y : ℝ) * ι c s(kd x.code, 0)) (x0 :: ys) ce.cq
    hcq'.symm, lget_eq_getD, lget_eq_getD]
  simp only [List.getD_cons_zero, hx0, kd_zero]
  rw [Sym2.eq_swap (a := kd ((x0 :: ys).getD ce.bq ⟨0, 1, 0, []⟩).code)]
  simp only [Sym2.eq_swap (b := (0 : K24))]
  rw [← hN]
  ring

theorem codes_X (c : Fin 3) : ∀ x ∈ Xc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))

theorem codes_Y (c : Fin 3) : ∀ x ∈ Yc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
    | exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
    | exact Or.inl (Or.inr ⟨x, hx, rfl⟩)

theorem codes_cps : ∀ e ∈ cpsC ce, e.code ∈ codesC ce := by
  intro e he
  unfold codesC
  rw [List.mem_toFinset, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem div_cast_of_mod {T S : ℕ} (h : T % S = 0) : ((Nat.div T S : ℕ) : ℝ) = (T : ℝ) / S := by
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · subst h0; simp [ndiv]
  · rw [ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]

theorem Tsc_mod {S' : ℕ} (h : ce.S % S' = 0) : Tsc ce % S' = 0 := by
  unfold Tsc
  rw [show Nat.shiftLeft ce.S KB = ce.S * 2 ^ KB from shl_eq _ _]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _)

theorem Vsum (hc : check ce = true) (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce -
        lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom - lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  obtain ⟨-, hSm, hSl, -⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have e : ∀ n, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) = (corrAt ce c n : ℝ) * ι c (dp n) / Tsc ce -
      ((cmS ce : ℝ) / Tsc ce) * ((valAt (Xc ce c) n : ℝ) * ι c (dp n)) -
      ((clS ce : ℝ) / Tsc ce) * ((valAt (Yc ce c) n : ℝ) * ι c (dp n)) := by
    intro n; unfold Vc; push_cast; ring
  simp only [e, sum_sub_distrib, ← sum_div, ← mul_sum]
  rw [corrAt_sum ce _ c _ (codes_cps ce), valAt_sum _ _ _ (codes_X ce c), valAt_sum _ _ _ (codes_Y ce c)]
  have hSm0 : (ce.Smom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hSl0 : (ce.Sloc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.2.ne'
  have h1 : (cmS ce : ℝ) / Tsc ce = 1 / ce.Smom := by
    unfold cmS; rw [div_cast_of_mod (Tsc_mod ce hSm)]
    field_simp
  have h2 : (clS ce : ℝ) / Tsc ce = 1 / ce.Sloc := by
    unfold clS; rw [div_cast_of_mod (Tsc_mod ce hSl)]
    field_simp
  rw [h1, h2]
  ring

theorem blocks_cons (hs : StructOK ce) : ce.blocks = ce.blocks.headD dfltBlock :: ce.blocks.tail := by
  obtain ⟨hne, -⟩ := hs.z0
  rcases h : ce.blocks with _ | ⟨b, bs⟩
  · exact absurd h hne
  · rfl

theorem mom_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) := by
  obtain ⟨-, h0c, h0m, -⟩ := hs.z0
  have hf : ∀ b ∈ ce.blocks.filter (selB c false), lf (fun n => ι c (dp n)) (blockOut ce b) =
      TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow) := by
    intro b hb
    rw [List.mem_filter] at hb
    exact (blockOut_mom ce (g := fun n => ι c (dp n)) hc hs hb.1 ((selB_false c b).mp hb.2).2).1
  rw [Zu_eq ce bd hs c ι]
  unfold Xc
  rw [lf_classList ce hc hs hx, List.map_congr_left hf, blocks_cons ce hs, List.filter_cons, List.tail_cons]
  by_cases h : (c : ℕ) = 0
  · rw [if_pos ((selB_false _ _).mpr ⟨h0c.trans h.symm, h0m⟩), if_pos h, List.map_cons, List.sum_cons]
    simp only [List.headD_cons]
    ring
  · rw [if_neg (fun h' => h (((selB_false _ _).mp h').1.symm.trans h0c)), if_neg h]
    ring

theorem locB_eq (c : ℕ) : locB ce c = ce.blocks.filter (selB c true) := by
  unfold locB
  refine List.filter_congr fun b _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, selB_true]

theorem loc_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ b, ∑ p, ∑ q, HW ce c b p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  show ∑ b : Fin ((locB ce c).length + 1), _ = _
  rw [Fin.sum_univ_succ, lam_eq ce bd c ι]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => H_loc_eq ce bd hc hs hx c ι j]
  have := Fin.sum_univ_fun_getElem (locB ce c) (fun B => lf (fun n => ι c (dp n)) (blockOut ce B) / ce.Sloc)
  refine this.trans ?_
  unfold Yc
  rw [lf_classList ce hc hs hx, ← locB_eq]
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]

theorem blockSum_eq_of (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  have hV := fun c => Vsum ce hc hs c ι
  have hC := fun c => corr_part ce hc hs hx c ι
  have hM : ∀ c : Fin 3, lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i : Fin ((toProgramme bd ce).nu c), ∑ l : Fin ((toProgramme bd ce).nu c),
        ZuW ce c i l * FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).uEntry c i l) :=
    fun c => mom_class ce bd hc hs hx c ι
  have hH : ∀ c : Fin 3, ∑ b : Fin ((toProgramme bd ce).nlb c), ∑ p : Fin ((toProgramme bd ce).nl c b),
      ∑ q : Fin ((toProgramme bd ce).nl c b), HW ce c b p q *
        FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc :=
    fun c => loc_class ce bd hc hs hx c ι
  have hZ : ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := Z0_eq ce bd hs ι
  have hZM : (∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * (toProgramme bd ce).Mtap a b) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, Z0W ce a b * (toProgramme bd ce).Mtap a b := rfl
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)] at hM0
  rw [if_neg (show ((1 : Fin 3) : ℕ) ≠ 0 by decide)] at hM1
  rw [if_neg (show ((2 : Fin 3) : ℕ) ≠ 0 by decide)] at hM2
  have hO : (toProgramme bd ce).objective ι = ∑ c : Fin 3, classA c * ι c s((0 : K24), 0) := rfl
  rw [hO]
  unfold Programme.blockSum
  simp only [hV, mul_sub, sum_sub_distrib, Fin.sum_univ_three]
  erw [hZ]
  linear_combination -(hC 0 + hC 1 + hC 2) + (hM0 + hM1 + hM2) - (hH 0 + hH 1 + hH 2) + hZM

end Distinct67.WPF.LB
end
end Src_Distinct67_WPF_SoundBlock

section Src_Distinct67_WPF_SoundMain

open MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

variable (ce : Cert) (bd : Base)

theorem blockSum_eq (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  exact LB.blockSum_eq_of ce bd hc hs ⟨hs.locK, hs.mu, hs.bq, hs.tot⟩ ι

theorem verified_of_check (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce)
    (hf : finalOK ce = true) :
    (toProgramme bd ce).Verified (85669 / 100000) := by
  refine ⟨Z0W ce, ZuW ce, HW ce, betaW ce bd, sW ce, kapW ce, BW ce, Z0W_psd ce, ZuW_psd ce,
    HW_psd ce hs, fun ι => ?_, bounds_ok ce bd hc hs hm, ?_⟩
  · rw [blockSum_eq ce bd hc hs ι, coef_split ce bd hc hs ι, betaW]
    have e : ∀ a b : Fin (toProgramme bd ce).N, (if a ≤ b then sW ce a b * ((∑ c : Fin 3,
        ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)) - (toProgramme bd ce).Oval a b) else 0) =
        (if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0)
          - (if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0) := by
      intro a b; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    abel
  · exact_mod_cast final_ineq ce bd hc hs hm hf

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundMain

section Src_Distinct67_WPF_Base16Data

namespace Distinct67.WPF.B16

def FCd : List (List (ℤ × ℕ)) :=
  [[(3404401319607283, 53), (3404401319607283, 50), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(1688849860263933, 102), ((-9007199254740973 : ℤ), 50), (1688849860263933, 46), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6268010887940037, 56), (1488652585885755, 49), ((-6581411432337017 : ℤ), 50), (0, 0), (0, 0), (2056691072605327, 46), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 0), (16, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (8, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (8, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (16, 0), ((-32 : ℤ), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-16 : ℤ), 0), ((-14 : ℤ), 0), ((-12 : ℤ), 0), ((-10 : ℤ), 0), ((-8 : ℤ), 0), ((-6 : ℤ), 0), ((-4 : ℤ), 0), (4, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (4, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (4, 0), (2, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (4, 0), (2, 0), (0, 0)]]

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Data

section Src_Distinct67_WPF_Base16Window

open MeasureTheory Filter Complex Set
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPF.B16

def legendre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * ((Nat.factorial (2 * n - 2 * k) : ℝ) /
    (2 ^ n * Nat.factorial k * Nat.factorial (n - k) * Nat.factorial (n - 2 * k))) * x ^ (n - 2 * k)

def xuLeg (z : ℝ) : ℝ := 1 - 4639 / 25000 * legendre 2 (2 * z) + 6847 / 100000 * legendre 4 (2 * z)
  - 2811 / 100000 * legendre 6 (2 * z) + 1861 / 100000 * legendre 8 (2 * z) - 67 / 5000 * legendre 10 (2 * z)
  + 13 / 1250 * legendre 12 (2 * z)

def xuPoly (z : ℝ) : ℝ := 2913211 / 2560000 - 8109651 / 1600000 * z ^ 2 + 1830353 / 20000 * z ^ 4
  - 5516049 / 5000 * z ^ 6 + 71095167 / 10000 * z ^ 8 - 28313857 / 1250 * z ^ 10 + 17577014 / 625 * z ^ 12

theorem xuLeg_eq (z : ℝ) : xuLeg z = xuPoly z := by
  simp only [xuLeg, xuPoly, legendre, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem xuLeg_eq' : xuLeg = xuPoly := funext xuLeg_eq

def g0R : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 2) (1 / 2)) xuLeg

def g0 (z : ℝ) : ℂ := (g0R z : ℂ)

theorem g0_supp (z : ℝ) (hz : g0 z ≠ 0) : |z| ≤ 1 / 2 := by
  unfold g0 g0R at hz
  by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · rw [Set.indicator_of_notMem h] at hz; simp at hz

theorem xuPoly_continuous : Continuous xuPoly := by unfold xuPoly; fun_prop

theorem g0R_meas : Measurable g0R := by
  unfold g0R; rw [xuLeg_eq']; exact xuPoly_continuous.measurable.indicator measurableSet_Icc

theorem g0_meas : Measurable g0 := Complex.measurable_ofReal.comp g0R_meas

def clampH (z : ℝ) : ℝ := max (-1 / 2) (min z (1 / 2))

theorem clampH_bv : BoundedVariationOn clampH Set.univ := by
  refine MonotoneOn.boundedVariationOn (C := (1 / 2 : ℝ)) (fun a _ b _ hab => ?_) fun x _ => ?_
  · exact max_le_max le_rfl (min_le_min hab le_rfl)
  · unfold clampH
    rw [abs_le]; constructor
    · have := le_max_left (-1 / 2 : ℝ) (min x (1 / 2)); linarith
    · exact max_le (by norm_num) (min_le_right _ _)

theorem bv_const (c : ℝ) : BoundedVariationOn (fun _ : ℝ => c) Set.univ := by
  unfold BoundedVariationOn
  rw [eVariationOn.constant_on]
  · exact ENNReal.zero_ne_top
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩; rfl

theorem bv_add_const {f : ℝ → ℝ} (hf : BoundedVariationOn f Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + f x) Set.univ :=
  (IsometryEquiv.addLeft c).isometry.lipschitz.comp_boundedVariationOn hf

theorem bv_horner {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + clampH x * clampH x * h x) Set.univ := by
  have := (clampH_bv.mul clampH_bv).mul hh
  exact bv_add_const this c

theorem xuPoly_clamp_bv : BoundedVariationOn (fun x => xuPoly (clampH x)) Set.univ := by
  have h := bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_const (17577014 / 625))
    (-28313857 / 1250)) (71095167 / 10000)) (-5516049 / 5000)) (1830353 / 20000)) (-8109651 / 1600000))
    (2913211 / 2560000)
  convert h using 1
  funext x
  simp only [xuPoly]
  ring

theorem g0R_bv : BoundedVariationOn g0R Set.univ := by
  have h := ((WPA.bv_indicator_Ici (-1 / 2)).mul (WPA.bv_indicator_Iic (1 / 2))).mul xuPoly_clamp_bv
  convert h using 1
  funext x
  simp only [Pi.mul_apply, g0R, xuLeg_eq']
  by_cases h1 : -1 / 2 ≤ x <;> by_cases h2 : x ≤ 1 / 2
  · have hc : clampH x = x := by
      unfold clampH; rw [min_eq_left h2, max_eq_right h1]
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) from ⟨h1, h2⟩),
      Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith)), hc]
    simp
  · rw [Set.indicator_of_notMem (fun h => h2 h.2),
      Set.indicator_of_notMem (show -x ∉ Set.Ici (-(1 / 2) : ℝ) from fun h => h2 (by
        have := Set.mem_Ici.mp h; linarith))]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp

theorem g0_bv : BoundedVariationOn g0 Set.univ :=
  Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn g0R_bv

def g0Window : Window := ⟨g0, g0_supp, g0_bv, g0_meas⟩

theorem integral_poly (c : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    ∫ z in a..b, ∑ k ∈ Finset.range n, c k * z ^ k =
      ∑ k ∈ Finset.range n, c k * ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun k z => c k * z ^ k) fun k _ =>
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]

def cX : ℕ → ℝ
  | 0 => 2913211 / 2560000 | 2 => -8109651 / 1600000 | 4 => 1830353 / 20000 | 6 => -5516049 / 5000
  | 8 => 71095167 / 10000 | 10 => -28313857 / 1250 | 12 => 17577014 / 625 | _ => 0

def cX2 : ℕ → ℝ
  | 0 => 8486798330521 / 6553600000000 | 2 => -23625124499361 / 2048000000000
  | 4 => 598986888690101 / 2560000000000 | 6 => -110034121190301 / 32000000000
  | 8 => 2287338566116009 / 64000000000 | 10 => -651097221032093 / 2000000000
  | 12 => 5623973643508799 / 2000000000 | 14 => -5029403034963307 / 250000000
  | 16 => 10567056938564737 / 100000000 | 18 => -2400801073819863 / 6250000
  | 20 => 713247435531059 / 781250 | 22 => -497673060882998 / 390625
  | 24 => 308951421156196 / 390625 | _ => 0

theorem xuPoly_eq_sum (z : ℝ) : xuPoly z = ∑ k ∈ Finset.range 13, cX k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX, xuPoly]
  ring

theorem xuPoly_sq_eq_sum (z : ℝ) : xuPoly z * xuPoly z = ∑ k ∈ Finset.range 25, cX2 k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2, xuPoly]
  ring

theorem integral_xuPoly : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z = 1 := by
  simp_rw [xuPoly_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX]
  norm_num

theorem integral_xuPoly_sq : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z * xuPoly z =
    701372126819953 / 696150000000000 := by
  simp_rw [xuPoly_sq_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2]
  norm_num

theorem integral_indicator_half (f : ℝ → ℝ) :
    ∫ z, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) f z = ∫ z in (-1 / 2 : ℝ)..(1 / 2), f z := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]

theorem integral_g0 : ∫ z, g0 z = 1 := by
  unfold g0
  rw [integral_complex_ofReal]
  unfold g0R
  rw [integral_indicator_half, xuLeg_eq', integral_xuPoly]
  simp

theorem integral_g0_sq : ∫ z, g0 z * star (g0 z) = ((701372126819953 / 696150000000000 : ℝ) : ℂ) := by
  have e : (fun z => g0 z * star (g0 z)) =
      fun z => ((Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun z => xuPoly z * xuPoly z) z : ℝ) : ℂ) := by
    funext z
    unfold g0 g0R
    rw [xuLeg_eq']
    by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [e, integral_complex_ofReal, integral_indicator_half, integral_xuPoly_sq]

def wd (a : Fin 16) : ℝ := if (a : ℕ) = 0 then 1 else (a : ℝ) / 16

theorem wd_le (a : Fin 16) : wd a ≤ 1 := by
  unfold wd
  split_ifs
  · exact le_rfl
  · have : (a : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    linarith

theorem wd_nonneg (a : Fin 16) : 0 ≤ wd a := by
  unfold wd; split_ifs <;> positivity

def W16 : Fin 17 → Window := Fin.cases g0Window fun a => stepWindow (wd a) (wd_le a)

@[simp] theorem W16_zero : W16 0 = g0Window := rfl

@[simp] theorem W16_succ (a : Fin 16) : W16 a.succ = stepWindow (wd a) (wd_le a) := rfl

theorem integral_stepG {w : ℝ} (hw : 0 ≤ w) : ∫ z, stepG w z = (w : ℂ) := by
  unfold stepG
  rw [show (1 : ℝ → ℂ) = fun _ => (1 : ℂ) from rfl, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc, Complex.real_smul, mul_one]
  congr 1
  rw [max_eq_left (by linarith)]
  ring

theorem phiW16_real (u : ℝ) : (phiW W16 1 0 0 u).im = 0 := by
  unfold phiW
  have e : (fun z => (W16 0).g z * star ((W16 0).g (z - u / 1))) =
      fun z => ((g0R z * g0R (z - u / 1) : ℝ) : ℂ) := by
    funext z
    simp [g0Window, g0]
  rw [e, integral_complex_ofReal]
  simp

def qLetter : Letter := Letter.J (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) 1

theorem qLetter_regular : qLetter.Regular := by
  have e : (fun u : ℝ => if 0 < u then (phiW W16 1 0 0 u).re else 0) =
      fun u => if 0 < u ∧ u ≤ 1 then (phiW W16 1 0 0 u).re else 0 := by
    funext u
    by_cases h0 : 0 < u
    · by_cases h1 : u ≤ 1
      · rw [if_pos h0, if_pos ⟨h0, h1⟩]
      · rw [if_pos h0, if_neg (fun h => h1 h.2),
          phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos h0]; exact not_le.mp h1)]
        simp
    · rw [if_neg h0, if_neg (fun h => h0 h.1)]
  refine ⟨one_pos, le_rfl, ?_, fun x hx => ?_⟩
  · rw [e]
    exact WPA.fnRegular_interval le_rfl (Complex.continuous_re.comp (phiW_continuous W16 one_pos 0 0))
  · rw [e] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2⟩
    · exact absurd rfl hx

end Distinct67.WPF.B16
end
end Src_Distinct67_WPF_Base16Window

section Src_Distinct67_WPF_Base16Defs

open MvPolynomial

noncomputable section

namespace Distinct67.WPF.B16

def xuLetters : List Letter := [letterY, letterX, letterP, letterK, letterS, letterT, letterV, letterA]

def hm (k : ℕ) : ℕ := if k < 7 then k else k + 1

def L16 (i : Fin 24) : Letter :=
  if (i : ℕ) < 8 then xuLetters.getD i letterY else if (i : ℕ) < 23 then hatLetter 16 (hm (i - 8)) else qLetter

def lenQ (i : ℕ) : ℚ := if i < 8 then 1 / 2 else if i < 23 then ((hm (i - 8) : ℚ) + 1) / 16 else 1

theorem L16_len (i : Fin 24) : (L16 i).len = (lenQ i : ℝ) := by
  fin_cases i <;>
    simp [L16, lenQ, xuLetters, hm, Letter.len, letterY, letterX, letterP, letterK, letterS, letterT, letterV,
      letterA, hatLetter, qLetter]

theorem L16_regular (i : Fin 24) : (L16 i).Regular := by
  obtain ⟨hY, hX, hP, hK, hS, hV, hT, hA, hh⟩ := config_letters_regular 16 (by norm_num)
  have hh' : ∀ k : ℕ, k < 15 → (hatLetter 16 (hm k)).Regular := fun k hk => hh _ (by unfold hm; split_ifs <;> omega)
  fin_cases i <;> simp only [L16, xuLetters] <;> norm_num
  all_goals first
    | assumption
    | exact qLetter_regular
    | exact hh' _ (by norm_num)

def dyN (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / ((2 ^ x.2 : ℕ) : ℚ)

def fcl (g k : ℕ) : ℚ := if g < 23 then dyN (lget (0, 0) (lget [] FCd g) k) else 0

def linPoly (f : ℕ → ℚ) : MvPolynomial (Fin 24) ℚ := C (f 0) + ∑ i : Fin 24, C (f (i + 1)) * X i

def fac0 (i : Fin 24) : MvPolynomial (Fin 24) ℚ := if (i : ℕ) = 23 then X i else linPoly (fcl i)

def keyPolyQ (K : K24) : MvPolynomial (Fin 24) ℚ := K.prod fun i k => fac0 i ^ k

def aQ : ℚ := 690927873180047 / 1392300000000000

def qtil (ce : Cert) : MvPolynomial (Fin 24) ℚ :=
  C (1 / dy ce.sig) * (X 23 + C aQ - ((ce.coords.zip ce.cq).map fun x => C (dy x.2) * keyPolyQ (kd x.1.code)).sum)

def factor16 (ce : Cert) (i : Fin 24) : MvPolynomial (Fin 24) ℚ := if (i : ℕ) = 23 then qtil ce else fac0 i

def baseOf (ce : Cert) : Base := ⟨24, L16, factor16 ce, W16⟩

def base16 : Base := baseOf D.cert

def evalLin (f : ℕ → ℚ) (e : Fin 24 → ℂ) : ℂ := (f 0 : ℂ) + ∑ i : Fin 24, (f (i + 1) : ℂ) * e i

theorem evalLin_congr {f g : ℕ → ℚ} (h : ∀ i < 25, f i = g i) (e : Fin 24 → ℂ) : evalLin f e = evalLin g e := by
  unfold evalLin
  rw [h 0 (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (i + 1) (by omega)]

theorem evalLin_add (f g : ℕ → ℚ) (e : Fin 24 → ℂ) :
    evalLin (fun i => f i + g i) e = evalLin f e + evalLin g e := by
  unfold evalLin
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem evalLin_mul (c : ℚ) (f : ℕ → ℚ) (e : Fin 24 → ℂ) :
    evalLin (fun i => c * f i) e = c * evalLin f e := by
  unfold evalLin
  push_cast
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem evalLin_const (c : ℚ) (e : Fin 24 → ℂ) : evalLin (fun i => if i = 0 then c else 0) e = c := by
  unfold evalLin
  simp

theorem evalLin_list {α : Type*} (l : List α) (F : α → ℕ → ℚ) (e : Fin 24 → ℂ) :
    evalLin (fun i => (l.map fun y => F y i).sum) e = (l.map fun y => evalLin (F y) e).sum := by
  induction l with
  | nil => simp [evalLin]
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [evalLin_add, ih]

theorem lpEval_linPoly (L : Fin 24 → Letter) (ψ T : ℝ) (s : ℂ) (f : ℕ → ℚ) :
    lpEval L ψ T s ((linPoly f).map (algebraMap ℚ ℝ)) = evalLin f fun i => (L i).eval ψ T s := by
  unfold linPoly evalLin lpEval
  simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  simp

def phq (A B m : ℕ) : ℚ := max 0 (min (((A : ℚ) - m) / 16) ((B : ℚ) / 16))

def lhsC (A B : ℕ) (i : ℕ) : ℚ :=
  if i = 0 then -(min (A : ℚ) (B : ℚ)) / 32
  else if i = 1 then 8 * phq A B 7
  else if i = 2 then -16 * phq A B 7
  else if 9 ≤ i ∧ i ≤ 15 then phq A B (i - 9) - 8 * phq A B 7 * (1 - 2 * ((i - 9 : ℕ) : ℚ) / 16)
  else if 16 ≤ i ∧ i ≤ 23 then phq A B (i - 8)
  else 0

theorem phq_cast (A B m : ℕ) :
    (((max 0 (min (((A : ℝ) - (m : ℕ)) / (16 : ℕ)) ((B : ℝ) / (16 : ℕ)))) : ℝ) : ℂ) = ((phq A B m : ℚ) : ℂ) := by
  rw [← Complex.ofReal_ratCast]
  congr 1
  unfold phq
  push_cast
  rfl

theorem witness_lin (W : Fin 17 → Window) (j k : Fin 17) {A B : ℕ} (hA : 1 ≤ A) (hA' : A ≤ 16) (hB : 1 ≤ B)
    (hB' : B ≤ 16) (hj : (W j).g = stepG ((A : ℝ) / 16)) (hk : (W k).g = stepG ((B : ℝ) / 16))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s = evalLin (lhsC A B) fun i => (L16 i).eval ψ T s := by
  have hj' : (W j).g = stepG ((A : ℝ) / (16 : ℕ)) := by rw [hj]; norm_num
  have hk' : (W k).g = stepG ((B : ℝ) / (16 : ℕ)) := by rw [hk]; norm_num
  rw [witness_expand (n := 16) (by norm_num) W j k hA hA' hB hB' hj' hk' hψ hψ1 hT s]
  have H := half_relation (n := 16) (by norm_num) (by decide) hψ hψ1 hT s
  simp_rw [phq_cast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, evalLin, Fin.sum_univ_succ, Fin.sum_univ_zero] at H ⊢
  simp [lhsC, L16, xuLetters, hm] at H ⊢
  have hmin : ((min (A : ℚ) (B : ℚ) : ℚ) : ℂ) = ((min (A : ℝ) (B : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast]; push_cast; rfl
  rw [hmin]
  linear_combination (-8 * (phq A B 7 : ℂ)) * H

def rhsC (ce : Cert) (a b : ℕ) (i : ℕ) : ℚ :=
  (if i = 0 then ((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 32 else 0) +
    ((ce.Gs.zipIdx).map fun gi =>
      ((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL * fcl (fac gi.1) i).sum

end Distinct67.WPF.B16
end
end Src_Distinct67_WPF_Base16Defs

section Src_Distinct67_WPF_Base16Tab0

namespace Distinct67.WPF.B16

set_option maxRecDepth 100000

theorem chk_table0 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 0) (lget 0 D.cert.wid b) i = rhsC D.cert 0 b i := by decide +kernel

theorem chk_table1 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 1) (lget 0 D.cert.wid b) i = rhsC D.cert 1 b i := by decide +kernel

theorem chk_table2 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 2) (lget 0 D.cert.wid b) i = rhsC D.cert 2 b i := by decide +kernel

theorem chk_table3 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 3) (lget 0 D.cert.wid b) i = rhsC D.cert 3 b i := by decide +kernel

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Tab0

section Src_Distinct67_WPF_Base16Tab1

namespace Distinct67.WPF.B16

set_option maxRecDepth 100000

theorem chk_table4 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 4) (lget 0 D.cert.wid b) i = rhsC D.cert 4 b i := by decide +kernel

theorem chk_table5 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 5) (lget 0 D.cert.wid b) i = rhsC D.cert 5 b i := by decide +kernel

theorem chk_table6 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 6) (lget 0 D.cert.wid b) i = rhsC D.cert 6 b i := by decide +kernel

theorem chk_table7 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 7) (lget 0 D.cert.wid b) i = rhsC D.cert 7 b i := by decide +kernel

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Tab1

section Src_Distinct67_WPF_Base16Tab2

namespace Distinct67.WPF.B16

set_option maxRecDepth 100000

theorem chk_table8 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 8) (lget 0 D.cert.wid b) i = rhsC D.cert 8 b i := by decide +kernel

theorem chk_table9 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 9) (lget 0 D.cert.wid b) i = rhsC D.cert 9 b i := by decide +kernel

theorem chk_table10 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 10) (lget 0 D.cert.wid b) i = rhsC D.cert 10 b i := by decide +kernel

theorem chk_table11 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 11) (lget 0 D.cert.wid b) i = rhsC D.cert 11 b i := by decide +kernel

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Tab2

section Src_Distinct67_WPF_Base16Tab3

namespace Distinct67.WPF.B16

set_option maxRecDepth 100000

theorem chk_table12 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 12) (lget 0 D.cert.wid b) i = rhsC D.cert 12 b i := by decide +kernel

theorem chk_table13 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 13) (lget 0 D.cert.wid b) i = rhsC D.cert 13 b i := by decide +kernel

theorem chk_table14 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 14) (lget 0 D.cert.wid b) i = rhsC D.cert 14 b i := by decide +kernel

theorem chk_table15 : ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid 15) (lget 0 D.cert.wid b) i = rhsC D.cert 15 b i := by decide +kernel

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Tab3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
