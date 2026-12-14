/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Defs
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_SoundDefs
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
theorem gram_psd {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → κ → ℝ) :
    (Matrix.of fun i j => ∑ k, v i k * v j k).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of v)
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
variable (ce : Cert)
def Tsc : ℕ := Nat.shiftLeft ce.S KB
def cmS : ℕ := Nat.div (Tsc ce) ce.Smom
def clS : ℕ := Nat.div (Tsc ce) ce.Sloc
def outsC : List (List Item) := ce.blocks.map (blockOut ce)
def Xc (c : ℕ) : List Item := classList c false ce.blocks (outsC ce)
def Yc (c : ℕ) : List Item := classList c true ce.blocks (outsC ce)
def valAt (l : List Item) (n : ℕ) : ℤ := ((l.filter fun x => x.1 = n).map iv).sum
def cpsC : List CPE := cpList ce.coords (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq)
def kOf (c : ℕ) (e : CPE) : ℤ := if c = 0 then e.k0 else if c = 1 then e.k1 else e.k2
def corrAt (c n : ℕ) : ℤ := (((cpsC ce).filter fun e => e.code = n).map (kOf c)).sum
def Vc (c n : ℕ) : ℤ := corrAt ce c n - cmS ce * valAt (Xc ce c) n - clS ce * valAt (Yc ce c) n
def codesC : Finset ℕ :=
  (((Xc ce 0 ++ Xc ce 1 ++ Xc ce 2 ++ Yc ce 0 ++ Yc ce 1 ++ Yc ce 2).map Prod.fst) ++ (cpsC ce).map CPE.code).toFinset
def cpCodes : Finset ℕ := ((cpsC ce).map CPE.code).toFinset
def kapN (c n : ℕ) : ℝ := ((Vc ce c n : ℝ) - if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) else 0) / Tsc ce
def cpc (a b : Fin ce.coords.length) : ℕ := pc (ce.coords.get a).code (ce.coords.get b).code
noncomputable def ctC : BT Coord := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
noncomputable def ntC : BT NormE := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
noncomputable def UC : List Ev := mergeEv ((cpsC ce).map evCP) (ce.splits.map (evSplit (ctC ce) (ntC ce)))
def bndE (e : Ev) : ℝ := (e.bnd : ℝ) / 2 ^ EB
variable (bd : Base)
def Z0W : Matrix (Fin ce.coords.length) (Fin ce.coords.length) ℝ :=
  Matrix.of fun a b => ∑ d : Fin ce.coords.length,
    ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) * ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)
def uVec (r : URow) (x : Fin ce.blocks.length × Fin 1000) : ℝ :=
  if (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n then Real.sqrt (r.k / ce.Smom) * fint r.r.2 x.2 else 0
def ZuW (c : Fin 3) : Matrix (Fin (uRows ce c).length) (Fin (uRows ce c).length) ℝ :=
  Matrix.of fun i l => ∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x
def lVec (blk : Block) (r : LRow) (d : Fin 1000) : ℝ :=
  if (d : ℕ) < blk.n then Real.sqrt (blk.k * ce.DL / ce.Sloc) * fint r.A d else 0
def HW (c : Fin 3) : (b : Fin ((locB ce c).length + 1)) → Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ :=
  Fin.cases (motive := fun b => Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ)
    (Matrix.of fun _ _ => dy (lget (0, 0) ce.lam c) / 2)
    fun b => Matrix.of fun p q => ∑ d : Fin 1000,
      lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get p) d * lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get q) d
def sW (a b : Fin ce.coords.length) : ℝ := (Vc ce 2 (cpc ce a b) : ℝ) / Tsc ce
def kapW (c : Fin 3) : Sym2 K24 →₀ ℝ := ∑ n ∈ codesC ce, Finsupp.single (dp n) (kapN ce c n)
open Classical in
def BW (_c : Fin 3) (t : Sym2 K24) : ℝ :=
  if h : ∃ e ∈ UC ce, dp e.code = t ∧ PSmall 45 e.code then bndE (Classical.choose h) else 0
def betaW : ℝ :=
  (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
    ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0
theorem Z0W_psd : (Z0W ce).PosSemidef := gram_psd _
theorem ZuW_psd (c : Fin 3) : (ZuW ce c).PosSemidef := gram_psd (fun i => uVec ce ((uRows ce c).get i))
theorem HW_psd (hs : StructOK ce) (c : Fin 3) (b : Fin ((locB ce c).length + 1)) : (HW ce c b).PosSemidef := by
  refine Fin.cases ?_ (fun b => ?_) b
  · have hl : 0 ≤ dy (lget (0, 0) ce.lam c) / 2 := by
      have h0 : 0 ≤ (lget (0, 0) ce.lam c).1 := by
        have : ∀ (l : List (ℤ × ℕ)) (k : ℕ), (∀ x ∈ l, 0 ≤ x.1) → 0 ≤ (lget (0, 0) l k).1 := by
          intro l
          induction l with
          | nil => intro k _; cases k <;> simp [lget]
          | cons x l ih =>
            intro k hl
            cases k with
            | zero => exact hl x List.mem_cons_self
            | succ k => exact ih k fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact this _ _ hs.lam
      unfold dy; positivity
    have := gram_psd (ι := Fin (nlC ce c 0)) (κ := Fin 1)
      (fun _ _ => Real.sqrt (dy (lget (0, 0) ce.lam c) / 2))
    have hl' : (0 : ℝ) ≤ (dy (lget (0, 0) ce.lam c) : ℝ) / 2 := by exact_mod_cast hl
    have e : HW ce c 0 = Matrix.of fun (i j : Fin (nlC ce c 0)) => ∑ _k : Fin 1,
        Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) * Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) := by
      ext i j
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt hl']
      rfl
    rw [e]; exact this
  · exact gram_psd _
theorem check_coordsOK (hc : check ce = true) : coordsOK ce.QO ce.coords = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2
theorem cpCodes_eq (hs : StructOK ce) : cpCodes ce = (pairCodes ce.coords).toFinset := by
  unfold cpCodes cpsC; rw [cpList_codes _ _ hs.orow]
theorem cpCodes_sub : cpCodes ce ⊆ codesC ce := by
  intro n hn
  unfold cpCodes at hn; unfold codesC
  rw [List.mem_toFinset] at hn ⊢
  exact List.mem_append_right _ hn
theorem coef_split (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)
        else 0) + ∑ c, (kapW ce c).sum fun t k => k * ι c t := by
  have hA : ∀ c : Fin 3, ((kapW ce c).sum fun t k => k * ι c t) =
      ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) := by
    intro c
    unfold kapW
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
  simp only [hA]
  have hB : ∀ c : Fin 3, ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) =
      ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    intro c
    have e : ∀ n, kapN ce c n * ι c (dp n) = (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        (if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) else 0) := by
      intro n; unfold kapN; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (cpCodes_sub ce)]
  simp only [hB, Finset.sum_sub_distrib]
  have hsorted := coordsOK_sorted' (check_coordsOK ce hc)
  have hP : ∀ x ∈ ce.coords, x.code < PM := fun x hx => (hs.codes.2.1 x hx).lt_PM
  have hC : ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, if a ≤ b then
        sW ce a b * ∑ c : Fin 3, ι c s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) else 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [cpCodes_eq ce hs, List.sum_toFinset _ (pairCodes_nodup _ hsorted hP), pairCodes, List.map_map]
    refine (Eq.trans ?_ (pairs_sum (fun x y => (Vc ce 2 (pc x.code y.code) : ℝ) / Tsc ce *
      ∑ c : Fin 3, ι c (dp (pc x.code y.code))) ce.coords)).trans ?_
    · rfl
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a ≤ b
    · rw [if_pos hab, if_pos hab, dp_pc (hP _ (List.get_mem _ _)) (hP _ (List.get_mem _ _))]
      rfl
    · rw [if_neg hab, if_neg hab]
  have hS : (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3,
      ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0) =
      ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    rw [hC]; rfl
  rw [hS]
  ring
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundDefs
section Src_Distinct67_MarkedPF_SoundBounds
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF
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
theorem keyLen_kd (n : ℕ) : (toProgramme bd ce).keyLen (kd n) = (len16 n : ℝ) / 20 := by
  unfold Programme.keyLen
  rw [len16_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (kd n i : ℝ) * (((flen16 i : ℚ) / 20 : ℚ) : ℝ) = _
  push_cast; ring
theorem keyLen_le (n : ℕ) (h : len16 n ≤ 20) : (toProgramme bd ce).keyLen (kd n) ≤ 1 := by
  rw [keyLen_kd]
  have : (len16 n : ℝ) ≤ 20 := by exact_mod_cast h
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
theorem side_empty {m e : ℕ} (h : 2 ^ e ≤ m) : (toProgramme bd ce).SideOK (kd 0) (((m : ℝ) / 2 ^ e) ^ 2) := by
  have hk : (kd 0 : Key (toProgramme bd ce).nF) = 0 := by ext i; simp [dg]
  rw [hk]
  refine ⟨by positivity, ?_, Or.inl ?_⟩
  · show (toProgramme bd ce).keyLen 0 ≤ 1
    unfold Programme.keyLen; simp
  · have : (1 : ℝ) ≤ (m : ℝ) / 2 ^ e := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h
    calc (toProgramme bd ce).msq 0 = 1 := msq_zero ce bd
      _ ≤ ((m : ℝ) / 2 ^ e) ^ 2 := by nlinarith
def halfK (K : K24) : K24 := Finsupp.equivFunOnFinite.symm fun i => K i / 2
theorem halfK_apply (K : K24) (i : Fin 28) : halfK K i = K i / 2 := rfl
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
    have hia' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia).orow ≠ [] := hia
    have hib' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib).orow ≠ [] := hib
    have hea' : ∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia).code i := hea
    have heb' : ∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib).code i := heb
    have hamem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 nm.ia with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hia'
    have hbmem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 nm.ib with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hib'
    clear hia hib hea heb
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia = a at hcode hla hprod hia' hea' hamem
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib = b at hcode hlb hprod hib' heb' hbmem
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
    rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 i with h | h
    · exact ⟨hs.codes.2.1 _ h, side_coord ce bd hs hm hc h⟩
    · unfold ctC; rw [h]; exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
  · rw [show Nat.beq k 1 = false from by
      rcases h' : Nat.beq k 1 with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h1, cond_false]
    dsimp only
    rcases btGet_mkBT_mem ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms 10 i with h | h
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
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundBounds
section Src_Distinct67_MarkedPF_SoundTr
open Finset
noncomputable section
namespace Distinct67.MarkedPF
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
theorem WG_eq : WG = 430 := rfl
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
    (hr : ∀ A ∈ rows, rowOK n A = true) (hll : li.length = n) (hlb : ∀ x ∈ li, x.natAbs < 2 ^ 380) :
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
  have hab : ∀ a < n, (li.getD a 0).natAbs < 2 ^ 380 := fun a ha => hlb _ (getD_mem _ _ (by omega))
  have hbound : ∀ c : ℕ → ℕ, (∀ a < n, c a < 2 ^ 380) →
      ∀ j < n, ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j < 2 ^ WG := by
    intro c hc j hj
    calc ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j ≤ ∑ _a ∈ range n, 2 ^ 380 * 2 ^ 34 := by
          refine sum_le_sum fun a ha => ?_
          rw [mem_range] at ha
          exact Nat.mul_le_mul (hc a ha).le (hd a ha j hj).le
      _ = n * 2 ^ 414 := by rw [sum_const, card_range, smul_eq_mul, ← pow_add]
      _ ≤ 1000 * 2 ^ 414 := Nat.mul_le_mul_right _ hn
      _ < 2 ^ 16 * 2 ^ 414 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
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
    (hr : ∀ A ∈ rows, rowOK n A = true) (hLl : LN.length = 15) (hLr : ∀ r ∈ LN, r.length = n)
    (hLb : ∀ r ∈ LN, ∀ x ∈ r, x.natAbs < 2 ^ 380) (hDl : DN.length = 15) (hDr : ∀ r ∈ DN, r.length = 15) :
    trN2 n rows LN DN = ∑ i ∈ range 15, ∑ j ∈ range 15, (DN.getD i []).getD j 0 *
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
    (hi : i < 15) (hj : j < 15) :
    dotI (DDN.getD i []) (DN.map fun r => r.getD j 0) = if i = j then ((QDD * QD : ℕ) : ℤ) else 0 := by
  unfold dinvOK at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr hj)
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
  have hi : (i : ℕ) < 15 := i.2
  have hj : (j : ℕ) < 15 := j.2
  have h := dinvOK_spec (check_dinv ce hc) hi hj
  rw [dotI_eq_sum, hDDr _ (getD_mem _ _ (by omega))] at h
  have h' : ∑ k : Fin (toProgramme bd ce).K, (ce.DDN.getD i []).getD k 0 * (ce.DN.getD k []).getD j 0 =
      if (i : ℕ) = j then ((ce.QDD * ce.QD : ℕ) : ℤ) else 0 := by
    rw [← h, Finset.sum_range]
    exact sum_congr rfl fun k _ => by
      have hk : (k : ℕ) < 15 := k.2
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
    (hLb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 380) :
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
      ∑ l : Fin 15, (∑ i : Fin 15, ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL *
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
  have e1 : ∀ (i : Fin 15) (d : Fin ce.coords.length), ∑ a : Fin ce.coords.length,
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
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundTr
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
