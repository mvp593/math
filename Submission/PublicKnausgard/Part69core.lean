/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67
import Submission.PublicKnausgard.Part46b
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Extended programme: identical to `toProgramme` except `K := 40` and tapers `X^(i+1)`, `i < 40`. -/
noncomputable def toProgramme32 (bd : Base) (ce : Cert) : Programme where
  nL := bd.nL
  L := bd.L
  nF := 28
  factor := bd.factor
  flen i := (flen16 i : ℚ) / 20
  ν := 21
  W := bd.W
  cval := cvalC ce
  Qexp := qexpC ce
  N := ce.coords.length
  key a := kd (ce.coords.get a).code
  K := 40
  taper i := Polynomial.X ^ ((i : ℕ) + 1)
  nu c := (uRows ce c).length
  u c i := uP ((uRows ce c).get i).r.1
  nlb c := (locB ce c).length + 1
  nl c := nlC ce c
  locRow c := locRowC ce c

theorem taperR32_eq (bd : Base) (ce : Cert) (i : Fin 40) :
    (toProgramme32 bd ce).taperR i = Raw.tap (i : ℕ) := by
  show (Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ) = _
  rw [Polynomial.map_pow, Polynomial.map_X]
  rfl

theorem taperInd32 : LinearIndependent ℝ fun i : Fin 40 =>
    (Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ) := by
  have h := (Polynomial.basisMonomials ℝ).linearIndependent.comp (fun i : Fin 40 => (i : ℕ) + 1)
    (fun i j hij => Fin.ext (by simpa using hij))
  convert h using 1
  funext i
  rw [Polynomial.map_pow, Polynomial.map_X, Function.comp, Polynomial.coe_basisMonomials,
    Polynomial.X_pow_eq_monomial]

/-- Well-formedness of the extended programme: reuse the six-row proof (`B16.wellFormed_of`
fields are about the shared data), with `taperInd` generalized to `Fin 40`. -/
theorem wellFormed32_of (ce : Cert) (bd : Base) (hb : bd = B16.baseOf ce) (hf : B16.Facts ce) :
    (toProgramme32 bd ce).WellFormed := by
  have h6 := B16.wellFormed_of (ce := ce) hf
  subst hb
  refine ⟨h6.letters, h6.flen_nonneg, h6.factorLen, h6.keyLen, h6.locLen, h6.cval, h6.Qexp, ?_, ?_⟩
  · intro i
    show ((Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)).eval 0 = 0
    simp
  · exact taperInd32

theorem base32_wellFormed32 : (toProgramme32 B16.base16 D.cert).WellFormed :=
  wellFormed32_of D.cert B16.base16 rfl B16.facts16

/-- Fields shared between the old and extended programmes are definitionally equal. -/
theorem key32_eq (bd : Base) (ce : Cert) (a : Fin ce.coords.length) :
    (toProgramme32 bd ce).key a = (toProgramme bd ce).key a := rfl

theorem nF32_eq (bd : Base) (ce : Cert) : (toProgramme32 bd ce).nF = (toProgramme bd ce).nF := rfl

theorem N32_eq (bd : Base) (ce : Cert) : (toProgramme32 bd ce).N = (toProgramme bd ce).N := rfl

/-- `keyKern`, `keyLen`, `msq`, `Oval` only depend on shared fields, so they agree
on the two programmes. Proof: both unfold (after `show`) to the same term. -/
theorem keyKern32_eq (bd : Base) (ce : Cert) (G : K24) :
    (toProgramme32 bd ce).keyKern G = (toProgramme bd ce).keyKern G := rfl

theorem objective32_eq (bd : Base) (ce : Cert) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme32 bd ce).objective ι = (toProgramme bd ce).objective ι := rfl

theorem oval32_eq (bd : Base) (ce : Cert)
    (a b : Fin (toProgramme32 bd ce).N) :
    (toProgramme32 bd ce).Oval a b = (toProgramme bd ce).Oval a b := rfl

theorem keyLen32_eq (bd : Base) (ce : Cert) (G : Key 28) :
    (toProgramme32 bd ce).keyLen G = (toProgramme bd ce).keyLen G := rfl

theorem msq32_eq (bd : Base) (ce : Cert) (G : Key 28) :
    (toProgramme32 bd ce).msq G = (toProgramme bd ce).msq G := rfl

theorem sideOK24_of (bd : Base) (ce : Cert) (G : Key 28) (n : ℝ)
    (h : (toProgramme bd ce).SideOK G n) : (toProgramme32 bd ce).SideOK G n := h

/-- `BoundOK` depends only on `keyLen`/`msq`, hence transports across the extension. -/
theorem boundOK24_of (bd : Base) (ce : Cert) (t : Sym2 (Key 28)) (B : ℝ)
    (h : (toProgramme bd ce).BoundOK t B) : (toProgramme32 bd ce).BoundOK t B := by
  obtain ⟨hB, A, C, G₁, G₂, n₁, n₂, ht, hAC, h1, h2, hn⟩ := h
  exact ⟨hB, A, C, G₁, G₂, n₁, n₂, ht, hAC, sideOK24_of bd ce G₁ n₁ h1,
    sideOK24_of bd ce G₂ n₂ h2, hn⟩

/-- General programme-difference for `blockSum`: the two block sums differ only in the
first (Mtap) term, all other fields being shared. -/
theorem blockSum32_sub (bd : Base) (ce : Cert)
    (Z0 : Matrix (Fin ce.coords.length) (Fin ce.coords.length) ℝ)
    (Zu : (c : Fin 3) → Matrix (Fin ((toProgramme32 bd ce).nu c)) (Fin ((toProgramme32 bd ce).nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin ((toProgramme32 bd ce).nlb c)) →
      Matrix (Fin ((toProgramme32 bd ce).nl c b)) (Fin ((toProgramme32 bd ce).nl c b)) ℝ)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme32 bd ce).blockSum Z0 Zu H ι =
      (toProgramme bd ce).blockSum Z0 Zu H ι
        - (∑ a, ∑ b, Z0 a b * (toProgramme32 bd ce).Mtap a b)
        + (∑ a, ∑ b, Z0 a b * (toProgramme bd ce).Mtap a b) := by
  have hT : ∀ M : Matrix (Fin ce.coords.length) (Fin ce.coords.length) ℝ,
      (∑ a, ∑ b, Z0 a b * (ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) - M a b)) =
      (∑ a, ∑ b, Z0 a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b)) -
        (∑ a, ∑ b, Z0 a b * M a b) := by
    intro M; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  have e32 := hT ((toProgramme32 bd ce).Mtap)
  have e6 := hT ((toProgramme bd ce).Mtap)
  show (∑ a : Fin ce.coords.length, ∑ b, Z0 a b * (ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b)
      - (toProgramme32 bd ce).Mtap a b)) +
    (∑ c, ∑ i, ∑ l, Zu c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l)) +
    (∑ c, ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c b p q)) =
    ((∑ a : Fin ce.coords.length, ∑ b, Z0 a b * (ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b)
      - (toProgramme bd ce).Mtap a b)) +
    (∑ c, ∑ i, ∑ l, Zu c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l)) +
    (∑ c, ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c b p q)))
      - (∑ a, ∑ b, Z0 a b * (toProgramme32 bd ce).Mtap a b)
      + (∑ a, ∑ b, Z0 a b * (toProgramme bd ce).Mtap a b)
  rw [e32, e6]
  abel

/-- 16-version of `blockSum_eq`: objective minus block sum equals the 16-Mtap trace
plus the same code sum. Derived from the old identity via `blockSum32_sub`. -/
theorem blockSum32_eq (bd : Base) (ce : Cert) (hc : check ce = true) (hs : StructOK ce)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme32 bd ce).objective ι -
      (toProgramme32 bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  have hdiff := blockSum32_sub bd ce (Z0W ce) (ZuW ce) (HW ce) ι
  have hold := blockSum_eq ce bd hc hs ι
  rw [objective32_eq bd ce ι, hdiff]
  linarith [hold]

/-- The 16 analogue of `betaW`. -/
noncomputable def betaW32 (bd : Base) (ce : Cert) : ℝ :=
  (∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b) +
    ∑ a : Fin (toProgramme32 bd ce).N, ∑ b : Fin (toProgramme32 bd ce).N,
      if a ≤ b then sW ce a b * (toProgramme32 bd ce).Oval a b else 0

/-- `betaW32` differs from `betaW` by exactly the trace gain. -/
theorem betaW32_eq (bd : Base) (ce : Cert) :
    betaW32 bd ce = betaW ce bd +
      ((∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b)
        - (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b)) := by
  unfold betaW32 betaW
  have hoval : ∀ a b : Fin (toProgramme32 bd ce).N,
      (toProgramme32 bd ce).Oval a b = (toProgramme bd ce).Oval a b := fun a b => rfl
  simp only [hoval]
  abel

/-- **Verified transfer (explicit witnesses).** Mirrors `verified_of_check` for the
extended programme: same witnesses, `β` replaced by `betaW32`, κ improved by the
assumed gain lower bound `hgain : 5361125520/10^17 ≤ G`. -/
theorem verified32_of_check (bd : Base) (ce : Cert) (hc : check ce = true) (hs : StructOK ce)
    (hm : MomentHyp bd ce) (hf : finalOK ce = true)
    (hgain : ((5361125520 : ℝ)) / 10 ^ 17 ≤
      (∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b)
        - (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b)) :
    (toProgramme32 bd ce).Verified ((857507306528506 : ℝ) / 1000000000000000) := by
  have hfin := final_ineq ce bd hc hs hm hf
  refine ⟨Z0W ce, ZuW ce, HW ce, betaW32 bd ce, sW ce, kapW ce, BW ce, Z0W_psd ce, ZuW_psd ce,
    HW_psd ce hs, fun ι => ?_, ?_, ?_⟩
  · rw [blockSum32_eq bd ce hc hs ι, coef_split ce bd hc hs ι, betaW32]
    have e : ∀ a b : Fin (toProgramme32 bd ce).N, (if a ≤ b then sW ce a b * ((∑ c : Fin 3,
        ι c s((toProgramme32 bd ce).key a, (toProgramme32 bd ce).key b)) - (toProgramme32 bd ce).Oval a b) else 0) =
        (if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme32 bd ce).key a, (toProgramme32 bd ce).key b) else 0)
          - (if a ≤ b then sW ce a b * (toProgramme32 bd ce).Oval a b else 0) := by
      intro a b; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    abel
  · intro c t ht
    exact boundOK24_of bd ce t (BW ce c t) (bounds_ok ce bd hc hs hm c t ht)
  · rw [betaW32_eq bd ce]
    have hgain15 : (53611255 : ℝ) / 10 ^ 15 ≤
        (∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b)
          - (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) :=
      le_trans (by norm_num) hgain
    have hnum : ((857507306528506 : ℝ) / 1000000000000000) =
        (857507252917251 / 1000000000000000 : ℝ) + 53611255 / 10 ^ 15 := by norm_num
    rw [hnum]
    calc (857507252917251 / 1000000000000000 : ℝ) + 53611255 / 10 ^ 15
        ≤ (betaW ce bd - ∑ c, (kapW ce c).sum fun t k => |k| * BW ce c t) +
          ((∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b)
            - (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b)) := add_le_add hfin hgain15
      _ = betaW ce bd +
          ((∑ a, ∑ b, Z0W ce a b * (toProgramme32 bd ce).Mtap a b)
            - (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b))
        - ∑ c, (kapW ce c).sum fun t k => |k| * BW ce c t := by rw [sub_add_eq_add_sub]
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
