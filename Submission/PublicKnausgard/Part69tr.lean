/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69dmat
import Submission.PublicKnausgard.Part69gs
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- `Lmat` entries for the extended programme. -/
theorem lmat24 (i : Fin 24) (a : Fin D.cert.coords.length) :
    (toProgramme24 B16.base16 D.cert).Lmat i a =
      (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24 := by
  have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
  show Delta ((toProgramme24 B16.base16 D.cert).taperR i) (1 / 2) 1
    ((toProgramme24 B16.base16 D.cert).keyKern ((toProgramme24 B16.base16 D.cert).key a)) = _
  rw [taperR24_eq]
  have hkk : (toProgramme24 B16.base16 D.cert).keyKern ((toProgramme24 B16.base16 D.cert).key a) =
      MT.PP.keyKern (kd (MT.cd a)) := by
    show (toProgramme B16.base16 D.cert).keyKern (kd (D.cert.coords.get a).code) =
      MT.PP.keyKern (kd (MT.cd a))
    rw [Raw.get_eq_getD a]
    rfl
  rw [hkk]
  exact lmat24_entry i i.2 a ha

/-- `Mtap` entries, 16 version. -/
theorem mtap24_entry (a b : Fin D.cert.coords.length) :
    (toProgramme24 B16.base16 D.cert).Mtap a b =
      ∑ l : Fin 24, (∑ i : Fin 24,
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24 *
          ((((E24num.getD i []).getD l 0 : ℤ) : ℝ) / DE24)) *
        ((((LN24tab.getD l []).getD b 0 : ℤ) : ℝ) / QL24) := by
  rw [Programme.Mtap, dinv24_eq B16.base16 D.cert rfl]
  have hL24 : (toProgramme24 B16.base16 D.cert).Lmat =
      Matrix.of fun (i : Fin 24) (a : Fin D.cert.coords.length) =>
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24 := by
    ext i a
    show (toProgramme24 B16.base16 D.cert).Lmat i a =
      (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24
    exact lmat24 i a
  rw [hL24]
  show (∑ l : Fin 24, (∑ i : Fin 24,
      (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24 *
        ((((E24num.getD i []).getD l 0 : ℤ) : ℝ) / DE24)) *
      ((((LN24tab.getD l []).getD b 0 : ℤ) : ℝ) / QL24)) = _
  rfl

/-- `Mtap` entries, old 6 version (mirror of `tr_eq_of`'s `hMt'`). -/
theorem mtap6_entry (hc : check D.cert = true) (hs : StructOK D.cert) (hm : MomentHyp B16.base16 D.cert)
    (a b : Fin D.cert.coords.length) :
    (toProgramme B16.base16 D.cert).Mtap a b =
      ∑ l : Fin 6, (∑ i : Fin 6,
        (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL *
          ((((D.cert.DN.getD i []).getD l 0 : ℤ) : ℝ) / D.cert.QD)) *
        ((((D.cert.LN.getD l []).getD b 0 : ℤ) : ℝ) / D.cert.QL) := by
  have hL : (toProgramme B16.base16 D.cert).Lmat =
      Matrix.of fun (i : Fin 6) (a : Fin D.cert.coords.length) =>
        (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
    ext i a
    show (toProgramme B16.base16 D.cert).Lmat i a = _
    rw [hm.lmat i a]
    show _ = (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL
    rw [MT.lget_eq_getD, MT.lget_eq_getD]
  rw [Programme.Mtap, hL, dinv_eq D.cert B16.base16 hc hs hm]
  show ∑ l : Fin 6, (∑ i : Fin 6,
      (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL *
        ((((D.cert.DN.getD i []).getD l 0 : ℤ) : ℝ) / D.cert.QD)) *
      ((((D.cert.LN.getD l []).getD b 0 : ℤ) : ℝ) / D.cert.QL) = _
  rfl

/-- The `B`-vectors for a table: `B_i[d] = ∑_a (tab[i][a]/Q) * (fint(y1m_a,d)/2^32)`. -/
noncomputable def Bv (tab : List (List ℤ)) (Q : ℕ) (i d : ℕ) : ℝ :=
  ∑ a : Fin D.cert.coords.length,
    (((tab.getD i []).getD a 0 : ℤ) : ℝ) / Q *
      ((fint (D.cert.y1m.getD a 0) d : ℝ) / 2 ^ 32)

/-- Trace expansion, 16 version. -/
theorem tr24_expand :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme24 B16.base16 D.cert).Mtap a b) =
      ∑ i : Fin 24, ∑ l : Fin 24, ((((E24num.getD i []).getD l 0 : ℤ) : ℝ) / DE24) *
        ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d := by
  simp only [mtap24_entry, Z0W, Matrix.of_apply, lget_eq]
  rw [trace_alg]
  simp only [Bv]

/-- Trace expansion, 6 version. -/
theorem tr6_expand (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) =
      ∑ i : Fin 6, ∑ l : Fin 6, ((((D.cert.DN.getD i []).getD l 0 : ℤ) : ℝ) / D.cert.QD) *
        ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d := by
  simp only [mtap6_entry hc hs hm, Z0W, Matrix.of_apply, lget_eq]
  rw [trace_alg]
  simp only [Bv]


end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
