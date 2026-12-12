/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67d
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTransform
namespace Distinct67.WPF.Raw
theorem taperR_eq (i : Fin 6) : (toProgramme B16.base16 D.cert).taperR i = tap i := by
  show (Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ) = Polynomial.X ^ ((i : ℕ) + 1)
  rw [Polynomial.map_pow, Polynomial.map_X]
theorem get_eq_getD (a : Fin D.cert.coords.length) :
    D.cert.coords.get a = D.cert.coords.getD a ⟨0, 1, 0, []⟩ := by
  rw [List.getD_eq_getElem _ _ a.2]; rfl
theorem momentHyp_of_raw (h : RawOK) : MomentHyp B16.base16 D.cert where
  oval a b hab := by
    have hb : (b : ℕ) < 249 := MT.coords_len ▸ b.2
    show pairing (MT.PP.keyKern (kd (D.cert.coords.get a).code)) (MT.PP.keyKern (kd (D.cert.coords.get b).code)) = _
    rw [get_eq_getD a, get_eq_getD b, MT.lget_eq_getD]
    have := MT.oval_entry h a b hab hb
    rw [MT.eI_eq] at this
    push_cast at this
    exact this
  lmat i a := by
    have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
    show Delta ((toProgramme B16.base16 D.cert).taperR i) (1 / 2) 1
      (MT.PP.keyKern (kd (D.cert.coords.get a).code)) = _
    rw [taperR_eq, get_eq_getD a, MT.lget_eq_getD, MT.lget_eq_getD]
    exact MT.lmat_entry h i i.2 a ha
  dmat i l := by
    show Dgram ((toProgramme B16.base16 D.cert).taperR i) ((toProgramme B16.base16 D.cert).taperR l) (1 / 2) = _
    rw [taperR_eq, taperR_eq]
    exact MT.dmat_entry i l
  msq nm hnm hk := MT.msq_entry h nm hnm hk
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomTransform
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
