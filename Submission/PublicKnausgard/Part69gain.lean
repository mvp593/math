/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69tr
import Submission.PublicKnausgard.Part69gs
import Submission.PublicKnausgard.Part69k
import Submission.PublicKnausgard.Part69s0
import Submission.PublicKnausgard.Part69s1
import Submission.PublicKnausgard.Part69s2
import Submission.PublicKnausgard.Part69s3
import Submission.PublicKnausgard.Part69s4
import Submission.PublicKnausgard.Part69s5
import Submission.PublicKnausgard.Part69s6
import Submission.PublicKnausgard.Part69s7
import Submission.PublicKnausgard.Part69s8
import Submission.PublicKnausgard.Part69s9
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram–Schmidt coefficients `T[j][i]` (ℝ). -/
noncomputable def Tcoef (j i : ℕ) : ℝ :=
  (((rnumTab.getD j []).getD i 0 : ℤ) : ℝ) / (((rdenTab.getD j []).getD i 0 : ℤ) : ℝ)

/-- `1 / g_j` (ℝ). -/
noncomputable def invg (j : ℕ) : ℝ :=
  ((gdenTab.getD j 0 : ℤ) : ℝ) / ((gnumTab.getD j 0 : ℤ) : ℝ)

/-- `E16` in GS form over ℝ. -/
theorem gs16R (i l : Fin 16) :
    ((((E16num.getD i []).getD l 0 : ℤ) : ℝ) / DE16) =
      ∑ j : Fin 16, Tcoef j i * Tcoef j l * invg j := by
  have h := gs16 i i.2 l l.2
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at hcast
  rw [Finset.sum_range] at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Tcoef, invg]

/-- `DN/QD` in GS form over ℝ. -/
theorem gs6R (i l : Fin 6) :
    ((((D.cert.DN.getD i []).getD l 0 : ℤ) : ℝ) / D.cert.QD) =
      ∑ j : Fin 6, Tcoef j i * Tcoef j l * invg j := by
  have h := gs6 i i.2 l l.2
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at hcast
  rw [Finset.sum_range] at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Tcoef, invg]

/-- Quadratic expansion. -/
theorem quad_expand {ι δ : Type*} [Fintype ι] [Fintype δ] (T : ι → ℝ) (B : ι → δ → ℝ) (w : ℝ) :
    (∑ i, ∑ l, (T i * T l * w) * ∑ d, B i d * B l d) =
      w * ∑ d, (∑ i, T i * B i d) * (∑ l, T l * B l d) := by
  have step : ∀ d : δ, w * ((∑ i, T i * B i d) * (∑ l, T l * B l d)) =
      ∑ i, ∑ l, (T i * T l * w) * (B i d * B l d) := by
    intro d
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.mul_sum]
  simp only [step]
  simp only [Finset.mul_sum]
  trans (∑ l, ∑ i, ∑ d, (T i * T l * w) * (B i d * B l d))
  · exact Finset.sum_comm
  trans (∑ l, ∑ d, ∑ i, (T i * T l * w) * (B i d * B l d))
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ d, ∑ l, ∑ i, (T i * T l * w) * (B i d * B l d))
  · exact Finset.sum_comm
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-- `Bv` vectors agree on the first six rows (`LN16/QL16 = LN/QL` there). -/
theorem Bv16_eq_Bv6 (i : Fin 6) (d : ℕ) :
    Bv LN16tab QL16 i d = Bv D.cert.LN D.cert.QL i d := by
  have hQL : (D.cert.QL : ℝ) ≠ 0 := by exact_mod_cast (show D.cert.QL ≠ 0 by decide)
  have hQL16 : (QL16 : ℝ) ≠ 0 := by exact_mod_cast (show QL16 ≠ 0 by decide)
  unfold Bv
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
  have h := lnscale i i.2 a ha
  have h' : (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) / QL16 =
      (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
    rw [div_eq_div_iff hQL16 hQL]
    exact_mod_cast h
  rw [h']

/-- Trace in GS form, 16 rows. -/
theorem tr16_gs :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme16 B16.base16 D.cert).Mtap a b) =
      ∑ j : Fin 16, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d) := by
  rw [tr16_expand]
  have h1 : ∀ i l : Fin 16, (∑ j : Fin 16, Tcoef j i * Tcoef j l * invg j) *
        (∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d) =
      ∑ j : Fin 16, (Tcoef j i * Tcoef j l * invg j) *
        ∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d :=
    fun i l => Finset.sum_mul _ _ _
  simp only [gs16R, h1]
  trans (∑ l : Fin 16, ∑ i : Fin 16, ∑ j : Fin 16, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d)
  · exact Finset.sum_comm
  trans (∑ l : Fin 16, ∑ j : Fin 16, ∑ i : Fin 16, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d)
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ j : Fin 16, ∑ l : Fin 16, ∑ i : Fin 16, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d)
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  trans (∑ i : Fin 16, ∑ l : Fin 16, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN16tab QL16 i d * Bv LN16tab QL16 l d)
  · exact Finset.sum_comm
  exact quad_expand (fun i : Fin 16 => Tcoef j i)
    (fun (i : Fin 16) (d : Fin D.cert.coords.length) => Bv LN16tab QL16 i d) (invg j)

/-- Trace in GS form, 6 rows. -/
theorem tr6_gs (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) =
      ∑ j : Fin 6, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d) := by
  rw [tr6_expand hc hs hm]
  have h1 : ∀ i l : Fin 6, (∑ j : Fin 6, Tcoef j i * Tcoef j l * invg j) *
        (∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d) =
      ∑ j : Fin 6, (Tcoef j i * Tcoef j l * invg j) *
        ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d :=
    fun i l => Finset.sum_mul _ _ _
  simp only [gs6R, h1]
  trans (∑ l : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d)
  · exact Finset.sum_comm
  trans (∑ l : Fin 6, ∑ j : Fin 6, ∑ i : Fin 6, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d)
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ j : Fin 6, ∑ l : Fin 6, ∑ i : Fin 6, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d)
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  trans (∑ i : Fin 6, ∑ l : Fin 6, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv D.cert.LN D.cert.QL i d * Bv D.cert.LN D.cert.QL l d)
  · exact Finset.sum_comm
  exact quad_expand (fun i : Fin 6 => Tcoef j i)
    (fun (i : Fin 6) (d : Fin D.cert.coords.length) => Bv D.cert.LN D.cert.QL i d) (invg j)

theorem rden_ne : ∀ jj < 10, ∀ i < 16, ((rdenTab.getD (6 + jj) []).getD i 0 : ℤ) ≠ 0 ∨
    ((ccoef.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem Mj_ne : ∀ jj < 10, (MjTab.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem ccoef_zero : ∀ jj < 10, ∀ i < 16, 7 + jj ≤ i → ((ccoef.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem rnum6_zero : ∀ j < 6, ∀ i < 16, 6 ≤ i → ((rnumTab.getD j []).getD i 0) = 0 := by
  decide +kernel

theorem Tcoef_ge7 (jj i : ℕ) (hjj : jj < 10) (hi : i < 16) :
    Tcoef (6 + jj) i =
      (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab.getD jj 0 : ℤ) : ℝ) := by
  unfold Tcoef
  rcases rden_ne jj hjj i hi with hden | hc0
  · rw [div_eq_div_iff (by exact_mod_cast hden) (by exact_mod_cast Mj_ne jj hjj)]
    exact_mod_cast gs_row_scale jj hjj i hi
  · have h := gs_row_scale jj hjj i hi
    rw [hc0, zero_mul] at h
    have hM := Mj_ne jj hjj
    rw [mul_eq_zero] at h
    rcases h with h0 | h0
    · have hc0' : (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
      rw [h0, hc0']
      simp
    · exact absurd h0 hM

theorem Bv16_form (i d : ℕ) :
    Bv LN16tab QL16 i d =
      (∑ a : Fin D.cert.coords.length,
        (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
          ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL16 : ℝ) * 2 ^ 32) := by
  unfold Bv
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_mul_div_comm]

theorem innerE (jj a : ℕ) (hjj : jj < 10) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef.getD jj []).getD i 0) * ((LN16tab.getD i []).getD a 0))) :
    (Finset.range 16).sum (fun i => (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ)) =
    ((E.getD a 0 : ℤ) : ℝ) := by
  have h1 : (Finset.range 16).sum (fun i => (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ)) =
      (Finset.range (7 + jj)).sum (fun i => (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ)) := by
    have hsub : Finset.range (7 + jj) ⊆ Finset.range 16 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (s₂ := Finset.range 16)]
    · intro i hi16 hine
      simp only [Finset.mem_range] at hi16 hine
      have hge : 7 + jj ≤ i := by omega
      rw [ccoef_zero jj hjj i hi16 hge]
      simp
  rw [h1, hE a ha]
  push_cast
  rfl

theorem innerE' (jj a : ℕ) (hjj : jj < 10) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef.getD jj []).getD i 0) * ((LN16tab.getD i []).getD a 0))) :
    ((E.getD a 0 : ℤ) : ℝ) =
    (Finset.range 16).sum (fun i => (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ)) :=
  (innerE jj a hjj ha E hE).symm

theorem Btilde_ge7 (jj : ℕ) (hjj : jj < 10) (d : Fin D.cert.coords.length)
    (E : List ℤ) (S : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef.getD jj []).getD i 0) * ((LN16tab.getD i []).getD a 0)))
    (hS : ∀ dd, dd < 249 →
      (Finset.range 249).sum (fun a => (E.getD a 0) * fint (D.cert.y1m.getD a 0) dd) =
        S.getD dd 0) :
    (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) =
      (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32) := by
  have hd : (d : ℕ) < 249 := MT.coords_len ▸ d.2
  have hM : ((MjTab.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL16 : ℝ) ≠ 0 := by exact_mod_cast (show QL16 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hstep : ∀ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d =
      ((((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) /
        (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
        (∑ a : Fin D.cert.coords.length,
          (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
    intro i
    have hT := Tcoef_ge7 jj (i : ℕ) hjj i.2
    rw [hT, Bv16_form]
    have hring : ((((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab.getD jj 0 : ℤ) : ℝ)) *
        ((∑ a : Fin D.cert.coords.length,
          (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL16 : ℝ) * 2 ^ 32)) =
        (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
          (∑ a : Fin D.cert.coords.length,
            (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) /
          (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32) := by ring
    rw [hring]
    have hm := Finset.mul_sum (s := (Finset.univ : Finset (Fin D.cert.coords.length)))
      (f := fun a : Fin D.cert.coords.length =>
        (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) * ((fint (D.cert.y1m.getD a 0) d : ℝ)))
      (a := (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ))
    rw [hm, Finset.sum_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  calc (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d)
      = ∑ i : Fin 16, ((((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) /
          (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          (∑ a : Fin D.cert.coords.length,
            (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ∑ a : Fin D.cert.coords.length, ∑ i : Fin 16,
          ((((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) /
            (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
            ((((LN16tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ a : Fin D.cert.coords.length,
          ((((E.getD a 0 : ℤ) : ℝ)) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ)))) /
          (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
        have hE' := innerE' jj a hjj ha E hE
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => (((ccoef.getD jj []).getD i 0 : ℤ) : ℝ) *
            (((LN16tab.getD i []).getD a 0 : ℤ) : ℝ)) 16] at hE'
        rw [hE', Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32) := by
        obtain ⟨dn, hdn⟩ : ∃ n : ℕ, n = (d : ℕ) := ⟨(d : ℕ), rfl⟩
        have h2 : (∑ a : Fin D.cert.coords.length, ((E.getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) dn : ℝ))) =
            (Finset.range 249).sum (fun a => ((E.getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) dn : ℝ))) := by
          have e1 : (Finset.range D.cert.coords.length).sum
              (fun a => ((E.getD a 0 : ℤ) : ℝ) * ((fint (D.cert.y1m.getD a 0) dn : ℝ))) =
              ∑ a : Fin D.cert.coords.length, ((E.getD a 0 : ℤ) : ℝ) *
                ((fint (D.cert.y1m.getD a 0) dn : ℝ)) := Finset.sum_range _
          rw [← MT.coords_len]
          exact e1.symm
        have hd' : dn < 249 := hdn.symm ▸ hd
        have hcc2 := congrArg (fun z : ℤ => (z : ℝ)) (hS dn hd').symm
        rw [Int.cast_sum] at hcc2
        have hcast2 : ((S.getD dn 0 : ℤ) : ℝ) =
            (Finset.range 249).sum (fun a => ((E.getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) dn : ℝ))) :=
          hcc2.trans (Finset.sum_congr rfl fun a _ => by push_cast; ring)
        have hS'' : ((S.getD d 0 : ℤ) : ℝ) =
            (Finset.range 249).sum (fun a => ((E.getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) dn : ℝ))) := by
          rw [← hdn]; exact hcast2
        rw [hS'', ← h2, hdn]

/-- The first-six inner `B̃` sums over `Fin 16` (LN16) equal those over `Fin 6` (LN). -/
theorem Btilde_lt6 (j : Fin 6) (d : Fin D.cert.coords.length) :
    (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) =
      ∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d := by
  have hj : (j : ℕ) < 6 := j.2
  rw [Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv LN16tab QL16 i d) 16,
    Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv D.cert.LN D.cert.QL i d) 6]
  have hsub : Finset.range 6 ⊆ Finset.range 16 := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hi6 : i < 6 := hi
    have hBv := Bv16_eq_Bv6 ⟨i, hi6⟩ (d : ℕ)
    rw [hBv]
  · intro i hi16 hine
    simp only [Finset.mem_range] at hi16 hine
    have hge : 6 ≤ i := by omega
    have hz : ((rnumTab.getD (j : ℕ) []).getD i 0) = 0 := rnum6_zero (j : ℕ) hj i hi16 hge
    unfold Tcoef
    rw [hz]
    simp

theorem gnum_ne : ∀ jj < 10, (gnumTab.getD (6 + jj) 0 : ℤ) ≠ 0 := by decide +kernel
theorem Nj_ne : ∀ jj < 10, (NjTab.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem Mj_pos : ∀ jj < 10, 0 < (MjTab.getD jj 0 : ℤ) := by decide +kernel
theorem Nj_nonneg : ∀ jj < 10, 0 ≤ (NjTab.getD jj 0 : ℤ) := by decide +kernel

theorem gain_ge (jj : ℕ) (hjj : jj < 10) (S : List ℤ) (sumS2 : ℤ)
    (hsum2 : (Finset.range 249).sum (fun d => (S.getD d 0) * (S.getD d 0)) = sumS2)
    (hK : (floorTab.getD jj 0 : ℤ) * (KjTab.getD jj 0) ≤ sumS2) :
    (((floorTab.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) := by
  have hM : ((MjTab.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL16 : ℝ) ≠ 0 := by exact_mod_cast (show QL16 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hgnum : ((gnumTab.getD (6 + jj) 0 : ℤ) : ℝ) ≠ 0 := by
    have : (gnumTab.getD (6 + jj) 0 : ℤ) ≠ 0 := gnum_ne jj hjj
    exact_mod_cast this
  have hN : ((NjTab.getD jj 0 : ℤ) : ℝ) ≠ 0 := by
    have : (NjTab.getD jj 0 : ℤ) ≠ 0 := Nj_ne jj hjj
    exact_mod_cast this
  have hinvg : invg (6 + jj) = ((NjTab.getD jj 0 : ℤ) : ℝ) := by
    unfold invg
    rw [div_eq_iff hgnum]
    have h := invg_int jj hjj
    have h' : ((gdenTab.getD (6 + jj) 0 : ℤ) : ℝ) =
        ((NjTab.getD jj 0 : ℤ) : ℝ) * ((gnumTab.getD (6 + jj) 0 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact h'
  have hgain_eq : invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) =
      ((NjTab.getD jj 0 : ℤ) : ℝ) * ((sumS2 : ℝ)) /
        (((MjTab.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL16 : ℝ) ^ 2 * 2 ^ 64) := by
    rw [hinvg]
    have hterm : ∀ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD jj 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) =
        (((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) /
          (((MjTab.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL16 : ℝ) ^ 2 * 2 ^ 64) := by
      intro d; ring
    rw [Finset.sum_congr rfl (fun d _ => hterm d), ← Finset.sum_div]
    have hs := congrArg (fun z : ℤ => (z : ℝ)) hsum2
    rw [Int.cast_sum] at hs
    have hs2 : (Finset.range 249).sum (fun d => ((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) = ((sumS2 : ℝ)) := by
      rw [← hs]
      exact Finset.sum_congr rfl fun d _ => by push_cast; ring
    have h3 : (∑ d : Fin D.cert.coords.length, ((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) =
        (Finset.range 249).sum (fun d => ((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) := by
      have e1 : (Finset.range D.cert.coords.length).sum
          (fun a => ((S.getD a 0 : ℤ) : ℝ) * ((S.getD a 0 : ℤ) : ℝ)) =
          ∑ a : Fin D.cert.coords.length, ((S.getD a 0 : ℤ) : ℝ) *
            ((S.getD a 0 : ℤ) : ℝ) := Finset.sum_range _
      rw [← MT.coords_len]
      exact e1.symm
    rw [h3, hs2]
    ring
  rw [hgain_eq]
  have hk := kj_spec jj hjj
  have hkR : ((NjTab.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 * ((KjTab.getD jj 0 : ℤ) : ℝ) =
      ((MjTab.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL16 : ℝ) ^ 2 * 2 ^ 64 := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at h'
    have h17 : (10 : ℝ) ^ 17 = 100000000000000000 := by norm_num
    have h64 : (2 : ℝ) ^ 64 = 18446744073709551616 := by norm_num
    rw [h17, h64]
    exact h'
  have hle : ((floorTab.getD jj 0 : ℤ) : ℝ) * ((KjTab.getD jj 0 : ℤ) : ℝ) ≤
      ((sumS2 : ℝ)) := by exact_mod_cast hK
  have hpos10 : (0 : ℝ) < 10 ^ 17 := by norm_num
  have hposD : (0 : ℝ) < ((MjTab.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL16 : ℝ) ^ 2 * 2 ^ 64 := by
    have hM' : (0 : ℝ) < ((MjTab.getD jj 0 : ℤ) : ℝ) := by
      have : 0 < (MjTab.getD jj 0 : ℤ) := Mj_pos jj hjj
      exact_mod_cast this
    have hQ' : (0 : ℝ) < (QL16 : ℝ) := by
      have : 0 < (QL16 : ℤ) := by decide
      exact_mod_cast this
    positivity
  have hNpos : (0 : ℝ) ≤ ((NjTab.getD jj 0 : ℤ) : ℝ) := by
    have : 0 ≤ (NjTab.getD jj 0 : ℤ) := Nj_nonneg jj hjj
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos10 hposD]
  have hscale : ((floorTab.getD jj 0 : ℤ) : ℝ) *
        (((MjTab.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL16 : ℝ) ^ 2 * 2 ^ 64) =
      ((floorTab.getD jj 0 : ℤ) : ℝ) * ((NjTab.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 *
        ((KjTab.getD jj 0 : ℤ) : ℝ) := by rw [← hkR]; ring
  rw [hscale]
  have := mul_le_mul_of_nonneg_left hle
    (show (0 : ℝ) ≤ ((NjTab.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 from
      mul_nonneg hNpos (by norm_num))
  linarith [this]

theorem tr16_eq_tr6_add (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme16 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) =
      ∑ jj : Fin 10, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d) := by
  have e16 := tr16_gs
  have e6 := tr6_gs hc hs hm
  rw [e16, e6]
  have h16 : (∑ j : Fin 16, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d)) =
      (Finset.range 16).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d)) := by
    have e1 := Finset.sum_range (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d)) (n := 16)
    exact e1.symm
  have h6 : (∑ j : Fin 6, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) =
      (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) := by
    have e1 := Finset.sum_range (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) (n := 6)
    exact e1.symm
  rw [h16, h6, ← Finset.sum_range_add_sum_Ico _ (show 6 ≤ 16 by norm_num),
    Finset.sum_Ico_eq_sum_range]
  have hfirst : (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d)) =
      (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hj6 : j < 6 := hj
    have hBt : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv LN16tab QL16 i d) =
          ∑ i : Fin 6, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv D.cert.LN D.cert.QL i d :=
      fun d => Btilde_lt6 ⟨j, hj6⟩ d
    have hgoal : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef j i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef j l * Bv LN16tab QL16 l d) =
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
          (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d) := by
      intro d
      rw [hBt d]
    rw [congrArg (HMul.hMul (invg j)) (Finset.sum_congr rfl (fun d _ => hgoal d))]
  rw [hfirst]
  have hsecond : (Finset.range (16 - 6)).sum
      (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d)) =
      ∑ jj : Fin 10, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d) := by
    have e1 := Finset.sum_range (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d)) (n := 10)
    exact e1.symm
  rw [hsecond]
  ring

theorem hgain_thm (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (515 : ℝ) / 10 ^ 10 ≤
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme16 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) := by
  have hsplit := tr16_eq_tr6_add hc hs hm
  have hfloor : ∀ jj : Fin 10, (((floorTab.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d) := by
    intro jj
    have hjj : (jj : ℕ) < 10 := jj.2
    interval_cases h : (jj : ℕ)
    · -- jj = 0
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 0) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 0) l * Bv LN16tab QL16 l d) =
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 0 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 0 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 0 (by norm_num) d EjTab0 SJtab0 (ej0_spec) (s0_spec)]
      have hK : ((floorTab.getD 0 0 : ℤ)) * (KjTab.getD 0 0) ≤ (112061320028957258086502146188435875897242567052336391605987220428554109499351277324271457586071470516590177533181699280434569868576216200710052332984380613381326363418522352730167934480812137979948566669218987065814197063225704448000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 0 (by norm_num) SJtab0 (112061320028957258086502146188435875897242567052336391605987220428554109499351277324271457586071470516590177533181699280434569868576216200710052332984380613381326363418522352730167934480812137979948566669218987065814197063225704448000000000000000000 : ℤ) s0_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 1
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 1) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 1) l * Bv LN16tab QL16 l d) =
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 1 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 1 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 1 (by norm_num) d EjTab1 SJtab1 (ej1_spec) (s1_spec)]
      have hK : ((floorTab.getD 1 0 : ℤ)) * (KjTab.getD 1 0) ≤ (34409634143281081529125968999516088567508697340203681338370833351859849691765613116092946413750497876044887926049573290013933211054088275031390120410825066049638978775530661565582606740096162119099398692684912421958358842629691958886400000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 1 (by norm_num) SJtab1 (34409634143281081529125968999516088567508697340203681338370833351859849691765613116092946413750497876044887926049573290013933211054088275031390120410825066049638978775530661565582606740096162119099398692684912421958358842629691958886400000000000000 : ℤ) s1_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 2
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 2) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 2) l * Bv LN16tab QL16 l d) =
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 2 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 2 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 2 (by norm_num) d EjTab2 SJtab2 (ej2_spec) (s2_spec)]
      have hK : ((floorTab.getD 2 0 : ℤ)) * (KjTab.getD 2 0) ≤ (10817304918974095227223282480130401980163954073329493777496275377050746659041346396001353388709367124186051816063843611384484330218273551363876093429708989101653687871000251483205714618394742925796340760804405243527394069434843162214400000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 2 (by norm_num) SJtab2 (10817304918974095227223282480130401980163954073329493777496275377050746659041346396001353388709367124186051816063843611384484330218273551363876093429708989101653687871000251483205714618394742925796340760804405243527394069434843162214400000000000000 : ℤ) s2_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 3
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 3) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 3) l * Bv LN16tab QL16 l d) =
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 3 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 3 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 3 (by norm_num) d EjTab3 SJtab3 (ej3_spec) (s3_spec)]
      have hK : ((floorTab.getD 3 0 : ℤ)) * (KjTab.getD 3 0) ≤ (4889992624729236552859543262440400379980316664429370005266880512488579994836953143227952609813599195005242721450720002124746619016090935221198721673175810255170504076546050166892246818756660077487250858720962212079630418960870828670976000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 3 (by norm_num) SJtab3 (4889992624729236552859543262440400379980316664429370005266880512488579994836953143227952609813599195005242721450720002124746619016090935221198721673175810255170504076546050166892246818756660077487250858720962212079630418960870828670976000000000000 : ℤ) s3_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 4
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 4) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 4) l * Bv LN16tab QL16 l d) =
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 4 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 4 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 4 (by norm_num) d EjTab4 SJtab4 (ej4_spec) (s4_spec)]
      have hK : ((floorTab.getD 4 0 : ℤ)) * (KjTab.getD 4 0) ≤ (2291090967020972097526189901290520880466758656304937373322751088018017095330274180032148618564461573152430440041413391994142154792654249885917737616418779488112073186769029952790843356328214056571212972004330146914828681700004181028372480000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 4 (by norm_num) SJtab4 (2291090967020972097526189901290520880466758656304937373322751088018017095330274180032148618564461573152430440041413391994142154792654249885917737616418779488112073186769029952790843356328214056571212972004330146914828681700004181028372480000000000 : ℤ) s4_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 5
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 5) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 5) l * Bv LN16tab QL16 l d) =
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 5 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 5 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 5 (by norm_num) d EjTab5 SJtab5 (ej5_spec) (s5_spec)]
      have hK : ((floorTab.getD 5 0 : ℤ)) * (KjTab.getD 5 0) ≤ (1334992351397200723554397540526420822768746223711085651770071257126454889806236803229782245931024088579540613183198195104524248239217071811058537330813605294292467839007202231191179794545477182367347417223302633809782739143200834202474905600000000 : ℤ) := by decide +kernel
      have hg := gain_ge 5 (by norm_num) SJtab5 (1334992351397200723554397540526420822768746223711085651770071257126454889806236803229782245931024088579540613183198195104524248239217071811058537330813605294292467839007202231191179794545477182367347417223302633809782739143200834202474905600000000 : ℤ) s5_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 6
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 6) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 6) l * Bv LN16tab QL16 l d) =
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 6 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 6 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 6 (by norm_num) d EjTab6 SJtab6 (ej6_spec) (s6_spec)]
      have hK : ((floorTab.getD 6 0 : ℤ)) * (KjTab.getD 6 0) ≤ (424141668661907960528849389237331639987997303407786144904201368806547345419186752383656713249306203469418396349214330165698773515352614406053771003182958001340278912208941514570424479068324347033785937445986812423268930276354131806503315701760000 : ℤ) := by decide +kernel
      have hg := gain_ge 6 (by norm_num) SJtab6 (424141668661907960528849389237331639987997303407786144904201368806547345419186752383656713249306203469418396349214330165698773515352614406053771003182958001340278912208941514570424479068324347033785937445986812423268930276354131806503315701760000 : ℤ) s6_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 7
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 7) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 7) l * Bv LN16tab QL16 l d) =
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 7 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 7 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 7 (by norm_num) d EjTab7 SJtab7 (ej7_spec) (s7_spec)]
      have hK : ((floorTab.getD 7 0 : ℤ)) * (KjTab.getD 7 0) ≤ (584080108914331927802713873704966427981035647721094164563321274403014052037939514053572743241343882529126894810442364806568803019776885549735795476883315763980278384553893946403438476881933239666200444300694494054777305954716740611351773184000000 : ℤ) := by decide +kernel
      have hg := gain_ge 7 (by norm_num) SJtab7 (584080108914331927802713873704966427981035647721094164563321274403014052037939514053572743241343882529126894810442364806568803019776885549735795476883315763980278384553893946403438476881933239666200444300694494054777305954716740611351773184000000 : ℤ) s7_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 8
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 8) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 8) l * Bv LN16tab QL16 l d) =
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 8 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 8 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 8 (by norm_num) d EjTab8 SJtab8 (ej8_spec) (s8_spec)]
      have hK : ((floorTab.getD 8 0 : ℤ)) * (KjTab.getD 8 0) ≤ (279093617480529180890369898243383349345008953053623699285504490793197534050538547274962183870449583670756722749558218449944979259664682675004918199654716944044717249254317614785558186276608619983962062906272773822302329394637791751548939796480000 : ℤ) := by decide +kernel
      have hg := gain_ge 8 (by norm_num) SJtab8 (279093617480529180890369898243383349345008953053623699285504490793197534050538547274962183870449583670756722749558218449944979259664682675004918199654716944044717249254317614785558186276608619983962062906272773822302329394637791751548939796480000 : ℤ) s8_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 9
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 16, Tcoef (6 + 9) i * Bv LN16tab QL16 i d) *
          (∑ l : Fin 16, Tcoef (6 + 9) l * Bv LN16tab QL16 l d) =
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 9 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) *
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab.getD 9 0 : ℤ) : ℝ) * QL16 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 9 (by norm_num) d EjTab9 SJtab9 (ej9_spec) (s9_spec)]
      have hK : ((floorTab.getD 9 0 : ℤ)) * (KjTab.getD 9 0) ≤ (350350952232328770953730943794864352509381703937539539662520516488084962989181124732730989743274049837589008341679059382186451803105830532334889989371880469351147857541567204492875759078261065479375638865399094987549137859519670683618523899494400 : ℤ) := by decide +kernel
      have hg := gain_ge 9 (by norm_num) SJtab9 (350350952232328770953730943794864352509381703937539539662520516488084962989181124732730989743274049837589008341679059382186451803105830532334889989371880469351147857541567204492875759078261065479375638865399094987549137859519670683618523899494400 : ℤ) s9_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
  rw [hsplit]
  have hsum_le : (∑ jj : Fin 10, (((floorTab.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) ≤
      ∑ jj : Fin 10, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 16, Tcoef (6 + jj) i * Bv LN16tab QL16 i d) *
        (∑ l : Fin 16, Tcoef (6 + jj) l * Bv LN16tab QL16 l d) :=
    Finset.sum_le_sum fun jj _ => hfloor jj
  have hfloor_sum : (∑ jj : Fin 10, (((floorTab.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) =
      ((5152241739 : ℝ)) / 10 ^ 17 := by
    rw [← Finset.sum_div]
    refine congrArg (· / 10 ^ 17) ?_
    have e1 := Finset.sum_range (fun jj => (((floorTab.getD jj 0 : ℤ) : ℝ))) (n := 10)
    rw [← e1]
    have hfr := congrArg (fun z : ℤ => (z : ℝ)) floors_range
    push_cast at hfr
    exact hfr
  have hnum : (515 : ℝ) / 10 ^ 10 ≤ ((5152241739 : ℝ)) / 10 ^ 17 := by norm_num
  exact hnum.trans (hfloor_sum ▸ hsum_le)

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
