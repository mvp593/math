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
import Submission.PublicKnausgard.Part69s10
import Submission.PublicKnausgard.Part69s11
import Submission.PublicKnausgard.Part69s12
import Submission.PublicKnausgard.Part69s13
import Submission.PublicKnausgard.Part69s14
import Submission.PublicKnausgard.Part69s15
import Submission.PublicKnausgard.Part69s16
import Submission.PublicKnausgard.Part69s17
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram–Schmidt coefficients `T[j][i]` (ℝ). -/
noncomputable def Tcoef (j i : ℕ) : ℝ :=
  (((rnumTab24.getD j []).getD i 0 : ℤ) : ℝ) / (((rdenTab24.getD j []).getD i 0 : ℤ) : ℝ)

/-- `1 / g_j` (ℝ). -/
noncomputable def invg (j : ℕ) : ℝ :=
  ((gdenTab24.getD j 0 : ℤ) : ℝ) / ((gnumTab24.getD j 0 : ℤ) : ℝ)

/-- `E24` in GS form over ℝ. -/
theorem gs24R (i l : Fin 24) :
    ((((E24num.getD i []).getD l 0 : ℤ) : ℝ) / DE24) =
      ∑ j : Fin 24, Tcoef j i * Tcoef j l * invg j := by
  have h := gs24 i i.2 l l.2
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

/-- `Bv` vectors agree on the first six rows (`LN24/QL24 = LN/QL` there). -/
theorem Bv24_eq_Bv6 (i : Fin 6) (d : ℕ) :
    Bv LN24tab QL24 i d = Bv D.cert.LN D.cert.QL i d := by
  have hQL : (D.cert.QL : ℝ) ≠ 0 := by exact_mod_cast (show D.cert.QL ≠ 0 by decide)
  have hQL24 : (QL24 : ℝ) ≠ 0 := by exact_mod_cast (show QL24 ≠ 0 by decide)
  unfold Bv
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
  have h := lnscale i i.2 a ha
  have h' : (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) / QL24 =
      (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
    rw [div_eq_div_iff hQL24 hQL]
    exact_mod_cast h
  rw [h']

/-- Trace in GS form, 16 rows. -/
theorem tr24_gs :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme24 B16.base16 D.cert).Mtap a b) =
      ∑ j : Fin 24, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d) := by
  rw [tr24_expand]
  have h1 : ∀ i l : Fin 24, (∑ j : Fin 24, Tcoef j i * Tcoef j l * invg j) *
        (∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d) =
      ∑ j : Fin 24, (Tcoef j i * Tcoef j l * invg j) *
        ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d :=
    fun i l => Finset.sum_mul _ _ _
  simp only [gs24R, h1]
  trans (∑ l : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d)
  · exact Finset.sum_comm
  trans (∑ l : Fin 24, ∑ j : Fin 24, ∑ i : Fin 24, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d)
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ j : Fin 24, ∑ l : Fin 24, ∑ i : Fin 24, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d)
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  trans (∑ i : Fin 24, ∑ l : Fin 24, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN24tab QL24 i d * Bv LN24tab QL24 l d)
  · exact Finset.sum_comm
  exact quad_expand (fun i : Fin 24 => Tcoef j i)
    (fun (i : Fin 24) (d : Fin D.cert.coords.length) => Bv LN24tab QL24 i d) (invg j)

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

theorem rden_ne : ∀ jj < 18, ∀ i < 24, ((rdenTab24.getD (6 + jj) []).getD i 0 : ℤ) ≠ 0 ∨
    ((ccoef24.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem Mj_ne : ∀ jj < 18, (MjTab24.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem ccoef_zero : ∀ jj < 18, ∀ i < 24, 7 + jj ≤ i → ((ccoef24.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem rnum6_zero : ∀ j < 6, ∀ i < 24, 6 ≤ i → ((rnumTab24.getD j []).getD i 0) = 0 := by
  decide +kernel

theorem Tcoef_ge7 (jj i : ℕ) (hjj : jj < 18) (hi : i < 24) :
    Tcoef (6 + jj) i =
      (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab24.getD jj 0 : ℤ) : ℝ) := by
  unfold Tcoef
  rcases rden_ne jj hjj i hi with hden | hc0
  · rw [div_eq_div_iff (by exact_mod_cast hden) (by exact_mod_cast Mj_ne jj hjj)]
    exact_mod_cast gs_row_scale jj hjj i hi
  · have h := gs_row_scale jj hjj i hi
    rw [hc0, zero_mul] at h
    have hM := Mj_ne jj hjj
    rw [mul_eq_zero] at h
    rcases h with h0 | h0
    · have hc0' : (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
      rw [h0, hc0']
      simp
    · exact absurd h0 hM

theorem Bv24_form (i d : ℕ) :
    Bv LN24tab QL24 i d =
      (∑ a : Fin D.cert.coords.length,
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
          ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL24 : ℝ) * 2 ^ 32) := by
  unfold Bv
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_mul_div_comm]

theorem innerE (jj a : ℕ) (hjj : jj < 18) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef24.getD jj []).getD i 0) * ((LN24tab.getD i []).getD a 0))) :
    (Finset.range 24).sum (fun i => (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ)) =
    ((E.getD a 0 : ℤ) : ℝ) := by
  have h1 : (Finset.range 24).sum (fun i => (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ)) =
      (Finset.range (7 + jj)).sum (fun i => (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ)) := by
    have hsub : Finset.range (7 + jj) ⊆ Finset.range 24 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (s₂ := Finset.range 24)]
    · intro i hi24 hine
      simp only [Finset.mem_range] at hi24 hine
      have hge : 7 + jj ≤ i := by omega
      rw [ccoef_zero jj hjj i hi24 hge]
      simp
  rw [h1, hE a ha]
  push_cast
  rfl

theorem innerE' (jj a : ℕ) (hjj : jj < 18) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef24.getD jj []).getD i 0) * ((LN24tab.getD i []).getD a 0))) :
    ((E.getD a 0 : ℤ) : ℝ) =
    (Finset.range 24).sum (fun i => (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ)) :=
  (innerE jj a hjj ha E hE).symm

theorem Btilde_ge7 (jj : ℕ) (hjj : jj < 18) (d : Fin D.cert.coords.length)
    (E : List ℤ) (S : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef24.getD jj []).getD i 0) * ((LN24tab.getD i []).getD a 0)))
    (hS : ∀ dd, dd < 249 →
      (Finset.range 249).sum (fun a => (E.getD a 0) * fint (D.cert.y1m.getD a 0) dd) =
        S.getD dd 0) :
    (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) =
      (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32) := by
  have hd : (d : ℕ) < 249 := MT.coords_len ▸ d.2
  have hM : ((MjTab24.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL24 : ℝ) ≠ 0 := by exact_mod_cast (show QL24 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hstep : ∀ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d =
      ((((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) /
        (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
        (∑ a : Fin D.cert.coords.length,
          (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
    intro i
    have hT := Tcoef_ge7 jj (i : ℕ) hjj i.2
    rw [hT, Bv24_form]
    have hring : ((((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab24.getD jj 0 : ℤ) : ℝ)) *
        ((∑ a : Fin D.cert.coords.length,
          (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL24 : ℝ) * 2 ^ 32)) =
        (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
          (∑ a : Fin D.cert.coords.length,
            (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) /
          (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32) := by ring
    rw [hring]
    have hm := Finset.mul_sum (s := (Finset.univ : Finset (Fin D.cert.coords.length)))
      (f := fun a : Fin D.cert.coords.length =>
        (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) * ((fint (D.cert.y1m.getD a 0) d : ℝ)))
      (a := (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ))
    rw [hm, Finset.sum_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  calc (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d)
      = ∑ i : Fin 24, ((((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) /
          (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          (∑ a : Fin D.cert.coords.length,
            (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ∑ a : Fin D.cert.coords.length, ∑ i : Fin 24,
          ((((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) /
            (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
            ((((LN24tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ a : Fin D.cert.coords.length,
          ((((E.getD a 0 : ℤ) : ℝ)) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ)))) /
          (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
        have hE' := innerE' jj a hjj ha E hE
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => (((ccoef24.getD jj []).getD i 0 : ℤ) : ℝ) *
            (((LN24tab.getD i []).getD a 0 : ℤ) : ℝ)) 24] at hE'
        rw [hE', Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32) := by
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

/-- The first-six inner `B̃` sums over `Fin 24` (LN24) equal those over `Fin 6` (LN). -/
theorem Btilde_lt6 (j : Fin 6) (d : Fin D.cert.coords.length) :
    (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) =
      ∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d := by
  have hj : (j : ℕ) < 6 := j.2
  rw [Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv LN24tab QL24 i d) 24,
    Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv D.cert.LN D.cert.QL i d) 6]
  have hsub : Finset.range 6 ⊆ Finset.range 24 := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hi6 : i < 6 := hi
    have hBv := Bv24_eq_Bv6 ⟨i, hi6⟩ (d : ℕ)
    rw [hBv]
  · intro i hi24 hine
    simp only [Finset.mem_range] at hi24 hine
    have hge : 6 ≤ i := by omega
    have hz : ((rnumTab24.getD (j : ℕ) []).getD i 0) = 0 := rnum6_zero (j : ℕ) hj i hi24 hge
    unfold Tcoef
    rw [hz]
    simp

theorem gnum_ne : ∀ jj < 18, (gnumTab24.getD (6 + jj) 0 : ℤ) ≠ 0 := by decide +kernel
theorem Nj_ne : ∀ jj < 18, (NjTab24.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem Mj_pos : ∀ jj < 18, 0 < (MjTab24.getD jj 0 : ℤ) := by decide +kernel
theorem Nj_nonneg : ∀ jj < 18, 0 ≤ (NjTab24.getD jj 0 : ℤ) := by decide +kernel

theorem gain_ge (jj : ℕ) (hjj : jj < 18) (S : List ℤ) (sumS2 : ℤ)
    (hsum2 : (Finset.range 249).sum (fun d => (S.getD d 0) * (S.getD d 0)) = sumS2)
    (hK : (floorTab24.getD jj 0 : ℤ) * (KjTab24.getD jj 0) ≤ sumS2) :
    (((floorTab24.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) := by
  have hM : ((MjTab24.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL24 : ℝ) ≠ 0 := by exact_mod_cast (show QL24 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hgnum : ((gnumTab24.getD (6 + jj) 0 : ℤ) : ℝ) ≠ 0 := by
    have : (gnumTab24.getD (6 + jj) 0 : ℤ) ≠ 0 := gnum_ne jj hjj
    exact_mod_cast this
  have hN : ((NjTab24.getD jj 0 : ℤ) : ℝ) ≠ 0 := by
    have : (NjTab24.getD jj 0 : ℤ) ≠ 0 := Nj_ne jj hjj
    exact_mod_cast this
  have hinvg : invg (6 + jj) = ((NjTab24.getD jj 0 : ℤ) : ℝ) := by
    unfold invg
    rw [div_eq_iff hgnum]
    have h := invg_int jj hjj
    have h' : ((gdenTab24.getD (6 + jj) 0 : ℤ) : ℝ) =
        ((NjTab24.getD jj 0 : ℤ) : ℝ) * ((gnumTab24.getD (6 + jj) 0 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact h'
  have hgain_eq : invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) =
      ((NjTab24.getD jj 0 : ℤ) : ℝ) * ((sumS2 : ℝ)) /
        (((MjTab24.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL24 : ℝ) ^ 2 * 2 ^ 64) := by
    rw [hinvg]
    have hterm : ∀ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD jj 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) =
        (((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) /
          (((MjTab24.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL24 : ℝ) ^ 2 * 2 ^ 64) := by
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
  have hkR : ((NjTab24.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 * ((KjTab24.getD jj 0 : ℤ) : ℝ) =
      ((MjTab24.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL24 : ℝ) ^ 2 * 2 ^ 64 := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at h'
    have h17 : (10 : ℝ) ^ 17 = 100000000000000000 := by norm_num
    have h64 : (2 : ℝ) ^ 64 = 18446744073709551616 := by norm_num
    rw [h17, h64]
    exact h'
  have hle : ((floorTab24.getD jj 0 : ℤ) : ℝ) * ((KjTab24.getD jj 0 : ℤ) : ℝ) ≤
      ((sumS2 : ℝ)) := by exact_mod_cast hK
  have hpos10 : (0 : ℝ) < 10 ^ 17 := by norm_num
  have hposD : (0 : ℝ) < ((MjTab24.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL24 : ℝ) ^ 2 * 2 ^ 64 := by
    have hM' : (0 : ℝ) < ((MjTab24.getD jj 0 : ℤ) : ℝ) := by
      have : 0 < (MjTab24.getD jj 0 : ℤ) := Mj_pos jj hjj
      exact_mod_cast this
    have hQ' : (0 : ℝ) < (QL24 : ℝ) := by
      have : 0 < (QL24 : ℤ) := by decide
      exact_mod_cast this
    positivity
  have hNpos : (0 : ℝ) ≤ ((NjTab24.getD jj 0 : ℤ) : ℝ) := by
    have : 0 ≤ (NjTab24.getD jj 0 : ℤ) := Nj_nonneg jj hjj
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos10 hposD]
  have hscale : ((floorTab24.getD jj 0 : ℤ) : ℝ) *
        (((MjTab24.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL24 : ℝ) ^ 2 * 2 ^ 64) =
      ((floorTab24.getD jj 0 : ℤ) : ℝ) * ((NjTab24.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 *
        ((KjTab24.getD jj 0 : ℤ) : ℝ) := by rw [← hkR]; ring
  rw [hscale]
  have := mul_le_mul_of_nonneg_left hle
    (show (0 : ℝ) ≤ ((NjTab24.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 from
      mul_nonneg hNpos (by norm_num))
  linarith [this]

theorem tr24_eq_tr6_add (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme24 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) =
      ∑ jj : Fin 18, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d) := by
  have e24 := tr24_gs
  have e6 := tr6_gs hc hs hm
  rw [e24, e6]
  have h24 : (∑ j : Fin 24, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d)) =
      (Finset.range 24).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d)) := by
    have e1 := Finset.sum_range (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d)) (n := 24)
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
  rw [h24, h6, ← Finset.sum_range_add_sum_Ico _ (show 6 ≤ 24 by norm_num),
    Finset.sum_Ico_eq_sum_range]
  have hfirst : (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d)) =
      (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hj6 : j < 6 := hj
    have hBt : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv LN24tab QL24 i d) =
          ∑ i : Fin 6, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv D.cert.LN D.cert.QL i d :=
      fun d => Btilde_lt6 ⟨j, hj6⟩ d
    have hgoal : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef j i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef j l * Bv LN24tab QL24 l d) =
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
          (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d) := by
      intro d
      rw [hBt d]
    rw [congrArg (HMul.hMul (invg j)) (Finset.sum_congr rfl (fun d _ => hgoal d))]
  rw [hfirst]
  have hsecond : (Finset.range (24 - 6)).sum
      (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d)) =
      ∑ jj : Fin 18, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d) := by
    have e1 := Finset.sum_range (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d)) (n := 18)
    exact e1.symm
  rw [hsecond]
  ring

theorem hgain_thm (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    ((5231302138 : ℝ)) / 10 ^ 17 ≤
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme24 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) := by
  have hsplit := tr24_eq_tr6_add hc hs hm
  have hfloor : ∀ jj : Fin 18, (((floorTab24.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d) := by
    intro jj
    have hjj : (jj : ℕ) < 18 := jj.2
    interval_cases h : (jj : ℕ)
    · -- jj = 0
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 0) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 0) l * Bv LN24tab QL24 l d) =
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 0 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 0 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 0 (by norm_num) d EjTab0 SJtab0 (ej0_spec) (s0_spec)]
      have hK : ((floorTab24.getD 0 0 : ℤ)) * (KjTab24.getD 0 0) ≤ (40574849714610117883176950543869833545788581311192500075932657329001097614377161933072529120733534777253851873655009428219779553339767932157858402200750162082186592360711189264707950611497896594017669069625795289159185684477415109427200000000000000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 0 (by norm_num) SJtab0 (40574849714610117883176950543869833545788581311192500075932657329001097614377161933072529120733534777253851873655009428219779553339767932157858402200750162082186592360711189264707950611497896594017669069625795289159185684477415109427200000000000000000000000000000000000000 : ℤ) s0_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 1
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 1) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 1) l * Bv LN24tab QL24 l d) =
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 1 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 1 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 1 (by norm_num) d EjTab1 SJtab1 (ej1_spec) (s1_spec)]
      have hK : ((floorTab24.getD 1 0 : ℤ)) * (KjTab24.getD 1 0) ≤ (12458944207845937350516071345680369986607664947983373162115804678552273292834960911385935436400562461583172275439796226308875694378026092721733944210627898538217214157608982534050110330260190794027605867735161089552168813954795176156200960000000000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 1 (by norm_num) SJtab1 (12458944207845937350516071345680369986607664947983373162115804678552273292834960911385935436400562461583172275439796226308875694378026092721733944210627898538217214157608982534050110330260190794027605867735161089552168813954795176156200960000000000000000000000000000000000 : ℤ) s1_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 2
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 2) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 2) l * Bv LN24tab QL24 l d) =
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 2 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 2 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 2 (by norm_num) d EjTab2 SJtab2 (ej2_spec) (s2_spec)]
      have hK : ((floorTab24.getD 2 0 : ℤ)) * (KjTab24.getD 2 0) ≤ (3916699547096802112004260623756278992599903223160464514954333933860298184776345447468928260191865763689367192826820122768935796181700961329492808850756332910370194598157456580533235660316872251717973347525584466905066260687884223156060160000000000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 2 (by norm_num) SJtab2 (3916699547096802112004260623756278992599903223160464514954333933860298184776345447468928260191865763689367192826820122768935796181700961329492808850756332910370194598157456580533235660316872251717973347525584466905066260687884223156060160000000000000000000000000000000000 : ℤ) s2_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 3
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 3) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 3) l * Bv LN24tab QL24 l d) =
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 3 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 3 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 3 (by norm_num) d EjTab3 SJtab3 (ej3_spec) (s3_spec)]
      have hK : ((floorTab24.getD 3 0 : ℤ)) * (KjTab24.getD 3 0) ≤ (1770554869447104770069540146421690338677373027010975564938779506124733953127795595332116591636523132294013992116832445000935479547914334836765230068327795555750597076102464322143619674890309012715442114876004955776590468553049539489457766400000000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 3 (by norm_num) SJtab3 (1770554869447104770069540146421690338677373027010975564938779506124733953127795595332116591636523132294013992116832445000935479547914334836765230068327795555750597076102464322143619674890309012715442114876004955776590468553049539489457766400000000000000000000000000000000 : ℤ) s3_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 4
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 4) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 4) l * Bv LN24tab QL24 l d) =
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 4 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 4 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 4 (by norm_num) d EjTab4 SJtab4 (ej4_spec) (s4_spec)]
      have hK : ((floorTab24.getD 4 0 : ℤ)) * (KjTab24.getD 4 0) ≤ (829551817213603789845559519676122975547459388837001790263859408254953033587250277450054857579959438368748811905819464578814971211060960825457314833607486966247341386991292031311493307596970722282105159051691606577705688286591469308946153472000000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 4 (by norm_num) SJtab4 (829551817213603789845559519676122975547459388837001790263859408254953033587250277450054857579959438368748811905819464578814971211060960825457314833607486966247341386991292031311493307596970722282105159051691606577705688286591469308946153472000000000000000000000000000000 : ℤ) s4_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 5
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 5) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 5) l * Bv LN24tab QL24 l d) =
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 5 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 5 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 5 (by norm_num) d EjTab5 SJtab5 (ej5_spec) (s5_spec)]
      have hK : ((floorTab24.getD 5 0 : ℤ)) * (KjTab24.getD 5 0) ≤ (483370301314479620795917145615549387469501334467290527446123331855133020718558050196335135313317659042116567469398941370003588885462140024214278965999128220135757728419150491316152078857721573655843514642037516090389401496820191349366943907840000000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 5 (by norm_num) SJtab5 (483370301314479620795917145615549387469501334467290527446123331855133020718558050196335135313317659042116567469398941370003588885462140024214278965999128220135757728419150491316152078857721573655843514642037516090389401496820191349366943907840000000000000000000000000000 : ℤ) s5_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 6
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 6) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 6) l * Bv LN24tab QL24 l d) =
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 6 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 6 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 6 (by norm_num) d EjTab6 SJtab6 (ej6_spec) (s6_spec)]
      have hK : ((floorTab24.getD 6 0 : ℤ)) * (KjTab24.getD 6 0) ≤ (153572030556251260187938971845884447556351648874523825279213865535697585381151013756188601238661463107963125477037913140258254568921329209628391233956032888477195569668378558065468208234323118547314321596771861612221473392651937517899022507966464000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 6 (by norm_num) SJtab6 (153572030556251260187938971845884447556351648874523825279213865535697585381151013756188601238661463107963125477037913140258254568921329209628391233956032888477195569668378558065468208234323118547314321596771861612221473392651937517899022507966464000000000000000000000000 : ℤ) s6_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 7
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 7) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 7) l * Bv LN24tab QL24 l d) =
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 7 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 7 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 7 (by norm_num) d EjTab7 SJtab7 (ej7_spec) (s7_spec)]
      have hK : ((floorTab24.getD 7 0 : ℤ)) * (KjTab24.getD 7 0) ≤ (211482094217417622851808843186122378481080989360470230493533263576093576088212305253017268450721865679328422952468468714438249968161895013448786793561366262548765300010861074907429635904007905365337439696132190400080955648781102648628753308057600000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 7 (by norm_num) SJtab7 (211482094217417622851808843186122378481080989360470230493533263576093576088212305253017268450721865679328422952468468714438249968161895013448786793561366262548765300010861074907429635904007905365337439696132190400080955648781102648628753308057600000000000000000000000000 : ℤ) s7_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 8
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 8) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 8) l * Bv LN24tab QL24 l d) =
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 8 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 8 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 8 (by norm_num) d EjTab8 SJtab8 (ej8_spec) (s8_spec)]
      have hK : ((floorTab24.getD 8 0 : ℤ)) * (KjTab24.getD 8 0) ≤ (101053437373869274218440253172892976428532917056848648675330789060645174689885553215668997544233568227927812920130079532286636094876638989043663576200534750611794125562723801199997445813123852546685092061158513474033412139108095503818874863747072000000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 8 (by norm_num) SJtab8 (101053437373869274218440253172892976428532917056848648675330789060645174689885553215668997544233568227927812920130079532286636094876638989043663576200534750611794125562723801199997445813123852546685092061158513474033412139108095503818874863747072000000000000000000000000 : ℤ) s8_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 9
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 9) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 9) l * Bv LN24tab QL24 l d) =
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 9 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 9 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 9 (by norm_num) d EjTab9 SJtab9 (ej9_spec) (s9_spec)]
      have hK : ((floorTab24.getD 9 0 : ℤ)) * (KjTab24.getD 9 0) ≤ (126854094084595303118809660892788619811410232805754590643177985809630354629828069065744112394753678086080741593865958684586299449017930627234327907223502173300700788580655588087701665668383998128739123543804942497333033644891050433034525322940252160000000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 9 (by norm_num) SJtab9 (126854094084595303118809660892788619811410232805754590643177985809630354629828069065744112394753678086080741593865958684586299449017930627234327907223502173300700788580655588087701665668383998128739123543804942497333033644891050433034525322940252160000000000000000000000 : ℤ) s9_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 10
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 10) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 10) l * Bv LN24tab QL24 l d) =
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 10 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 10 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 10 (by norm_num) d EjTab10 SJtab10 (ej10_spec) (s10_spec)]
      have hK : ((floorTab24.getD 10 0 : ℤ)) * (KjTab24.getD 10 0) ≤ (17323688882023498302787562533754475679882877694864882632388940567386902733542347723271799013623606894405523177870320450122762639977434120189472800466614290780344675940786140809855912912388252665720414940980271130254312102170004993080725089199692185600000000000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 10 (by norm_num) SJtab10 (17323688882023498302787562533754475679882877694864882632388940567386902733542347723271799013623606894405523177870320450122762639977434120189472800466614290780344675940786140809855912912388252665720414940980271130254312102170004993080725089199692185600000000000000000000 : ℤ) s10_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 11
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 11) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 11) l * Bv LN24tab QL24 l d) =
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 11 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 11 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 11 (by norm_num) d EjTab11 SJtab11 (ej11_spec) (s11_spec)]
      have hK : ((floorTab24.getD 11 0 : ℤ)) * (KjTab24.getD 11 0) ≤ (21111419652868265792250340033646128153793101277530304016310397688781886232671926513041809457866247835002869037975685194538328970201670311389867511238951357767311935056836622204084259674358975987137827587375005692707833079308611688451667067406607711836569600000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 11 (by norm_num) SJtab11 (21111419652868265792250340033646128153793101277530304016310397688781886232671926513041809457866247835002869037975685194538328970201670311389867511238951357767311935056836622204084259674358975987137827587375005692707833079308611688451667067406607711836569600000000000000 : ℤ) s11_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 12
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 12) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 12) l * Bv LN24tab QL24 l d) =
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 12 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 12 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 12 (by norm_num) d EjTab12 SJtab12 (ej12_spec) (s12_spec)]
      have hK : ((floorTab24.getD 12 0 : ℤ)) * (KjTab24.getD 12 0) ≤ (60370678299798304124673808005213373668687620984356568908939313989157032021927651604700588242840920108674507936915208516864855698157551043504116652409188580404880739133942786343453345640413311596820236157851177564462250562782827089540648936889665931391795200000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 12 (by norm_num) SJtab12 (60370678299798304124673808005213373668687620984356568908939313989157032021927651604700588242840920108674507936915208516864855698157551043504116652409188580404880739133942786343453345640413311596820236157851177564462250562782827089540648936889665931391795200000000000000 : ℤ) s12_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 13
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 13) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 13) l * Bv LN24tab QL24 l d) =
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 13 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 13 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 13 (by norm_num) d EjTab13 SJtab13 (ej13_spec) (s13_spec)]
      have hK : ((floorTab24.getD 13 0 : ℤ)) * (KjTab24.getD 13 0) ≤ (64214710933329198409641558032024722322197327668210004257404544919284756534163435821310759341368792724587003000834130789857076181525060874730591594562344371220042432656467736912675111937762584041180254982332904550870095242527516900864146439111087117140230144000000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 13 (by norm_num) SJtab13 (64214710933329198409641558032024722322197327668210004257404544919284756534163435821310759341368792724587003000834130789857076181525060874730591594562344371220042432656467736912675111937762584041180254982332904550870095242527516900864146439111087117140230144000000000000 : ℤ) s13_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 14
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 14) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 14) l * Bv LN24tab QL24 l d) =
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 14 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 14 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 14 (by norm_num) d EjTab14 SJtab14 (ej14_spec) (s14_spec)]
      have hK : ((floorTab24.getD 14 0 : ℤ)) * (KjTab24.getD 14 0) ≤ (18786952068547761529988622513841639892535164151274576428748489848668954779630792988538693722225441263818542537342810691326963552083450248894005395903251572702601393679698252194130088029491126208805196547960326033946575294898771712721854225679081335916813352960000000000 : ℤ) := by decide +kernel
      have hg := gain_ge 14 (by norm_num) SJtab14 (18786952068547761529988622513841639892535164151274576428748489848668954779630792988538693722225441263818542537342810691326963552083450248894005395903251572702601393679698252194130088029491126208805196547960326033946575294898771712721854225679081335916813352960000000000 : ℤ) s14_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 15
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 15) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 15) l * Bv LN24tab QL24 l d) =
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 15 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 15 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 15 (by norm_num) d EjTab15 SJtab15 (ej15_spec) (s15_spec)]
      have hK : ((floorTab24.getD 15 0 : ℤ)) * (KjTab24.getD 15 0) ≤ (3290799802673003508528656686311219972571903276424552149291644172859861724563555238627375776688466189590989066028424780611289371602492108472229316707695432387962916926030402076333609907822807464674554299314892657414195851615549519292916554747363930182909322854400000000 : ℤ) := by decide +kernel
      have hg := gain_ge 15 (by norm_num) SJtab15 (3290799802673003508528656686311219972571903276424552149291644172859861724563555238627375776688466189590989066028424780611289371602492108472229316707695432387962916926030402076333609907822807464674554299314892657414195851615549519292916554747363930182909322854400000000 : ℤ) s15_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 16
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 16) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 16) l * Bv LN24tab QL24 l d) =
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 16 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 16 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 16 (by norm_num) d EjTab16 SJtab16 (ej16_spec) (s16_spec)]
      have hK : ((floorTab24.getD 16 0 : ℤ)) * (KjTab24.getD 16 0) ≤ (34538805847223530433707796848412921009352940824671322148092531914300184677571984340178910113126669430931861411543010613427761305736522552669080879359994637314076774590922363597069832242361905736105318479365208506127029840202185822152854870755603764884330284297748480000 : ℤ) := by decide +kernel
      have hg := gain_ge 16 (by norm_num) SJtab16 (34538805847223530433707796848412921009352940824671322148092531914300184677571984340178910113126669430931861411543010613427761305736522552669080879359994637314076774590922363597069832242361905736105318479365208506127029840202185822152854870755603764884330284297748480000 : ℤ) s16_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 17
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 24, Tcoef (6 + 17) i * Bv LN24tab QL24 i d) *
          (∑ l : Fin 24, Tcoef (6 + 17) l * Bv LN24tab QL24 l d) =
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 17 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) *
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab24.getD 17 0 : ℤ) : ℝ) * QL24 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 17 (by norm_num) d EjTab17 SJtab17 (ej17_spec) (s17_spec)]
      have hK : ((floorTab24.getD 17 0 : ℤ)) * (KjTab24.getD 17 0) ≤ (99461900352457386673522130337540465911949774064732043643710840764955304704411872845925340475396202451608557121268206207848562199884301306372561430074228755985875492678960160680166379081450531274060165116518024742560285666830060884385353656581028750410311188443299840000 : ℤ) := by decide +kernel
      have hg := gain_ge 17 (by norm_num) SJtab17 (99461900352457386673522130337540465911949774064732043643710840764955304704411872845925340475396202451608557121268206207848562199884301306372561430074228755985875492678960160680166379081450531274060165116518024742560285666830060884385353656581028750410311188443299840000 : ℤ) s17_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
  rw [hsplit]
  have hsum_le : (∑ jj : Fin 18, (((floorTab24.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) ≤
      ∑ jj : Fin 18, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 24, Tcoef (6 + jj) i * Bv LN24tab QL24 i d) *
        (∑ l : Fin 24, Tcoef (6 + jj) l * Bv LN24tab QL24 l d) :=
    Finset.sum_le_sum fun jj _ => hfloor jj
  have hfloor_sum : (∑ jj : Fin 18, (((floorTab24.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) =
      ((5231302138 : ℝ)) / 10 ^ 17 := by
    rw [← Finset.sum_div]
    refine congrArg (· / 10 ^ 17) ?_
    have e1 := Finset.sum_range (fun jj => (((floorTab24.getD jj 0 : ℤ) : ℝ))) (n := 18)
    rw [← e1]
    have hfr := congrArg (fun z : ℤ => (z : ℝ)) floors_range
    push_cast at hfr
    exact hfr
  exact hfloor_sum ▸ hsum_le

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
