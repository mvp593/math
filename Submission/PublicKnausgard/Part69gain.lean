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
import Submission.PublicKnausgard.Part69s18
import Submission.PublicKnausgard.Part69s19
import Submission.PublicKnausgard.Part69s20
import Submission.PublicKnausgard.Part69s21
import Submission.PublicKnausgard.Part69s22
import Submission.PublicKnausgard.Part69s23
import Submission.PublicKnausgard.Part69s24
import Submission.PublicKnausgard.Part69s25
import Submission.PublicKnausgard.Part69s26
import Submission.PublicKnausgard.Part69s27
import Submission.PublicKnausgard.Part69s28
import Submission.PublicKnausgard.Part69s29
import Submission.PublicKnausgard.Part69s30
import Submission.PublicKnausgard.Part69s31
import Submission.PublicKnausgard.Part69s32
import Submission.PublicKnausgard.Part69s33
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram–Schmidt coefficients `T[j][i]` (ℝ). -/
noncomputable def Tcoef (j i : ℕ) : ℝ :=
  (((rnumTab32.getD j []).getD i 0 : ℤ) : ℝ) / (((rdenTab32.getD j []).getD i 0 : ℤ) : ℝ)

/-- `1 / g_j` (ℝ). -/
noncomputable def invg (j : ℕ) : ℝ :=
  ((gdenTab32.getD j 0 : ℤ) : ℝ) / ((gnumTab32.getD j 0 : ℤ) : ℝ)

/-- `E32` in GS form over ℝ. -/
theorem gs32R (i l : Fin 40) :
    ((((E32num.getD i []).getD l 0 : ℤ) : ℝ) / DE32) =
      ∑ j : Fin 40, Tcoef j i * Tcoef j l * invg j := by
  have h := gs32 i i.2 l l.2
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

/-- `Bv` vectors agree on the first six rows (`LN32/QL32 = LN/QL` there). -/
theorem Bv32_eq_Bv6 (i : Fin 6) (d : ℕ) :
    Bv LN32tab QL32 i d = Bv D.cert.LN D.cert.QL i d := by
  have hQL : (D.cert.QL : ℝ) ≠ 0 := by exact_mod_cast (show D.cert.QL ≠ 0 by decide)
  have hQL32 : (QL32 : ℝ) ≠ 0 := by exact_mod_cast (show QL32 ≠ 0 by decide)
  unfold Bv
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
  have h := lnscale i i.2 a ha
  have h' : (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) / QL32 =
      (((D.cert.LN.getD i []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
    rw [div_eq_div_iff hQL32 hQL]
    exact_mod_cast h
  rw [h']

/-- Trace in GS form, 16 rows. -/
theorem tr32_gs :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme32 B16.base16 D.cert).Mtap a b) =
      ∑ j : Fin 40, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d) := by
  rw [tr32_expand]
  have h1 : ∀ i l : Fin 40, (∑ j : Fin 40, Tcoef j i * Tcoef j l * invg j) *
        (∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d) =
      ∑ j : Fin 40, (Tcoef j i * Tcoef j l * invg j) *
        ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d :=
    fun i l => Finset.sum_mul _ _ _
  simp only [gs32R, h1]
  trans (∑ l : Fin 40, ∑ i : Fin 40, ∑ j : Fin 40, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  trans (∑ l : Fin 40, ∑ j : Fin 40, ∑ i : Fin 40, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ j : Fin 40, ∑ l : Fin 40, ∑ i : Fin 40, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  trans (∑ i : Fin 40, ∑ l : Fin 40, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  exact quad_expand (fun i : Fin 40 => Tcoef j i)
    (fun (i : Fin 40) (d : Fin D.cert.coords.length) => Bv LN32tab QL32 i d) (invg j)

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

theorem rden_ne : ∀ jj < 34, ∀ i < 40, ((rdenTab32.getD (6 + jj) []).getD i 0 : ℤ) ≠ 0 ∨
    ((ccoef32.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem Mj_ne : ∀ jj < 34, (MjTab32.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem ccoef_zero : ∀ jj < 34, ∀ i < 40, 7 + jj ≤ i → ((ccoef32.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem rnum6_zero : ∀ j < 6, ∀ i < 40, 6 ≤ i → ((rnumTab32.getD j []).getD i 0) = 0 := by
  decide +kernel

theorem Tcoef_ge7 (jj i : ℕ) (hjj : jj < 34) (hi : i < 40) :
    Tcoef (6 + jj) i =
      (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab32.getD jj 0 : ℤ) : ℝ) := by
  unfold Tcoef
  rcases rden_ne jj hjj i hi with hden | hc0
  · rw [div_eq_div_iff (by exact_mod_cast hden) (by exact_mod_cast Mj_ne jj hjj)]
    exact_mod_cast gs_row_scale jj hjj i hi
  · have h := gs_row_scale jj hjj i hi
    rw [hc0, zero_mul] at h
    have hM := Mj_ne jj hjj
    rw [mul_eq_zero] at h
    rcases h with h0 | h0
    · have hc0' : (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
      rw [h0, hc0']
      simp
    · exact absurd h0 hM

theorem Bv32_form (i d : ℕ) :
    Bv LN32tab QL32 i d =
      (∑ a : Fin D.cert.coords.length,
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
          ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL32 : ℝ) * 2 ^ 32) := by
  unfold Bv
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_mul_div_comm]

theorem innerE (jj a : ℕ) (hjj : jj < 34) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0))) :
    (Finset.range 40).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) =
    ((E.getD a 0 : ℤ) : ℝ) := by
  have h1 : (Finset.range 40).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) =
      (Finset.range (7 + jj)).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) := by
    have hsub : Finset.range (7 + jj) ⊆ Finset.range 40 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (s₂ := Finset.range 40)]
    · intro i hi32 hine
      simp only [Finset.mem_range] at hi32 hine
      have hge : 7 + jj ≤ i := by omega
      rw [ccoef_zero jj hjj i hi32 hge]
      simp
  rw [h1, hE a ha]
  push_cast
  rfl

theorem innerE' (jj a : ℕ) (hjj : jj < 34) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0))) :
    ((E.getD a 0 : ℤ) : ℝ) =
    (Finset.range 40).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) :=
  (innerE jj a hjj ha E hE).symm

theorem Btilde_ge7 (jj : ℕ) (hjj : jj < 34) (d : Fin D.cert.coords.length)
    (E : List ℤ) (S : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0)))
    (hS : ∀ dd, dd < 249 →
      (Finset.range 249).sum (fun a => (E.getD a 0) * fint (D.cert.y1m.getD a 0) dd) =
        S.getD dd 0) :
    (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) =
      (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32) := by
  have hd : (d : ℕ) < 249 := MT.coords_len ▸ d.2
  have hM : ((MjTab32.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL32 : ℝ) ≠ 0 := by exact_mod_cast (show QL32 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hstep : ∀ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d =
      ((((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) /
        (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
        (∑ a : Fin D.cert.coords.length,
          (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
    intro i
    have hT := Tcoef_ge7 jj (i : ℕ) hjj i.2
    rw [hT, Bv32_form]
    have hring : ((((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) / ((MjTab32.getD jj 0 : ℤ) : ℝ)) *
        ((∑ a : Fin D.cert.coords.length,
          (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ))) / ((QL32 : ℝ) * 2 ^ 32)) =
        (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
          (∑ a : Fin D.cert.coords.length,
            (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) /
          (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32) := by ring
    rw [hring]
    have hm := Finset.mul_sum (s := (Finset.univ : Finset (Fin D.cert.coords.length)))
      (f := fun a : Fin D.cert.coords.length =>
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) * ((fint (D.cert.y1m.getD a 0) d : ℝ)))
      (a := (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ))
    rw [hm, Finset.sum_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  calc (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d)
      = ∑ i : Fin 40, ((((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) /
          (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          (∑ a : Fin D.cert.coords.length,
            (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ∑ a : Fin D.cert.coords.length, ∑ i : Fin 40,
          ((((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) /
            (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
            ((((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ a : Fin D.cert.coords.length,
          ((((E.getD a 0 : ℤ) : ℝ)) *
            ((fint (D.cert.y1m.getD a 0) d : ℝ)))) /
          (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (a : ℕ) < 249 := MT.coords_len ▸ a.2
        have hE' := innerE' jj a hjj ha E hE
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
            (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) 40] at hE'
        rw [hE', Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32) := by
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

/-- The first-six inner `B̃` sums over `Fin 40` (LN32) equal those over `Fin 6` (LN). -/
theorem Btilde_lt6 (j : Fin 6) (d : Fin D.cert.coords.length) :
    (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) =
      ∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d := by
  have hj : (j : ℕ) < 6 := j.2
  rw [Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv LN32tab QL32 i d) 40,
    Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv D.cert.LN D.cert.QL i d) 6]
  have hsub : Finset.range 6 ⊆ Finset.range 40 := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hi6 : i < 6 := hi
    have hBv := Bv32_eq_Bv6 ⟨i, hi6⟩ (d : ℕ)
    rw [hBv]
  · intro i hi32 hine
    simp only [Finset.mem_range] at hi32 hine
    have hge : 6 ≤ i := by omega
    have hz : ((rnumTab32.getD (j : ℕ) []).getD i 0) = 0 := rnum6_zero (j : ℕ) hj i hi32 hge
    unfold Tcoef
    rw [hz]
    simp

theorem gnum_ne : ∀ jj < 34, (gnumTab32.getD (6 + jj) 0 : ℤ) ≠ 0 := by decide +kernel
theorem Nj_ne : ∀ jj < 34, (NjTab32.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem Mj_pos : ∀ jj < 34, 0 < (MjTab32.getD jj 0 : ℤ) := by decide +kernel
theorem Nj_nonneg : ∀ jj < 34, 0 ≤ (NjTab32.getD jj 0 : ℤ) := by decide +kernel

theorem gain_ge (jj : ℕ) (hjj : jj < 34) (S : List ℤ) (sumS2 : ℤ)
    (hsum2 : (Finset.range 249).sum (fun d => (S.getD d 0) * (S.getD d 0)) = sumS2)
    (hK : (floorTab32.getD jj 0 : ℤ) *
        ((MjTab32.getD jj 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤
      (NjTab32.getD jj 0 : ℤ) * sumS2 * 10 ^ 17) :
    (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) := by
  have hM : ((MjTab32.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL32 : ℝ) ≠ 0 := by exact_mod_cast (show QL32 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hgnum : ((gnumTab32.getD (6 + jj) 0 : ℤ) : ℝ) ≠ 0 := by
    have : (gnumTab32.getD (6 + jj) 0 : ℤ) ≠ 0 := gnum_ne jj hjj
    exact_mod_cast this
  have hN : ((NjTab32.getD jj 0 : ℤ) : ℝ) ≠ 0 := by
    have : (NjTab32.getD jj 0 : ℤ) ≠ 0 := Nj_ne jj hjj
    exact_mod_cast this
  have hinvg : invg (6 + jj) = ((NjTab32.getD jj 0 : ℤ) : ℝ) := by
    unfold invg
    rw [div_eq_iff hgnum]
    have h := invg_int jj hjj
    have h' : ((gdenTab32.getD (6 + jj) 0 : ℤ) : ℝ) =
        ((NjTab32.getD jj 0 : ℤ) : ℝ) * ((gnumTab32.getD (6 + jj) 0 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact h'
  have hgain_eq : invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) =
      ((NjTab32.getD jj 0 : ℤ) : ℝ) * ((sumS2 : ℝ)) /
        (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := by
    rw [hinvg]
    have hterm : ∀ d : Fin D.cert.coords.length,
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
        ((((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) =
        (((S.getD d 0 : ℤ) : ℝ) * ((S.getD d 0 : ℤ) : ℝ)) /
          (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := by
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
  have hkR : ((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 * ((KjTab32.getD jj 0 : ℤ) : ℝ) ≤
      ((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64 := by
    have h' : (((NjTab32.getD jj 0 : ℤ) * 10 ^ 17 * (KjTab32.getD jj 0) : ℤ) : ℝ) ≤
        ((((MjTab32.getD jj 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64 : ℤ)) : ℝ) := by
      exact_mod_cast hk
    push_cast at h'
    have h17 : (100000000000000000 : ℝ) = 10 ^ 17 := by norm_num
    have h64 : (18446744073709551616 : ℝ) = 2 ^ 64 := by norm_num
    rw [h17, h64] at h'
    exact h'
  have hle : ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) ≤
      ((sumS2 : ℝ)) := by
    -- follows from hKexact via Kj bound? Not needed anymore; keep a true consequence:
    -- floor*K ≤ floor*exactK = floor*D/(N*10^17) ≤ sumS2 (needs hkR+pos). Prove via calc below.
    have hKle := kj_spec jj hjj
    have h1 : ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 *
          ((KjTab32.getD jj 0 : ℤ) : ℝ) ≤
        ((floorTab32.getD jj 0 : ℤ) : ℝ) *
          (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := by
      have hF0 : (0 : ℝ) ≤ ((floorTab32.getD jj 0 : ℤ) : ℝ) := by
        have hf0 : (0 : ℤ) ≤ (floorTab32.getD jj 0 : ℤ) := Int.natCast_nonneg _
        exact_mod_cast hf0
      have hmul := mul_le_mul_of_nonneg_left hkR hF0
      calc ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 *
              ((KjTab32.getD jj 0 : ℤ) : ℝ)
          = ((floorTab32.getD jj 0 : ℤ) : ℝ) *
              (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 * ((KjTab32.getD jj 0 : ℤ) : ℝ)) := by ring
        _ ≤ ((floorTab32.getD jj 0 : ℤ) : ℝ) *
              (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := hmul
    have h2 : ((floorTab32.getD jj 0 : ℤ) : ℝ) *
          (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) ≤
        ((NjTab32.getD jj 0 : ℤ) : ℝ) * (sumS2 : ℝ) * 10 ^ 17 := by
      have h' : (((floorTab32.getD jj 0 : ℤ) *
            ((MjTab32.getD jj 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) : ℤ) : ℝ) ≤
          (((NjTab32.getD jj 0 : ℤ) * sumS2 * 10 ^ 17 : ℤ) : ℝ) := by exact_mod_cast hK
      push_cast at h'
      have h17 : (100000000000000000 : ℝ) = 10 ^ 17 := by norm_num
      have h64 : (18446744073709551616 : ℝ) = 2 ^ 64 := by norm_num
      rw [h17, h64] at h'
      exact h'
    have hNpos' : (0 : ℝ) < ((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 := by
      have hpos : 0 < (NjTab32.getD jj 0 : ℤ) := by
        have hnn := Nj_nonneg jj hjj
        have hne := Nj_ne jj hjj
        omega
      have hp : (0 : ℝ) < ((NjTab32.getD jj 0 : ℤ) : ℝ) := by exact_mod_cast hpos
      positivity
    have hstep : ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) *
          (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17) ≤
        ((NjTab32.getD jj 0 : ℤ) : ℝ) * (sumS2 : ℝ) * 10 ^ 17 := by
      have h1' : ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) *
            (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17) ≤
          ((floorTab32.getD jj 0 : ℤ) : ℝ) *
            (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := by
        calc ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) *
                (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17)
            = ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17 *
                ((KjTab32.getD jj 0 : ℤ) : ℝ) := by ring
          _ ≤ ((floorTab32.getD jj 0 : ℤ) : ℝ) *
                (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64) := h1
      exact le_trans h1' h2
    have hstep2 : ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) *
          (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17) ≤
        (sumS2 : ℝ) * (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17) := by
      calc ((floorTab32.getD jj 0 : ℤ) : ℝ) * ((KjTab32.getD jj 0 : ℤ) : ℝ) *
              (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17)
          ≤ ((NjTab32.getD jj 0 : ℤ) : ℝ) * (sumS2 : ℝ) * 10 ^ 17 := hstep
        _ = (sumS2 : ℝ) * (((NjTab32.getD jj 0 : ℤ) : ℝ) * 10 ^ 17) := by ring
    exact le_of_mul_le_mul_right hstep2 hNpos'
  have hpos10 : (0 : ℝ) < 10 ^ 17 := by norm_num
  have hposD : (0 : ℝ) < ((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64 := by
    have hM' : (0 : ℝ) < ((MjTab32.getD jj 0 : ℤ) : ℝ) := by
      have : 0 < (MjTab32.getD jj 0 : ℤ) := Mj_pos jj hjj
      exact_mod_cast this
    have hQ' : (0 : ℝ) < (QL32 : ℝ) := by
      have : 0 < (QL32 : ℤ) := by decide
      exact_mod_cast this
    positivity
  have hNpos : (0 : ℝ) ≤ ((NjTab32.getD jj 0 : ℤ) : ℝ) := by
    have : 0 ≤ (NjTab32.getD jj 0 : ℤ) := Nj_nonneg jj hjj
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos10 hposD]
  have h' : (((floorTab32.getD jj 0 : ℤ) *
        ((MjTab32.getD jj 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) : ℤ) : ℝ) ≤
      (((NjTab32.getD jj 0 : ℤ) * sumS2 * 10 ^ 17 : ℤ) : ℝ) := by
    exact_mod_cast hK
  push_cast at h'
  have h17 : (100000000000000000 : ℝ) = 10 ^ 17 := by norm_num
  have h64 : (18446744073709551616 : ℝ) = 2 ^ 64 := by norm_num
  rw [h17, h64] at h'
  calc ((floorTab32.getD jj 0 : ℤ) : ℝ) *
        (((MjTab32.getD jj 0 : ℤ) : ℝ) ^ 2 * (QL32 : ℝ) ^ 2 * 2 ^ 64)
      ≤ ((NjTab32.getD jj 0 : ℤ) : ℝ) * (sumS2 : ℝ) * 10 ^ 17 := h'
    _ = ((NjTab32.getD jj 0 : ℤ) : ℝ) * (sumS2 : ℝ) * 10 ^ 17 := rfl

theorem tr32_eq_tr6_add (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    (∑ a, ∑ b, Z0W D.cert a b * (toProgramme32 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) =
      ∑ jj : Fin 34, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
  have e32 := tr32_gs
  have e6 := tr6_gs hc hs hm
  rw [e32, e6]
  have h32 : (∑ j : Fin 40, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d)) =
      (Finset.range 40).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d)) := by
    have e1 := Finset.sum_range (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d)) (n := 40)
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
  rw [h32, h6, ← Finset.sum_range_add_sum_Ico _ (show 6 ≤ 40 by norm_num),
    Finset.sum_Ico_eq_sum_range]
  have hfirst : (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d)) =
      (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hj6 : j < 6 := hj
    have hBt : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv LN32tab QL32 i d) =
          ∑ i : Fin 6, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv D.cert.LN D.cert.QL i d :=
      fun d => Btilde_lt6 ⟨j, hj6⟩ d
    have hgoal : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef j i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef j l * Bv LN32tab QL32 l d) =
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
          (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d) := by
      intro d
      rw [hBt d]
    rw [congrArg (HMul.hMul (invg j)) (Finset.sum_congr rfl (fun d _ => hgoal d))]
  rw [hfirst]
  have hsecond : (Finset.range (40 - 6)).sum
      (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d)) =
      ∑ jj : Fin 34, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
    have e1 := Finset.sum_range (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d)) (n := 34)
    exact e1.symm
  rw [hsecond]
  ring

theorem hgain_thm (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    ((5361125520 : ℝ)) / 10 ^ 17 ≤
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme32 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) := by
  have hsplit := tr32_eq_tr6_add hc hs hm
  have hfloor : ∀ jj : Fin 34, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
    intro jj
    have hjj : (jj : ℕ) < 34 := jj.2
    interval_cases h : (jj : ℕ)
    · -- jj = 0
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 0) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 0) l * Bv LN32tab QL32 l d) =
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 0 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 0 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 0 (by norm_num) d EjTab0 SJtab0 (ej0_spec) (s0_spec)]
      have hK : ((floorTab32.getD 0 0 : ℤ)) * ((MjTab32.getD 0 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 0 0 : ℤ) * (48388053325966935448116576473557204075249512612735965289202549819739227515921244831047692914563747435298543780684411086963201254734451023721887983041013834191593378074236234343351712606602137489259009656619225548920542147197001422399012959129368164062500000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 0 (by norm_num) SJtab0 (48388053325966935448116576473557204075249512612735965289202549819739227515921244831047692914563747435298543780684411086963201254734451023721887983041013834191593378074236234343351712606602137489259009656619225548920542147197001422399012959129368164062500000000000000000000000000000000000000000000000000000000 : ℤ) s0_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 1
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 1) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 1) l * Bv LN32tab QL32 l d) =
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 1 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 1 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 1 (by norm_num) d EjTab1 SJtab1 (ej1_spec) (s1_spec)]
      have hK : ((floorTab32.getD 1 0 : ℤ)) * ((MjTab32.getD 1 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 1 0 : ℤ) * (14858072450171464336644602071052423658172276766250291620099247302847255699316828443046452629463559374247598407887498447093125715475591933391241626462959842845909542183414328018597044570686808185416309446052981744439539149547437621719990777538973639062500000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 1 (by norm_num) SJtab1 (14858072450171464336644602071052423658172276766250291620099247302847255699316828443046452629463559374247598407887498447093125715475591933391241626462959842845909542183414328018597044570686808185416309446052981744439539149547437621719990777538973639062500000000000000000000000000000000000000000000000000000000 : ℤ) s1_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 2
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 2) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 2) l * Bv LN32tab QL32 l d) =
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 2 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 2 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 2 (by norm_num) d EjTab2 SJtab2 (ej2_spec) (s2_spec)]
      have hK : ((floorTab32.getD 2 0 : ℤ)) * ((MjTab32.getD 2 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 2 0 : ℤ) * (4670909883332680863810028106877570056832740189523350144259242436332372499207350145801319548030854279236610097572430514874913520746857745272072856897421106107844086293538073086921863983926686384396028803500038839988250743415909983123625140753998764062500000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 2 (by norm_num) SJtab2 (4670909883332680863810028106877570056832740189523350144259242436332372499207350145801319548030854279236610097572430514874913520746857745272072856897421106107844086293538073086921863983926686384396028803500038839988250743415909983123625140753998764062500000000000000000000000000000000000000000000000000000000 : ℤ) s2_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 3
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 3) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 3) l * Bv LN32tab QL32 l d) =
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 3 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 3 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 3 (by norm_num) d EjTab3 SJtab3 (ej3_spec) (s3_spec)]
      have hK : ((floorTab32.getD 3 0 : ℤ)) * ((MjTab32.getD 3 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 3 0 : ℤ) * (2111497739164951244855234572236582572857580410027174568549872351927119078465662001641161590634467326292681116761755416516772714323366927115124819049999831804305711141778676606119281216106041230784474659856430405733845173027290450095182975344324113062500000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 3 (by norm_num) SJtab3 (2111497739164951244855234572236582572857580410027174568549872351927119078465662001641161590634467326292681116761755416516772714323366927115124819049999831804305711141778676606119281216106041230784474659856430405733845173027290450095182975344324113062500000000000000000000000000000000000000000000000000000000 : ℤ) s3_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 4
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 4) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 4) l * Bv LN32tab QL32 l d) =
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 4 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 4 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 4 (by norm_num) d EjTab4 SJtab4 (ej4_spec) (s4_spec)]
      have hK : ((floorTab32.getD 4 0 : ℤ)) * ((MjTab32.getD 4 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 4 0 : ℤ) * (989292575334689533304441439501528601811940828924557066290755144170630655266928590354002542185437196234558001796964684122964743629369354351826853906477067505453600428230536198778432709313113781785649653109685955134177949119329262145114721209750251520000000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 4 (by norm_num) SJtab4 (989292575334689533304441439501528601811940828924557066290755144170630655266928590354002542185437196234558001796964684122964743629369354351826853906477067505453600428230536198778432709313113781785649653109685955134177949119329262145114721209750251520000000000000000000000000000000000000000000000000000000000 : ℤ) s4_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 5
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 5) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 5) l * Bv LN32tab QL32 l d) =
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 5 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 5 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 5 (by norm_num) d EjTab5 SJtab5 (ej5_spec) (s5_spec)]
      have hK : ((floorTab32.getD 5 0 : ℤ)) * ((MjTab32.getD 5 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 5 0 : ℤ) * (576449403527223703440769649679038207337543730253082264649337960706639013046319098649108516463531743930724159079647094622235279254583014380414601016670309751245605690257131460300114771553217721114303525548149082207955016448579109607898127921550470374400000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 5 (by norm_num) SJtab5 (576449403527223703440769649679038207337543730253082264649337960706639013046319098649108516463531743930724159079647094622235279254583014380414601016670309751245605690257131460300114771553217721114303525548149082207955016448579109607898127921550470374400000000000000000000000000000000000000000000000000000000 : ℤ) s5_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 6
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 6) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 6) l * Bv LN32tab QL32 l d) =
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 6 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 6 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 6 (by norm_num) d EjTab6 SJtab6 (ej6_spec) (s6_spec)]
      have hK : ((floorTab32.getD 6 0 : ℤ)) * ((MjTab32.getD 6 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 6 0 : ℤ) * (183144279182804961117730794956429926041354573294565826543085261825415328546716222974084652878048720285170787128466907127262834948540243050730057434484998571601060829017879561035006917804500427804746986452325366108602027105930019282256550406500158789386240000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 6 (by norm_num) SJtab6 (183144279182804961117730794956429926041354573294565826543085261825415328546716222974084652878048720285170787128466907127262834948540243050730057434484998571601060829017879561035006917804500427804746986452325366108602027105930019282256550406500158789386240000000000000000000000000000000000000000000000000000 : ℤ) s6_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 7
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 7) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 7) l * Bv LN32tab QL32 l d) =
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 7 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 7 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 7 (by norm_num) d EjTab7 SJtab7 (ej7_spec) (s7_spec)]
      have hK : ((floorTab32.getD 7 0 : ℤ)) * ((MjTab32.getD 7 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 7 0 : ℤ) * (252205662484433384165721390407290480094319235382233677472109848992971358213019363944324914910207186408802820985595434569739907794554440856311305306897639544261045873838068068128673268451347150231120945998113505257595402111608425141559218800796624886016000000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 7 (by norm_num) SJtab7 (252205662484433384165721390407290480094319235382233677472109848992971358213019363944324914910207186408802820985595434569739907794554440856311305306897639544261045873838068068128673268451347150231120945998113505257595402111608425141559218800796624886016000000000000000000000000000000000000000000000000000000 : ℤ) s7_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 8
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 8) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 8) l * Bv LN32tab QL32 l d) =
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 8 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 8 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 8 (by norm_num) d EjTab8 SJtab8 (ej8_spec) (s8_spec)]
      have hK : ((floorTab32.getD 8 0 : ℤ)) * ((MjTab32.getD 8 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 8 0 : ℤ) * (120512562604966194296203614254981564543488321310515389910380237021148858182286972026767595152323167161592375928983488734444849384830749880815001451193230898305054142420203009649243882657750822429588224171356512999458463827292451746162480267003805410027520000000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 8 (by norm_num) SJtab8 (120512562604966194296203614254981564543488321310515389910380237021148858182286972026767595152323167161592375928983488734444849384830749880815001451193230898305054142420203009649243882657750822429588224171356512999458463827292451746162480267003805410027520000000000000000000000000000000000000000000000000000 : ℤ) s8_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 9
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 9) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 9) l * Bv LN32tab QL32 l d) =
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 9 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 9 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 9 (by norm_num) d EjTab9 SJtab9 (ej9_spec) (s9_spec)]
      have hK : ((floorTab32.getD 9 0 : ℤ)) * ((MjTab32.getD 9 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 9 0 : ℤ) * (151281464068427203196449342352623146955287060168823359197663710910460645013174654109417708289723847928416693190041879995900370181915482412116824883376068329338961105070257433422121896832021431638989405149817804311922344308385541270836557813389655341875225600000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 9 (by norm_num) SJtab9 (151281464068427203196449342352623146955287060168823359197663710910460645013174654109417708289723847928416693190041879995900370181915482412116824883376068329338961105070257433422121896832021431638989405149817804311922344308385541270836557813389655341875225600000000000000000000000000000000000000000000000000 : ℤ) s9_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 10
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 10) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 10) l * Bv LN32tab QL32 l d) =
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 10 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 10 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 10 (by norm_num) d EjTab10 SJtab10 (ej10_spec) (s10_spec)]
      have hK : ((floorTab32.getD 10 0 : ℤ)) * ((MjTab32.getD 10 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 10 0 : ℤ) * (20659585613301103058000666449915764289785792363571928989930090027392323072286370891215700963464446707849719509386744884154505881566244356664173355655581474363795746510007271218754083129859496762089355347974745948740858342748911849385832424142579231417450496000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 10 (by norm_num) SJtab10 (20659585613301103058000666449915764289785792363571928989930090027392323072286370891215700963464446707849719509386744884154505881566244356664173355655581474363795746510007271218754083129859496762089355347974745948740858342748911849385832424142579231417450496000000000000000000000000000000000000000000000000 : ℤ) s10_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 11
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 11) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 11) l * Bv LN32tab QL32 l d) =
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 11 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 11 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 11 (by norm_num) d EjTab11 SJtab11 (ej11_spec) (s11_spec)]
      have hK : ((floorTab32.getD 11 0 : ℤ)) * ((MjTab32.getD 11 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 11 0 : ℤ) * (25176692141438088291507359367219689652747513681392980644587325554325314682697342321199815409405650333003198868622651385544829842233943100226993020464731269551159124499398225876670859297959283937116190252724043347350311456752255332478949979779466893637800029863936000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 11 (by norm_num) SJtab11 (25176692141438088291507359367219689652747513681392980644587325554325314682697342321199815409405650333003198868622651385544829842233943100226993020464731269551159124499398225876670859297959283937116190252724043347350311456752255332478949979779466893637800029863936000000000000000000000000000000000000000000 : ℤ) s11_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 12
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 12) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 12) l * Bv LN32tab QL32 l d) =
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 12 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 12 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 12 (by norm_num) d EjTab12 SJtab12 (ej12_spec) (s12_spec)]
      have hK : ((floorTab32.getD 12 0 : ℤ)) * ((MjTab32.getD 12 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 12 0 : ℤ) * (71995820599270582129914783490485021513102739105777811212935895615476243468963597958681639780702077103347047793963579441896633891569245615987447747220167478253938368233072121023255361929224702315493590258994913190201512292822835319562270250894927194069436384120832000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 12 (by norm_num) SJtab12 (71995820599270582129914783490485021513102739105777811212935895615476243468963597958681639780702077103347047793963579441896633891569245615987447747220167478253938368233072121023255361929224702315493590258994913190201512292822835319562270250894927194069436384120832000000000000000000000000000000000000000000 : ℤ) s12_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 13
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 13) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 13) l * Bv LN32tab QL32 l d) =
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 13 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 13 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 13 (by norm_num) d EjTab13 SJtab13 (ej13_spec) (s13_spec)]
      have hK : ((floorTab32.getD 13 0 : ℤ)) * ((MjTab32.getD 13 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 13 0 : ℤ) * (76580070630172695212926344776582665099671131162139093784270385664685606520301200047907751085668139573133482543522304490788463089383740977174065585709867071150794453625899979497881147457398376556604601925455985398771244989266908335738197198536450051169942727705815040000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 13 (by norm_num) SJtab13 (76580070630172695212926344776582665099671131162139093784270385664685606520301200047907751085668139573133482543522304490788463089383740977174065585709867071150794453625899979497881147457398376556604601925455985398771244989266908335738197198536450051169942727705815040000000000000000000000000000000000000000 : ℤ) s13_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 14
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 14) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 14) l * Bv LN32tab QL32 l d) =
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 14 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 14 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 14 (by norm_num) d EjTab14 SJtab14 (ej14_spec) (s14_spec)]
      have hK : ((floorTab32.getD 14 0 : ℤ)) * ((MjTab32.getD 14 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 14 0 : ℤ) * (22404618745832095815141759643093827956863330803172596235856854756028397610811828101800360809609362304216150795217347187844835106101405101911074851190731245779571864432328944488945129407428700670637138915018419448780461525221022693684098194507209603326370553815865753600000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 14 (by norm_num) SJtab14 (22404618745832095815141759643093827956863330803172596235856854756028397610811828101800360809609362304216150795217347187844835106101405101911074851190731245779571864432328944488945129407428700670637138915018419448780461525221022693684098194507209603326370553815865753600000000000000000000000000000000000000 : ℤ) s14_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 15
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 15) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 15) l * Bv LN32tab QL32 l d) =
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 15 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 15 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 15 (by norm_num) d EjTab15 SJtab15 (ej15_spec) (s15_spec)]
      have hK : ((floorTab32.getD 15 0 : ℤ)) * ((MjTab32.getD 15 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 15 0 : ℤ) * (3924485178795020187036707063791793205786204066260361659745063580323798204059092666954540398088631293323398152640770222387836902352435683771319580804129202529954505044330842562538485334054427192695698069772563112300211055131039170406319710909566624935694915083719675904000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 15 (by norm_num) SJtab15 (3924485178795020187036707063791793205786204066260361659745063580323798204059092666954540398088631293323398152640770222387836902352435683771319580804129202529954505044330842562538485334054427192695698069772563112300211055131039170406319710909566624935694915083719675904000000000000000000000000000000000000 : ℤ) s15_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 16
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 16) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 16) l * Bv LN32tab QL32 l d) =
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 16 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 16 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 16 (by norm_num) d EjTab16 SJtab16 (ej16_spec) (s16_spec)]
      have hK : ((floorTab32.getD 16 0 : ℤ)) * ((MjTab32.getD 16 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 16 0 : ℤ) * (41189692405659965461605130165919120094253962135153503909045443126408984172158262138053227674840648261978334412826377334553541058332812222868213398075807376244910468167443705632560088691112605961205618552116791405281118711193530956959053494171780570541958509687221253000396800000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 16 (by norm_num) SJtab16 (41189692405659965461605130165919120094253962135153503909045443126408984172158262138053227674840648261978334412826377334553541058332812222868213398075807376244910468167443705632560088691112605961205618552116791405281118711193530956959053494171780570541958509687221253000396800000000000000000000000000000000 : ℤ) s16_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 17
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 17) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 17) l * Bv LN32tab QL32 l d) =
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 17 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 17 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 17 (by norm_num) d EjTab17 SJtab17 (ej17_spec) (s17_spec)]
      have hK : ((floorTab32.getD 17 0 : ℤ)) * ((MjTab32.getD 17 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 17 0 : ℤ) * (118614554878406485604363987851145498457844270180136904973058938695289982189378849393629710286881245695013979665341053110706467977304397193010976988851354962495253535145972716140537752223677095593629454702768781407398005402796027303809096334133195452831554339481996084629094400000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 17 (by norm_num) SJtab17 (118614554878406485604363987851145498457844270180136904973058938695289982189378849393629710286881245695013979665341053110706467977304397193010976988851354962495253535145972716140537752223677095593629454702768781407398005402796027303809096334133195452831554339481996084629094400000000000000000000000000000000 : ℤ) s17_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 18
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 18) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 18) l * Bv LN32tab QL32 l d) =
          ((((SJtab18.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 18 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab18.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 18 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 18 (by norm_num) d EjTab18 SJtab18 (ej18_spec) (s18_spec)]
      have hK : ((floorTab32.getD 18 0 : ℤ)) * ((MjTab32.getD 18 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 18 0 : ℤ) * (20437221220911968674968245017806619137463437300244511363498874773441794888551388783019659241256082279000460075966396947708954066187549232500499442003263020518338922338648464395863599824342119791981964530342992051085619539448096966943436614391552252097883299633392427199954944000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 18 (by norm_num) SJtab18 (20437221220911968674968245017806619137463437300244511363498874773441794888551388783019659241256082279000460075966396947708954066187549232500499442003263020518338922338648464395863599824342119791981964530342992051085619539448096966943436614391552252097883299633392427199954944000000000000000000000000000000 : ℤ) s18_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 19
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 19) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 19) l * Bv LN32tab QL32 l d) =
          ((((SJtab19.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 19 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab19.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 19 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 19 (by norm_num) d EjTab19 SJtab19 (ej19_spec) (s19_spec)]
      have hK : ((floorTab32.getD 19 0 : ℤ)) * ((MjTab32.getD 19 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 19 0 : ℤ) * (2159673025307592963934756149110834804309451081911282432581156683237358591312042040845338346792273548035972165829959334134350774155400778901899227973316748575142534015493507530917802817050632083715568206385496773996093769120842698868313289869809842159907444720800129135588311040000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 19 (by norm_num) SJtab19 (2159673025307592963934756149110834804309451081911282432581156683237358591312042040845338346792273548035972165829959334134350774155400778901899227973316748575142534015493507530917802817050632083715568206385496773996093769120842698868313289869809842159907444720800129135588311040000000000000000000000000000 : ℤ) s19_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 20
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 20) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 20) l * Bv LN32tab QL32 l d) =
          ((((SJtab20.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 20 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab20.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 20 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 20 (by norm_num) d EjTab20 SJtab20 (ej20_spec) (s20_spec)]
      have hK : ((floorTab32.getD 20 0 : ℤ)) * ((MjTab32.getD 20 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 20 0 : ℤ) * (56358713391153573014180584613953508686954246045852533692958350611884140030416029256340517735035631004357263673296376958085613470786324705749840756629466989047526353504245656433768712412249075769958888502079334534908976533022523769014302246413859795960871681215826637715259520716800000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 20 (by norm_num) SJtab20 (56358713391153573014180584613953508686954246045852533692958350611884140030416029256340517735035631004357263673296376958085613470786324705749840756629466989047526353504245656433768712412249075769958888502079334534908976533022523769014302246413859795960871681215826637715259520716800000000000000000000000000 : ℤ) s20_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 21
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 21) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 21) l * Bv LN32tab QL32 l d) =
          ((((SJtab21.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 21 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab21.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 21 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 21 (by norm_num) d EjTab21 SJtab21 (ej21_spec) (s21_spec)]
      have hK : ((floorTab32.getD 21 0 : ℤ)) * ((MjTab32.getD 21 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 21 0 : ℤ) * (122006808250859848120102814507026120419294450559466063554365252210722701438034970506548042417174819794469934331795889596200282956888390338665765488067870163510091389809638616597026843985237594266147442659977734965683834495482156229702962348355412650807842869858484864736651486869514240000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 21 (by norm_num) SJtab21 (122006808250859848120102814507026120419294450559466063554365252210722701438034970506548042417174819794469934331795889596200282956888390338665765488067870163510091389809638616597026843985237594266147442659977734965683834495482156229702962348355412650807842869858484864736651486869514240000000000000000000000 : ℤ) s21_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 22
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 22) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 22) l * Bv LN32tab QL32 l d) =
          ((((SJtab22.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 22 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab22.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 22 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 22 (by norm_num) d EjTab22 SJtab22 (ej22_spec) (s22_spec)]
      have hK : ((floorTab32.getD 22 0 : ℤ)) * ((MjTab32.getD 22 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 22 0 : ℤ) * (5227295733606304622883921107532653006283840128824939106472102581362687501039627859342578630376647305339896110133304793971574644647111235444341561852973151450877913892311262190042493078392915578360542157722739629470858456541321221505185662441488560380792755816456863531155999539855360000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 22 (by norm_num) SJtab22 (5227295733606304622883921107532653006283840128824939106472102581362687501039627859342578630376647305339896110133304793971574644647111235444341561852973151450877913892311262190042493078392915578360542157722739629470858456541321221505185662441488560380792755816456863531155999539855360000000000000000000000 : ℤ) s22_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 23
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 23) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 23) l * Bv LN32tab QL32 l d) =
          ((((SJtab23.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 23 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab23.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 23 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 23 (by norm_num) d EjTab23 SJtab23 (ej23_spec) (s23_spec)]
      have hK : ((floorTab32.getD 23 0 : ℤ)) * ((MjTab32.getD 23 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 23 0 : ℤ) * (148962150174978004272074715423509232921620605283818619624717074318165746380737584681236808784729632569416798500451869532509048345898354333816570680641832879148737192170304928226909252122564859480681545627157134627276196295428673200954616798977790134317770262875298479732895879291289702400000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 23 (by norm_num) SJtab23 (148962150174978004272074715423509232921620605283818619624717074318165746380737584681236808784729632569416798500451869532509048345898354333816570680641832879148737192170304928226909252122564859480681545627157134627276196295428673200954616798977790134317770262875298479732895879291289702400000000000000000000 : ℤ) s23_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 24
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 24) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 24) l * Bv LN32tab QL32 l d) =
          ((((SJtab24.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 24 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab24.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 24 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 24 (by norm_num) d EjTab24 SJtab24 (ej24_spec) (s24_spec)]
      have hK : ((floorTab32.getD 24 0 : ℤ)) * ((MjTab32.getD 24 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 24 0 : ℤ) * (987259869701972605374582926225642656649153886038758344851922190957931083336142344531724458305525827013670829959170815679676760011731508152266884990780007810548865230366118797937977097551165390774190160421666971804235576013282216291999818880243111614992560816352267993036583482860408832000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 24 (by norm_num) SJtab24 (987259869701972605374582926225642656649153886038758344851922190957931083336142344531724458305525827013670829959170815679676760011731508152266884990780007810548865230366118797937977097551165390774190160421666971804235576013282216291999818880243111614992560816352267993036583482860408832000000000000000000 : ℤ) s24_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 25
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 25) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 25) l * Bv LN32tab QL32 l d) =
          ((((SJtab25.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 25 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab25.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 25 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 25 (by norm_num) d EjTab25 SJtab25 (ej25_spec) (s25_spec)]
      have hK : ((floorTab32.getD 25 0 : ℤ)) * ((MjTab32.getD 25 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 25 0 : ℤ) * (66846381205021699241958989981452116913369344757840623627103674152033130360809004481250152181434730221200322388101879427784930436013254161753765153789914868345630130305121316382721030818577553753004425956413356834818592817593879428813810305537065889188656390549901503909738131149038815651840000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 25 (by norm_num) SJtab25 (66846381205021699241958989981452116913369344757840623627103674152033130360809004481250152181434730221200322388101879427784930436013254161753765153789914868345630130305121316382721030818577553753004425956413356834818592817593879428813810305537065889188656390549901503909738131149038815651840000000000000000 : ℤ) s25_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 26
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 26) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 26) l * Bv LN32tab QL32 l d) =
          ((((SJtab26.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 26 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab26.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 26 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 26 (by norm_num) d EjTab26 SJtab26 (ej26_spec) (s26_spec)]
      have hK : ((floorTab32.getD 26 0 : ℤ)) * ((MjTab32.getD 26 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 26 0 : ℤ) * (1888876569981448287354235243494330580664491463556897777580918691532971776975317672935911873746753704324502800838710261047204963871753296380745656789375146471553530880276823175900357377254966253586344613593136004284408949747758742568523487264935084762043058553275515341802309855659927621861376000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 26 (by norm_num) SJtab26 (1888876569981448287354235243494330580664491463556897777580918691532971776975317672935911873746753704324502800838710261047204963871753296380745656789375146471553530880276823175900357377254966253586344613593136004284408949747758742568523487264935084762043058553275515341802309855659927621861376000000000000 : ℤ) s26_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 27
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 27) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 27) l * Bv LN32tab QL32 l d) =
          ((((SJtab27.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 27 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab27.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 27 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 27 (by norm_num) d EjTab27 SJtab27 (ej27_spec) (s27_spec)]
      have hK : ((floorTab32.getD 27 0 : ℤ)) * ((MjTab32.getD 27 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 27 0 : ℤ) * (18414309769141134790729109857722970446647784251639550492546207830231228241071184574873238448243113882100705094864926506615941083053376913218314718284751799457717741008621257104610013842893881576071479827785267265593124360636671977378962507966537569958591033340780115438327622171707982377652224000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 27 (by norm_num) SJtab27 (18414309769141134790729109857722970446647784251639550492546207830231228241071184574873238448243113882100705094864926506615941083053376913218314718284751799457717741008621257104610013842893881576071479827785267265593124360636671977378962507966537569958591033340780115438327622171707982377652224000000000000 : ℤ) s27_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 28
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 28) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 28) l * Bv LN32tab QL32 l d) =
          ((((SJtab28.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 28 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab28.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 28 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 28 (by norm_num) d EjTab28 SJtab28 (ej28_spec) (s28_spec)]
      have hK : ((floorTab32.getD 28 0 : ℤ)) * ((MjTab32.getD 28 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 28 0 : ℤ) * (2077006698099397898706253636298602843446631134705446601022099652401566688712389761406520038448372657779017549880708558762898361281801157439296075827618488760126568139699058203799036516205856661272546449347765554323303171612557946861234399782411562068944684931065942742529627495974890004527226880000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 28 (by norm_num) SJtab28 (2077006698099397898706253636298602843446631134705446601022099652401566688712389761406520038448372657779017549880708558762898361281801157439296075827618488760126568139699058203799036516205856661272546449347765554323303171612557946861234399782411562068944684931065942742529627495974890004527226880000000000 : ℤ) s28_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 29
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 29) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 29) l * Bv LN32tab QL32 l d) =
          ((((SJtab29.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 29 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab29.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 29 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 29 (by norm_num) d EjTab29 SJtab29 (ej29_spec) (s29_spec)]
      have hK : ((floorTab32.getD 29 0 : ℤ)) * ((MjTab32.getD 29 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 29 0 : ℤ) * (1269056178795190267223268415216684485346980096573243504118363145231090531936504646116543228966912649598823683041666534304367106987742464705471596763478685313436773570035791079286447509402662056385677335128537974201428865418795085570188661821220629988608922579057135873444418261385852712313528422400000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 29 (by norm_num) SJtab29 (1269056178795190267223268415216684485346980096573243504118363145231090531936504646116543228966912649598823683041666534304367106987742464705471596763478685313436773570035791079286447509402662056385677335128537974201428865418795085570188661821220629988608922579057135873444418261385852712313528422400000000 : ℤ) s29_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 30
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 30) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 30) l * Bv LN32tab QL32 l d) =
          ((((SJtab30.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 30 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab30.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 30 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 30 (by norm_num) d EjTab30 SJtab30 (ej30_spec) (s30_spec)]
      have hK : ((floorTab32.getD 30 0 : ℤ)) * ((MjTab32.getD 30 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 30 0 : ℤ) * (279468435612794948670025158229583323723277256687232707511462029165248350722669681537590718345663567086758074283069010398645026259014760198854983839063201743152349868060340996090138177653492624848418273409255880138279540876891792455853097951544334851645165519311308737864154712616066788444099313664000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 30 (by norm_num) SJtab30 (279468435612794948670025158229583323723277256687232707511462029165248350722669681537590718345663567086758074283069010398645026259014760198854983839063201743152349868060340996090138177653492624848418273409255880138279540876891792455853097951544334851645165519311308737864154712616066788444099313664000000 : ℤ) s30_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 31
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 31) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 31) l * Bv LN32tab QL32 l d) =
          ((((SJtab31.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 31 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab31.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 31 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 31 (by norm_num) d EjTab31 SJtab31 (ej31_spec) (s31_spec)]
      have hK : ((floorTab32.getD 31 0 : ℤ)) * ((MjTab32.getD 31 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 31 0 : ℤ) * (72023939937748833247893641890845161599509432191160939200947468578578990180590248500786486887921401128639734312660345938210322424450235262907006045515162572582020062878613841668000024328036502824431602757606760210973292584260365265260625411241864845101300675631833157552694587254400768179705188399513600 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 31 (by norm_num) SJtab31 (72023939937748833247893641890845161599509432191160939200947468578578990180590248500786486887921401128639734312660345938210322424450235262907006045515162572582020062878613841668000024328036502824431602757606760210973292584260365265260625411241864845101300675631833157552694587254400768179705188399513600 : ℤ) s31_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 32
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 32) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 32) l * Bv LN32tab QL32 l d) =
          ((((SJtab32.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 32 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab32.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 32 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 32 (by norm_num) d EjTab32 SJtab32 (ej32_spec) (s32_spec)]
      have hK : ((floorTab32.getD 32 0 : ℤ)) * ((MjTab32.getD 32 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 32 0 : ℤ) * (155719490876096382930034947154680488983691498700256649164714511381635229436928846776828288821983193969496127621950213353814319402428340339579324388018236450838559436793557045099466885686206328164650109687457213297996222178669342711029940270295746301195174915612303672789520274375233507700028630343680000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 32 (by norm_num) SJtab32 (155719490876096382930034947154680488983691498700256649164714511381635229436928846776828288821983193969496127621950213353814319402428340339579324388018236450838559436793557045099466885686206328164650109687457213297996222178669342711029940270295746301195174915612303672789520274375233507700028630343680000 : ℤ) s32_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 33
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 40, Tcoef (6 + 33) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 40, Tcoef (6 + 33) l * Bv LN32tab QL32 l d) =
          ((((SJtab33.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 33 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab33.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 33 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 33 (by norm_num) d EjTab33 SJtab33 (ej33_spec) (s33_spec)]
      have hK : ((floorTab32.getD 33 0 : ℤ)) * ((MjTab32.getD 33 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 33 0 : ℤ) * (425116793790746094489017154938175496100812835471075122414491249959986395552191670623588222256724331452840869429673731653464142919962729041216249115382314073782053228366222512153768461563160107838869604741369133423282082388256239645155428467217670992236613397989490744553255411790734931581697533903769600 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 33 (by norm_num) SJtab33 (425116793790746094489017154938175496100812835471075122414491249959986395552191670623588222256724331452840869429673731653464142919962729041216249115382314073782053228366222512153768461563160107838869604741369133423282082388256239645155428467217670992236613397989490744553255411790734931581697533903769600 : ℤ) s33_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
  rw [hsplit]
  have hsum_le : (∑ jj : Fin 34, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) ≤
      ∑ jj : Fin 34, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 40, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 40, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) :=
    Finset.sum_le_sum fun jj _ => hfloor jj
  have hfloor_sum : (∑ jj : Fin 34, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) =
      ((5361125520 : ℝ)) / 10 ^ 17 := by
    rw [← Finset.sum_div]
    refine congrArg (· / 10 ^ 17) ?_
    have e1 := Finset.sum_range (fun jj => (((floorTab32.getD jj 0 : ℤ) : ℝ))) (n := 34)
    rw [← e1]
    have hfr := congrArg (fun z : ℤ => (z : ℝ)) floors_range
    push_cast at hfr
    exact hfr
  exact hfloor_sum ▸ hsum_le

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
