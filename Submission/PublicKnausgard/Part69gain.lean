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
theorem gs32R (i l : Fin 32) :
    ((((E32num.getD i []).getD l 0 : ℤ) : ℝ) / DE32) =
      ∑ j : Fin 32, Tcoef j i * Tcoef j l * invg j := by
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
      ∑ j : Fin 32, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d) := by
  rw [tr32_expand]
  have h1 : ∀ i l : Fin 32, (∑ j : Fin 32, Tcoef j i * Tcoef j l * invg j) *
        (∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d) =
      ∑ j : Fin 32, (Tcoef j i * Tcoef j l * invg j) *
        ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d :=
    fun i l => Finset.sum_mul _ _ _
  simp only [gs32R, h1]
  trans (∑ l : Fin 32, ∑ i : Fin 32, ∑ j : Fin 32, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  trans (∑ l : Fin 32, ∑ j : Fin 32, ∑ i : Fin 32, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  trans (∑ j : Fin 32, ∑ l : Fin 32, ∑ i : Fin 32, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  trans (∑ i : Fin 32, ∑ l : Fin 32, (Tcoef j i * Tcoef j l * invg j) *
      ∑ d : Fin D.cert.coords.length, Bv LN32tab QL32 i d * Bv LN32tab QL32 l d)
  · exact Finset.sum_comm
  exact quad_expand (fun i : Fin 32 => Tcoef j i)
    (fun (i : Fin 32) (d : Fin D.cert.coords.length) => Bv LN32tab QL32 i d) (invg j)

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

theorem rden_ne : ∀ jj < 26, ∀ i < 32, ((rdenTab32.getD (6 + jj) []).getD i 0 : ℤ) ≠ 0 ∨
    ((ccoef32.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem Mj_ne : ∀ jj < 26, (MjTab32.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem ccoef_zero : ∀ jj < 26, ∀ i < 32, 7 + jj ≤ i → ((ccoef32.getD jj []).getD i 0) = 0 := by
  decide +kernel
theorem rnum6_zero : ∀ j < 6, ∀ i < 32, 6 ≤ i → ((rnumTab32.getD j []).getD i 0) = 0 := by
  decide +kernel

theorem Tcoef_ge7 (jj i : ℕ) (hjj : jj < 26) (hi : i < 32) :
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

theorem innerE (jj a : ℕ) (hjj : jj < 26) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0))) :
    (Finset.range 32).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) =
    ((E.getD a 0 : ℤ) : ℝ) := by
  have h1 : (Finset.range 32).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) =
      (Finset.range (7 + jj)).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
        (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) := by
    have hsub : Finset.range (7 + jj) ⊆ Finset.range 32 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (s₂ := Finset.range 32)]
    · intro i hi32 hine
      simp only [Finset.mem_range] at hi32 hine
      have hge : 7 + jj ≤ i := by omega
      rw [ccoef_zero jj hjj i hi32 hge]
      simp
  rw [h1, hE a ha]
  push_cast
  rfl

theorem innerE' (jj a : ℕ) (hjj : jj < 26) (ha : a < 249)
    (E : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0))) :
    ((E.getD a 0 : ℤ) : ℝ) =
    (Finset.range 32).sum (fun i => (((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) *
      (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) :=
  (innerE jj a hjj ha E hE).symm

theorem Btilde_ge7 (jj : ℕ) (hjj : jj < 26) (d : Fin D.cert.coords.length)
    (E : List ℤ) (S : List ℤ)
    (hE : ∀ a, a < 249 → E.getD a 0 =
      (Finset.range (7 + jj)).sum (fun i => ((ccoef32.getD jj []).getD i 0) * ((LN32tab.getD i []).getD a 0)))
    (hS : ∀ dd, dd < 249 →
      (Finset.range 249).sum (fun a => (E.getD a 0) * fint (D.cert.y1m.getD a 0) dd) =
        S.getD dd 0) :
    (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) =
      (((S.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32) := by
  have hd : (d : ℕ) < 249 := MT.coords_len ▸ d.2
  have hM : ((MjTab32.getD jj 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Mj_ne jj hjj
  have hQ : (QL32 : ℝ) ≠ 0 := by exact_mod_cast (show QL32 ≠ 0 by decide)
  have h2 : (2 : ℝ) ^ 32 ≠ 0 := by norm_num
  have hstep : ∀ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d =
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
  calc (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d)
      = ∑ i : Fin 32, ((((ccoef32.getD jj []).getD i 0 : ℤ) : ℝ) /
          (((MjTab32.getD jj 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          (∑ a : Fin D.cert.coords.length,
            (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ) *
              ((fint (D.cert.y1m.getD a 0) d : ℝ))) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ∑ a : Fin D.cert.coords.length, ∑ i : Fin 32,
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
            (((LN32tab.getD i []).getD a 0 : ℤ) : ℝ)) 32] at hE'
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

/-- The first-six inner `B̃` sums over `Fin 32` (LN32) equal those over `Fin 6` (LN). -/
theorem Btilde_lt6 (j : Fin 6) (d : Fin D.cert.coords.length) :
    (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) =
      ∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d := by
  have hj : (j : ℕ) < 6 := j.2
  rw [Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv LN32tab QL32 i d) 32,
    Fin.sum_univ_eq_sum_range (fun i => Tcoef (j : ℕ) i * Bv D.cert.LN D.cert.QL i d) 6]
  have hsub : Finset.range 6 ⊆ Finset.range 32 := by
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

theorem gnum_ne : ∀ jj < 26, (gnumTab32.getD (6 + jj) 0 : ℤ) ≠ 0 := by decide +kernel
theorem Nj_ne : ∀ jj < 26, (NjTab32.getD jj 0 : ℤ) ≠ 0 := by decide +kernel
theorem Mj_pos : ∀ jj < 26, 0 < (MjTab32.getD jj 0 : ℤ) := by decide +kernel
theorem Nj_nonneg : ∀ jj < 26, 0 ≤ (NjTab32.getD jj 0 : ℤ) := by decide +kernel

theorem gain_ge (jj : ℕ) (hjj : jj < 26) (S : List ℤ) (sumS2 : ℤ)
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
      ∑ jj : Fin 26, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
  have e32 := tr32_gs
  have e6 := tr6_gs hc hs hm
  rw [e32, e6]
  have h32 : (∑ j : Fin 32, invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d)) =
      (Finset.range 32).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d)) := by
    have e1 := Finset.sum_range (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d)) (n := 32)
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
  rw [h32, h6, ← Finset.sum_range_add_sum_Ico _ (show 6 ≤ 32 by norm_num),
    Finset.sum_Ico_eq_sum_range]
  have hfirst : (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d)) =
      (Finset.range 6).sum (fun j => invg j * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
        (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hj6 : j < 6 := hj
    have hBt : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv LN32tab QL32 i d) =
          ∑ i : Fin 6, Tcoef (⟨j, hj6⟩ : Fin 6) i * Bv D.cert.LN D.cert.QL i d :=
      fun d => Btilde_lt6 ⟨j, hj6⟩ d
    have hgoal : ∀ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef j i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef j l * Bv LN32tab QL32 l d) =
        (∑ i : Fin 6, Tcoef j i * Bv D.cert.LN D.cert.QL i d) *
          (∑ l : Fin 6, Tcoef j l * Bv D.cert.LN D.cert.QL l d) := by
      intro d
      rw [hBt d]
    rw [congrArg (HMul.hMul (invg j)) (Finset.sum_congr rfl (fun d _ => hgoal d))]
  rw [hfirst]
  have hsecond : (Finset.range (32 - 6)).sum
      (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d)) =
      ∑ jj : Fin 26, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
    have e1 := Finset.sum_range (fun jj => invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d)) (n := 26)
    exact e1.symm
  rw [hsecond]
  ring

theorem hgain_thm (hc : check D.cert = true) (hs : StructOK D.cert)
    (hm : MomentHyp B16.base16 D.cert) :
    ((5352775096 : ℝ)) / 10 ^ 17 ≤
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme32 B16.base16 D.cert).Mtap a b) -
      (∑ a, ∑ b, Z0W D.cert a b * (toProgramme B16.base16 D.cert).Mtap a b) := by
  have hsplit := tr32_eq_tr6_add hc hs hm
  have hfloor : ∀ jj : Fin 26, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ) ≤
      invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) := by
    intro jj
    have hjj : (jj : ℕ) < 26 := jj.2
    interval_cases h : (jj : ℕ)
    · -- jj = 0
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 0) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 0) l * Bv LN32tab QL32 l d) =
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 0 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab0.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 0 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 0 (by norm_num) d EjTab0 SJtab0 (ej0_spec) (s0_spec)]
      have hK : ((floorTab32.getD 0 0 : ℤ)) * ((MjTab32.getD 0 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 0 0 : ℤ) * (18984921502527807569315084433578506044280429281839493231615221303820937995247690486072417235195961724824948280280301563068469723029114210805113870314636845799722583990721658670227289972497959463011039478186952534359912244854394202929575788800000000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 0 (by norm_num) SJtab0 (18984921502527807569315084433578506044280429281839493231615221303820937995247690486072417235195961724824948280280301563068469723029114210805113870314636845799722583990721658670227289972497959463011039478186952534359912244854394202929575788800000000000000000000000000000000000000000000000000 : ℤ) s0_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 1
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 1) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 1) l * Bv LN32tab QL32 l d) =
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 1 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab1.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 1 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 1 (by norm_num) d EjTab1 SJtab1 (ej1_spec) (s1_spec)]
      have hK : ((floorTab32.getD 1 0 : ℤ)) * ((MjTab32.getD 1 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 1 0 : ℤ) * (5829524433337791981859329831418013939787229484626783124102545217967475989774566554270481473297855249681613607602753029778816053559621856542924516502290835334349968899055294117243901066799141316681741823298531060060216099354221076807245898147840000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 1 (by norm_num) SJtab1 (5829524433337791981859329831418013939787229484626783124102545217967475989774566554270481473297855249681613607602753029778816053559621856542924516502290835334349968899055294117243901066799141316681741823298531060060216099354221076807245898147840000000000000000000000000000000000000000000000 : ℤ) s1_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 2
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 2) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 2) l * Bv LN32tab QL32 l d) =
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 2 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab2.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 2 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 2 (by norm_num) d EjTab2 SJtab2 (ej2_spec) (s2_spec)]
      have hK : ((floorTab32.getD 2 0 : ℤ)) * ((MjTab32.getD 2 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 2 0 : ℤ) * (1832618826037061738665874353033944010675745171948595387334130282620907927569568510509552047827324005091669207667575751163373124005211516138560368443590645866662807447518019399473916490844677080016720640158869912277250453005013938362453540464640000000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 2 (by norm_num) SJtab2 (1832618826037061738665874353033944010675745171948595387334130282620907927569568510509552047827324005091669207667575751163373124005211516138560368443590645866662807447518019399473916490844677080016720640158869912277250453005013938362453540464640000000000000000000000000000000000000000000000 : ℤ) s2_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 3
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 3) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 3) l * Bv LN32tab QL32 l d) =
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 3 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab3.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 3 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 3 (by norm_num) d EjTab3 SJtab3 (ej3_spec) (s3_spec)]
      have hK : ((floorTab32.getD 3 0 : ℤ)) * ((MjTab32.getD 3 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 3 0 : ℤ) * (828440411949771002729013499606561181594151463986773799805804582576907222200989650412766074147509736966495900774848794151975644282345736623213997806461535119392622531074690385381909780949960562923356866477763064110270549123462817661530367984025600000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 3 (by norm_num) SJtab3 (828440411949771002729013499606561181594151463986773799805804582576907222200989650412766074147509736966495900774848794151975644282345736623213997806461535119392622531074690385381909780949960562923356866477763064110270549123462817661530367984025600000000000000000000000000000000000000000000 : ℤ) s3_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 4
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 4) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 4) l * Bv LN32tab QL32 l d) =
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 4 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab4.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 4 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 4 (by norm_num) d EjTab4 SJtab4 (ej4_spec) (s4_spec)]
      have hK : ((floorTab32.getD 4 0 : ℤ)) * ((MjTab32.getD 4 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 4 0 : ℤ) * (388146259144582892761659943328112563538650657020662900823356548102782409098159992618582954365410243118868747186699306828873622388690405067332165345112060159343234716272411125569292203585618287942560872267456007489617853965726501467693750773874688000000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 4 (by norm_num) SJtab4 (388146259144582892761659943328112563538650657020662900823356548102782409098159992618582954365410243118868747186699306828873622388690405067332165345112060159343234716272411125569292203585618287942560872267456007489617853965726501467693750773874688000000000000000000000000000000000000000000 : ℤ) s4_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 5
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 5) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 5) l * Bv LN32tab QL32 l d) =
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 5 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab5.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 5 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 5 (by norm_num) d EjTab5 SJtab5 (ej5_spec) (s5_spec)]
      have hK : ((floorTab32.getD 5 0 : ℤ)) * ((MjTab32.getD 5 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 5 0 : ℤ) * (226168360244209681348305142220596376475430286221262050619595205029956737742715754034769310289040721598144315681539388337682870416665758260613951977739041398024769523906485897608040064183359116671095834969900733499412849780631196406368074460414607360000000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 5 (by norm_num) SJtab5 (226168360244209681348305142220596376475430286221262050619595205029956737742715754034769310289040721598144315681539388337682870416665758260613951977739041398024769523906485897608040064183359116671095834969900733499412849780631196406368074460414607360000000000000000000000000000000000000000 : ℤ) s5_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 6
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 6) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 6) l * Bv LN32tab QL32 l d) =
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 6 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab6.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 6 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 6 (by norm_num) d EjTab6 SJtab6 (ej6_spec) (s6_spec)]
      have hK : ((floorTab32.getD 6 0 : ℤ)) * ((MjTab32.getD 6 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 6 0 : ℤ) * (71856161282204455417950531280258677849304021885578261797389741791053271140063506121533738155096081158517396523169432984605249041013530512985847779156711157887557578206883540349910928408388291368221357388589200267878933229265133359714712990022637715456000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 6 (by norm_num) SJtab6 (71856161282204455417950531280258677849304021885578261797389741791053271140063506121533738155096081158517396523169432984605249041013530512985847779156711157887557578206883540349910928408388291368221357388589200267878933229265133359714712990022637715456000000000000000000000000000000000000 : ℤ) s6_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 7
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 7) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 7) l * Bv LN32tab QL32 l d) =
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 7 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab7.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 7 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 7 (by norm_num) d EjTab7 SJtab7 (ej7_spec) (s7_spec)]
      have hK : ((floorTab32.getD 7 0 : ℤ)) * ((MjTab32.getD 7 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 7 0 : ℤ) * (98952207738237416594529690281952251662272328805957973932470306577015791845733310261150042985156873770433741891400468965419753091234093958957021128794952175626010838688735496664699210816727172723067401445357975176213971234449175203677878442200032870400000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 7 (by norm_num) SJtab7 (98952207738237416594529690281952251662272328805957973932470306577015791845733310261150042985156873770433741891400468965419753091234093958957021128794952175626010838688735496664699210816727172723067401445357975176213971234449175203677878442200032870400000000000000000000000000000000000000 : ℤ) s7_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 8
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 8) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 8) l * Bv LN32tab QL32 l d) =
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 8 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab8.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 8 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 8 (by norm_num) d EjTab8 SJtab8 (ej8_spec) (s8_spec)]
      have hK : ((floorTab32.getD 8 0 : ℤ)) * ((MjTab32.getD 8 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 8 0 : ℤ) * (47282777129121713505634634513225717293843313518242338467705190509992275122965391400761364926876711696177732728148468855372032463746328848577761645462712670276154924002471713921574767008525889878657033471673152222333501812609258043215221290601795289088000000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 8 (by norm_num) SJtab8 (47282777129121713505634634513225717293843313518242338467705190509992275122965391400761364926876711696177732728148468855372032463746328848577761645462712670276154924002471713921574767008525889878657033471673152222333501812609258043215221290601795289088000000000000000000000000000000000000 : ℤ) s8_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 9
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 9) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 9) l * Bv LN32tab QL32 l d) =
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 9 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab9.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 9 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 9 (by norm_num) d EjTab9 SJtab9 (ej9_spec) (s9_spec)]
      have hK : ((floorTab32.getD 9 0 : ℤ)) * ((MjTab32.getD 9 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 9 0 : ℤ) * (59354872178445487839649742521622238689597970201601871243074393012822282660570409423966811706380487294881210146781113948829299057237486523751230863038515984407632614214868637695046972481050945123720623154838703174071018933704257052642729543957368946032640000000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 9 (by norm_num) SJtab9 (59354872178445487839649742521622238689597970201601871243074393012822282660570409423966811706380487294881210146781113948829299057237486523751230863038515984407632614214868637695046972481050945123720623154838703174071018933704257052642729543957368946032640000000000000000000000000000000000 : ℤ) s9_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 10
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 10) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 10) l * Bv LN32tab QL32 l d) =
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 10 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab10.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 10 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 10 (by norm_num) d EjTab10 SJtab10 (ej10_spec) (s10_spec)]
      have hK : ((floorTab32.getD 10 0 : ℤ)) * ((MjTab32.getD 10 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 10 0 : ℤ) * (8105732390205357250352494586406531014392203775965782751482981750996947328234819772509169617233334860625529895839444329100862800365151843646967094494860275093937816782029256900679534966440237890478902994233585352308125840354194286031625419385570068948582400000000000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 10 (by norm_num) SJtab10 (8105732390205357250352494586406531014392203775965782751482981750996947328234819772509169617233334860625529895839444329100862800365151843646967094494860275093937816782029256900679534966440237890478902994233585352308125840354194286031625419385570068948582400000000000000000000000000000000 : ℤ) s10_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 11
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 11) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 11) l * Bv LN32tab QL32 l d) =
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 11 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab11.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 11 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 11 (by norm_num) d EjTab11 SJtab11 (ej11_spec) (s11_spec)]
      have hK : ((floorTab32.getD 11 0 : ℤ)) * ((MjTab32.getD 11 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 11 0 : ℤ) * (9878006886919116233615859601562453994607146871568407802689802206512056333860464349637799578466187077885556320652514927816121025037485671573998434640983783054416480592815596062455283867484006753902993093287565698156783209802143514774240558259298610622956463718400000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 11 (by norm_num) SJtab11 (9878006886919116233615859601562453994607146871568407802689802206512056333860464349637799578466187077885556320652514927816121025037485671573998434640983783054416480592815596062455283867484006753902993093287565698156783209802143514774240558259298610622956463718400000000000000000000000000 : ℤ) s11_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 12
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 12) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 12) l * Bv LN32tab QL32 l d) =
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 12 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab12.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 12 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 12 (by norm_num) d EjTab12 SJtab12 (ej12_spec) (s12_spec)]
      have hK : ((floorTab32.getD 12 0 : ℤ)) * ((MjTab32.getD 12 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 12 0 : ℤ) * (28247364972083492279201500295131096652953037222381963014317280666520137654306084860188621633305381173598002464175154078174178217349131079048755242438432743654066414791489259112109893396995995831478817079233130541341472050808047881879812291389043554647121120460800000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 12 (by norm_num) SJtab12 (28247364972083492279201500295131096652953037222381963014317280666520137654306084860188621633305381173598002464175154078174178217349131079048755242438432743654066414791489259112109893396995995831478817079233130541341472050808047881879812291389043554647121120460800000000000000000000000000 : ℤ) s12_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 13
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 13) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 13) l * Bv LN32tab QL32 l d) =
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 13 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab13.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 13 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 13 (by norm_num) d EjTab13 SJtab13 (ej13_spec) (s13_spec)]
      have hK : ((floorTab32.getD 13 0 : ℤ)) * ((MjTab32.getD 13 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 13 0 : ℤ) * (30045983040025743920202568273152411559302369762066703530520597094673814374128423969390507951626069824148814615441033871912719473460150035480917654335321082428183254206493121657851318360573479871359463308629930879405906076818649383798986262177171780195438271922176000000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 13 (by norm_num) SJtab13 (30045983040025743920202568273152411559302369762066703530520597094673814374128423969390507951626069824148814615441033871912719473460150035480917654335321082428183254206493121657851318360573479871359463308629930879405906076818649383798986262177171780195438271922176000000000000000000000000 : ℤ) s13_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 14
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 14) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 14) l * Bv LN32tab QL32 l d) =
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 14 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab14.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 14 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 14 (by norm_num) d EjTab14 SJtab14 (ej14_spec) (s14_spec)]
      have hK : ((floorTab32.getD 14 0 : ℤ)) * ((MjTab32.getD 14 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 14 0 : ℤ) * (8790391407530044814620937357577875177340814094980056459269961008279590223036549652829215397131949273649898764242324890582360653064394110976188390921938676239850427818372886094148549934719025180492118396581276354743566039789969097342496440582395825488534938939555840000000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 14 (by norm_num) SJtab14 (8790391407530044814620937357577875177340814094980056459269961008279590223036549652829215397131949273649898764242324890582360653064394110976188390921938676239850427818372886094148549934719025180492118396581276354743566039789969097342496440582395825488534938939555840000000000000000000000 : ℤ) s14_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 15
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 15) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 15) l * Bv LN32tab QL32 l d) =
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 15 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab15.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 15 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 15 (by norm_num) d EjTab15 SJtab15 (ej15_spec) (s15_spec)]
      have hK : ((floorTab32.getD 15 0 : ℤ)) * ((MjTab32.getD 15 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 15 0 : ℤ) * (1539761117384616682684027791501678231367228582624701713346725402218534488654590507103797754414859126449217058530817679110430107676803831394579206680796250292396184567413503654090465186527447759820103528177808563712980331982151736983566617255086971723143131596167577600000000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 15 (by norm_num) SJtab15 (1539761117384616682684027791501678231367228582624701713346725402218534488654590507103797754414859126449217058530817679110430107676803831394579206680796250292396184567413503654090465186527447759820103528177808563712980331982151736983566617255086971723143131596167577600000000000000000000 : ℤ) s15_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 16
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 16) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 16) l * Bv LN32tab QL32 l d) =
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 16 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab16.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 16 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 16 (by norm_num) d EjTab16 SJtab16 (ej16_spec) (s16_spec)]
      have hK : ((floorTab32.getD 16 0 : ℤ)) * ((MjTab32.getD 16 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 16 0 : ℤ) * (16160664116137883445698064949794115583903222493883912068032898602282776732963858606980677775500294125746492405778606146969554032428034881873994912442341587055954643237152435460562098869174340790723056955262231931011291035207980071775490194904105891806941336254914934865920000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 16 (by norm_num) SJtab16 (16160664116137883445698064949794115583903222493883912068032898602282776732963858606980677775500294125746492405778606146969554032428034881873994912442341587055954643237152435460562098869174340790723056955262231931011291035207980071775490194904105891806941336254914934865920000000000000000 : ℤ) s16_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 17
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 17) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 17) l * Bv LN32tab QL32 l d) =
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 17 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab17.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 17 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 17 (by norm_num) d EjTab17 SJtab17 (ej17_spec) (s17_spec)]
      have hK : ((floorTab32.getD 17 0 : ℤ)) * ((MjTab32.getD 17 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 17 0 : ℤ) * (46538098944670132715754329555633717482373270589808993540927634126182998811590099540169628977861254189858683322993973663133065067475226249199601521934398563696710180197576146301346030478461831341697693130136768126112663000809230921741532826629764556285957481256203960975360000000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 17 (by norm_num) SJtab17 (46538098944670132715754329555633717482373270589808993540927634126182998811590099540169628977861254189858683322993973663133065067475226249199601521934398563696710180197576146301346030478461831341697693130136768126112663000809230921741532826629764556285957481256203960975360000000000000000 : ℤ) s17_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 18
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 18) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 18) l * Bv LN32tab QL32 l d) =
          ((((SJtab18.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 18 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab18.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 18 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 18 (by norm_num) d EjTab18 SJtab18 (ej18_spec) (s18_spec)]
      have hK : ((floorTab32.getD 18 0 : ℤ)) * ((MjTab32.getD 18 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 18 0 : ℤ) * (8018488323864718845910828431259059616497551073718582518013139929270693405799106857246953558457827834497969574876685278248343295266222604888528502089139424710311069534814181104932226628261811369099202855752314532660338411133994673986170631921625662117400658055616773331353600000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 18 (by norm_num) SJtab18 (8018488323864718845910828431259059616497551073718582518013139929270693405799106857246953558457827834497969574876685278248343295266222604888528502089139424710311069534814181104932226628261811369099202855752314532660338411133994673986170631921625662117400658055616773331353600000000000000 : ℤ) s18_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 19
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 19) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 19) l * Bv LN32tab QL32 l d) =
          ((((SJtab19.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 19 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab19.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 19 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 19 (by norm_num) d EjTab19 SJtab19 (ej19_spec) (s19_spec)]
      have hK : ((floorTab32.getD 19 0 : ℤ)) * ((MjTab32.getD 19 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 19 0 : ℤ) * (847341854824908452106422160366611888364840987600540971223806627150422359677898700504305959375379233288918505140022559980018715371836674222825480018427717062266998802707268785169379821870584808781784766918255114105302892172945477179360768736955903350904793443978093921304576000000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 19 (by norm_num) SJtab19 (847341854824908452106422160366611888364840987600540971223806627150422359677898700504305959375379233288918505140022559980018715371836674222825480018427717062266998802707268785169379821870584808781784766918255114105302892172945477179360768736955903350904793443978093921304576000000000000 : ℤ) s19_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 20
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 20) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 20) l * Bv LN32tab QL32 l d) =
          ((((SJtab20.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 20 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab20.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 20 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 20 (by norm_num) d EjTab20 SJtab20 (ej20_spec) (s20_spec)]
      have hK : ((floorTab32.getD 20 0 : ℤ)) * ((MjTab32.getD 20 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 20 0 : ℤ) * (22112188364071418276281786205451404698649932052610981809346963308861950407325194354233709995051327734219900142856603641563660822555063387447446493779076487152049284217368415935800704248589959604800780700653083589978852340288258860882493507950179483127777581546556993474312273920000000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 20 (by norm_num) SJtab20 (22112188364071418276281786205451404698649932052610981809346963308861950407325194354233709995051327734219900142856603641563660822555063387447446493779076487152049284217368415935800704248589959604800780700653083589978852340288258860882493507950179483127777581546556993474312273920000000000 : ℤ) s20_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 21
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 21) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 21) l * Bv LN32tab QL32 l d) =
          ((((SJtab21.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 21 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab21.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 21 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 21 (by norm_num) d EjTab21 SJtab21 (ej21_spec) (s21_spec)]
      have hK : ((floorTab32.getD 21 0 : ℤ)) * ((MjTab32.getD 21 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 21 0 : ℤ) * (47869040356155926954287781560530350296986716502713689158879046561138658219947244969725526968829050785795428607913526867082009502655615391146644211341994869693999823166920053895683917894532186371824122151166022295660620658351030194025081349152509403728884469654632875736803265478656000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 21 (by norm_num) SJtab21 (47869040356155926954287781560530350296986716502713689158879046561138658219947244969725526968829050785795428607913526867082009502655615391146644211341994869693999823166920053895683917894532186371824122151166022295660620658351030194025081349152509403728884469654632875736803265478656000000 : ℤ) s21_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 22
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 22) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 22) l * Bv LN32tab QL32 l d) =
          ((((SJtab22.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 22 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab22.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 22 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 22 (by norm_num) d EjTab22 SJtab22 (ej22_spec) (s22_spec)]
      have hK : ((floorTab32.getD 22 0 : ℤ)) * ((MjTab32.getD 22 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 22 0 : ℤ) * (2050915305571059572749516308180963885142257601849468274006325922155828422465480589147596140204311771949787685935240923527906616314112761925791838843521695593826295235745791087441401453698656349091840736842033366384167238797241640828758498101605676565982000883687294663660440387584000000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 22 (by norm_num) SJtab22 (2050915305571059572749516308180963885142257601849468274006325922155828422465480589147596140204311771949787685935240923527906616314112761925791838843521695593826295235745791087441401453698656349091840736842033366384167238797241640828758498101605676565982000883687294663660440387584000000 : ℤ) s22_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 23
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 23) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 23) l * Bv LN32tab QL32 l d) =
          ((((SJtab23.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 23 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab23.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 23 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 23 (by norm_num) d EjTab23 SJtab23 (ej23_spec) (s23_spec)]
      have hK : ((floorTab32.getD 23 0 : ℤ)) * ((MjTab32.getD 23 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 23 0 : ℤ) * (58444895661923260160596148942750504929523313178640666888168978632741962839247219259964954199405176223532224200262912205664029001208032544547831521075185546082347075802022332929439958293370779807153463874824416116897968334894258388119100573882195201771845238270908218284218566374850560000 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 23 (by norm_num) SJtab23 (58444895661923260160596148942750504929523313178640666888168978632741962839247219259964954199405176223532224200262912205664029001208032544547831521075185546082347075802022332929439958293370779807153463874824416116897968334894258388119100573882195201771845238270908218284218566374850560000 : ℤ) s23_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 24
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 24) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 24) l * Bv LN32tab QL32 l d) =
          ((((SJtab24.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 24 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab24.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 24 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 24 (by norm_num) d EjTab24 SJtab24 (ej24_spec) (s24_spec)]
      have hK : ((floorTab32.getD 24 0 : ℤ)) * ((MjTab32.getD 24 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 24 0 : ℤ) * (387348732601927627956807713687558132912546708283936605932633754538440087130585234157030117931748242541267267565418016810558846101266358813897572277851269940406929990454578668437046400473534578447141005334814174528583578213772537634995851067131895960678538015800468960804996435987660800 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 24 (by norm_num) SJtab24 (387348732601927627956807713687558132912546708283936605932633754538440087130585234157030117931748242541267267565418016810558846101266358813897572277851269940406929990454578668437046400473534578447141005334814174528583578213772537634995851067131895960678538015800468960804996435987660800 : ℤ) s24_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
    · -- jj = 25
      have hBt : ∀ d : Fin D.cert.coords.length,
          (∑ i : Fin 32, Tcoef (6 + 25) i * Bv LN32tab QL32 i d) *
          (∑ l : Fin 32, Tcoef (6 + 25) l * Bv LN32tab QL32 l d) =
          ((((SJtab25.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 25 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) *
          ((((SJtab25.getD d 0 : ℤ) : ℝ)) / (((MjTab32.getD 25 0 : ℤ) : ℝ) * QL32 * 2 ^ 32)) :=
        fun d => by
          rw [Btilde_ge7 25 (by norm_num) d EjTab25 SJtab25 (ej25_spec) (s25_spec)]
      have hK : ((floorTab32.getD 25 0 : ℤ)) * ((MjTab32.getD 25 0 : ℤ) ^ 2 * (QL32 : ℤ) ^ 2 * 2 ^ 64) ≤ (NjTab32.getD 25 0 : ℤ) * (26226996390126577628535700169373658611728866914908084074881639901195027429922185598079128917673261802771517440534084483258118076768890676864894880362249892893543985837256879595360760779485501348585431409775394429338252794320977045365226271006376841463448830672524805688105327448184324096 : ℤ) * 10 ^ 17 := by decide +kernel
      have hg := gain_ge 25 (by norm_num) SJtab25 (26226996390126577628535700169373658611728866914908084074881639901195027429922185598079128917673261802771517440534084483258118076768890676864894880362249892893543985837256879595360760779485501348585431409775394429338252794320977045365226271006376841463448830672524805688105327448184324096 : ℤ) s25_sum2 hK
      rw [Finset.sum_congr rfl (fun d _ => hBt d)]
      exact hg
  rw [hsplit]
  have hsum_le : (∑ jj : Fin 26, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) ≤
      ∑ jj : Fin 26, invg (6 + jj) * ∑ d : Fin D.cert.coords.length,
        (∑ i : Fin 32, Tcoef (6 + jj) i * Bv LN32tab QL32 i d) *
        (∑ l : Fin 32, Tcoef (6 + jj) l * Bv LN32tab QL32 l d) :=
    Finset.sum_le_sum fun jj _ => hfloor jj
  have hfloor_sum : (∑ jj : Fin 26, (((floorTab32.getD jj 0 : ℤ) : ℝ)) / (10 ^ 17 : ℝ)) =
      ((5352775096 : ℝ)) / 10 ^ 17 := by
    rw [← Finset.sum_div]
    refine congrArg (· / 10 ^ 17) ?_
    have e1 := Finset.sum_range (fun jj => (((floorTab32.getD jj 0 : ℤ) : ℝ))) (n := 26)
    rw [← e1]
    have hfr := congrArg (fun z : ℤ => (z : ℝ)) floors_range
    push_cast at hfr
    exact hfr
  exact hfloor_sum ▸ hsum_le

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
