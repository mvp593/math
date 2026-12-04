import ArtinPrimitiveRoots.Theta.LocalWhitPart003

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_wh_coinv_rtr_add (L : FinLocalCover D H v) {V : Type}
    (x y : v.adicCompletion F) (f : L.L → V) :
    rtr (L.n (Multiplicative.ofAdd x))
        (rtr (L.n (Multiplicative.ofAdd y)) f) =
      rtr (L.n (Multiplicative.ofAdd (x + y))) f := by
  have hn : L.n (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) =
      L.n (Multiplicative.ofAdd (x + y)) := by
    rw [← map_mul]
    congr 1
  funext g
  change f ((g * L.n (Multiplicative.ofAdd x)) * L.n (Multiplicative.ofAdd y)) =
    f (g * L.n (Multiplicative.ofAdd (x + y)))
  rw [mul_assoc, hn]

theorem localWhitAux_wh_coinv_ball_eventually (t : v.adicCompletion F) :
    ∃ k : ℕ, t ∈ ball v (-(k : ℤ)) := by
  by_cases ht0 : t = 0
  · subst t
    exact ⟨0, by simp [ball]⟩
  have hvne : Valued.v t ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 ht0
  have hvinvne : (Valued.v t)⁻¹ ≠ 0 := inv_ne_zero hvne
  obtain ⟨k, hk⟩ := WithZero.exists_exp_neg_natCast_lt hvinvne
  have hposvi : 0 < (Valued.v t)⁻¹ := pos_iff_ne_zero.mpr hvinvne
  have hpose : 0 < WithZero.exp (-(k : ℤ)) :=
    pos_iff_ne_zero.mpr WithZero.exp_ne_zero
  have hbound : Valued.v t < WithZero.exp (k : ℤ) := by
    have h := (inv_lt_inv₀ hposvi hpose).2 hk
    calc
      Valued.v t = ((Valued.v t)⁻¹)⁻¹ := by rw [inv_inv]
      _ < (WithZero.exp (-(k : ℤ)))⁻¹ := h
      _ = WithZero.exp (k : ℤ) := by rw [WithZero.exp_neg, inv_inv]
  refine ⟨k, ?_⟩
  change Valued.v t ≤ WithZero.exp (-(-(k : ℤ)))
  rw [neg_neg]
  exact hbound.le

theorem localWhitAux_wh_coinv_weighted_term_eq (L : FinLocalCover D H v)
    {T : TorusRep D H v} (A : AddCharData F) (k m : ℕ) (f : L.L → T.V)
    (hInv : ∀ u, u ∈ ball v (m : ℤ) →
      rtr (L.n (Multiplicative.ofAdd u)) f = f)
    (a b : localWhitAux_wh_coinv_large_ball (v := v) k)
    (hab : QuotientAddGroup.mk' (localWhitAux_wh_coinv_small_ball (v := v) k m) a =
      QuotientAddGroup.mk' (localWhitAux_wh_coinv_small_ball (v := v) k m) b) :
    A.ψ v (-a.1) • rtr (L.n (Multiplicative.ofAdd a.1)) f =
      A.ψ v (-b.1) • rtr (L.n (Multiplicative.ofAdd b.1)) f := by
  let H := localWhitAux_wh_coinv_small_ball (v := v) k m
  have hab' : a - b ∈ H := localWhitAux_wh_sub_mem_of_quotient_eq H hab
  have hba' : b - a ∈ H := by simpa using H.neg_mem hab'
  have hba : (b.1 - a.1 : v.adicCompletion F) ∈ ball v (m : ℤ) := hba'
  have hψ : A.ψ v (b.1 - a.1) = 1 := by
    apply A.integral
    exact localWhitAux_wh_ball_subset_integers (v := v) m hba
  have hchar : A.ψ v (-a.1) = A.ψ v (-b.1) := by
    have harg : -a.1 = -b.1 + (b.1 - a.1) := by abel
    rw [harg, (A.ψ v).map_add_eq_mul, hψ, mul_one]
  have htrans : rtr (L.n (Multiplicative.ofAdd a.1)) f =
      rtr (L.n (Multiplicative.ofAdd b.1)) f := by
    have habsum : b.1 = a.1 + (b.1 - a.1) := by abel
    calc
      rtr (L.n (Multiplicative.ofAdd a.1)) f =
          rtr (L.n (Multiplicative.ofAdd a.1))
            (rtr (L.n (Multiplicative.ofAdd (b.1 - a.1))) f) := by rw [hInv _ hba]
      _ = rtr (L.n (Multiplicative.ofAdd (a.1 + (b.1 - a.1)))) f :=
            localWhitAux_wh_coinv_rtr_add L a.1 (b.1 - a.1) f
      _ = rtr (L.n (Multiplicative.ofAdd b.1)) f :=
            congrArg (fun z => rtr (L.n (Multiplicative.ofAdd z)) f) habsum.symm
  rw [hchar, htrans]

theorem localWhitAux_wh_coinv_average_translate (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (k m : ℕ) (f : L.L → T.V)
    (hInv : ∀ u, u ∈ ball v (m : ℤ) →
      rtr (L.n (Multiplicative.ofAdd u)) f = f)
    (t : v.adicCompletion F) (ht : t ∈ ball v (-(k : ℤ))) :
    localWhitAux_wh_coinv_average L T A k m (rtr (L.n (Multiplicative.ofAdd t)) f) =
      A.ψ v t • localWhitAux_wh_coinv_average L T A k m f := by
  classical
  let U := localWhitAux_wh_coinv_large_ball (v := v) k
  let H := localWhitAux_wh_coinv_small_ball (v := v) k m
  let Q := U ⧸ H
  letI : Finite Q := localWhitAux_wh_coinv_quotient_finite (v := v) k m
  letI : Fintype Q := Fintype.ofFinite Q
  let tU : U := ⟨t, ht⟩
  let qt : Q := QuotientAddGroup.mk' H tU
  let term : Q → (L.L → T.V) := fun q =>
    A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
      rtr (L.n (Multiplicative.ofAdd
        ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F))) f
  have hclass (q : Q) :
      QuotientAddGroup.mk' H
          (localWhitAux_wh_coinv_rep (v := v) k m q + tU) =
        QuotientAddGroup.mk' H (localWhitAux_wh_coinv_rep (v := v) k m (q + qt)) := by
    calc
      QuotientAddGroup.mk' H (localWhitAux_wh_coinv_rep (v := v) k m q + tU) =
          QuotientAddGroup.mk' H (localWhitAux_wh_coinv_rep (v := v) k m q) + qt := by
            simp [qt, map_add]
      _ = q + qt := by rw [localWhitAux_wh_coinv_rep_class]
      _ = QuotientAddGroup.mk' H (localWhitAux_wh_coinv_rep (v := v) k m (q + qt)) := by
            rw [localWhitAux_wh_coinv_rep_class]
  have hterm (q : Q) :
      A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
          rtr (L.n (Multiplicative.ofAdd
            ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)))
            (rtr (L.n (Multiplicative.ofAdd t)) f) =
        A.ψ v t • term (q + qt) := by
    let a := localWhitAux_wh_coinv_rep (v := v) k m q
    let b := localWhitAux_wh_coinv_rep (v := v) k m (q + qt)
    have hchar : A.ψ v (-a.1) = A.ψ v t * A.ψ v (-(a.1 + t)) := by
      have harg : -a.1 = -(a.1 + t) + t := by abel
      rw [harg, (A.ψ v).map_add_eq_mul, mul_comm]
    have htr := localWhitAux_wh_coinv_rtr_add L a.1 t f
    have hweighted := localWhitAux_wh_coinv_weighted_term_eq L A k m f hInv
      (a + tU) b (hclass q)
    change A.ψ v (-a.1) •
        rtr (L.n (Multiplicative.ofAdd a.1))
          (rtr (L.n (Multiplicative.ofAdd t)) f) =
      A.ψ v t • (A.ψ v (-b.1) •
        rtr (L.n (Multiplicative.ofAdd b.1)) f)
    rw [htr, hchar]
    rw [mul_smul]
    exact congrArg (fun z => A.ψ v t • z) hweighted
  have hsum :
      (∑ q : Q,
        A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
          rtr (L.n (Multiplicative.ofAdd
            ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)))
            (rtr (L.n (Multiplicative.ofAdd t)) f)) =
      A.ψ v t • ∑ q : Q, term q := by
    calc
      _ = ∑ q : Q, A.ψ v t • term (q + qt) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hterm q
      _ = A.ψ v t • ∑ q : Q, term (q + qt) := by rw [Finset.smul_sum]
      _ = A.ψ v t • ∑ q : Q, term q := by
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight qt) _ _ (by intro q; rfl)
  change ((Fintype.card Q : ℂ)⁻¹) •
      (∑ q : Q,
        A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
          rtr (L.n (Multiplicative.ofAdd
            ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)))
            (rtr (L.n (Multiplicative.ofAdd t)) f)) =
      A.ψ v t • (((Fintype.card Q : ℂ)⁻¹) • ∑ q : Q, term q)
  rw [hsum]
  simp [smul_smul, mul_comm]

def localWhitAux_wh_coinv_relation (L : FinLocalCover D H v) {T : TorusRep D H v}
    (A : AddCharData F)
    (f : L.L → T.V) (t : v.adicCompletion F) : L.L → T.V :=
  rtr (L.n (Multiplicative.ofAdd t)) f - A.ψ v t • f

def localWhitAux_wh_coinv_relation_span (L : FinLocalCover D H v) (T : TorusRep D H v)
    (A : AddCharData F) (E : Submodule ℂ (L.L → T.V)) :
    Submodule ℂ (L.L → T.V) :=
  Submodule.span ℂ (Set.range fun p : E × v.adicCompletion F =>
    localWhitAux_wh_coinv_relation L A p.1.1 p.2)

theorem localWhitAux_wh_coinv_average_zero_mem (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (k m : ℕ)
    (E : Submodule ℂ (L.L → T.V)) (f : L.L → T.V) (hf : f ∈ E)
    (havg : localWhitAux_wh_coinv_average L T A k m f = 0) :
    f ∈ localWhitAux_wh_coinv_relation_span L T A E := by
  classical
  let U := localWhitAux_wh_coinv_large_ball (v := v) k
  let H := localWhitAux_wh_coinv_small_ball (v := v) k m
  let Q := U ⧸ H
  letI : Finite Q := localWhitAux_wh_coinv_quotient_finite (v := v) k m
  letI : Fintype Q := Fintype.ofFinite Q
  let N : ℂ := (Fintype.card Q : ℂ)
  let term : Q → (L.L → T.V) := fun q =>
    A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
      rtr (L.n (Multiplicative.ofAdd
        ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F))) f
  let relterm : Q → (L.L → T.V) := fun q =>
    A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
      localWhitAux_wh_coinv_relation L A f ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)
  have hψ (q : Q) :
      A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) *
          A.ψ v ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F) = 1 := by
    rw [← (A.ψ v).map_add_eq_mul]
    simp
  have hsumEq :
      (∑ q : Q, relterm q) = (∑ q : Q, term q) - N • f := by
    calc
      _ = ∑ q : Q,
          (A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
            rtr (L.n (Multiplicative.ofAdd
              ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F))) f -
            A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
              (A.ψ v ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F) • f)) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp [relterm, localWhitAux_wh_coinv_relation, smul_sub, smul_smul]
      _ = (∑ q : Q, term q) -
          ∑ q : Q,
            (A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) *
              A.ψ v ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) • f := by
        rw [Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        rw [smul_smul]
      _ = (∑ q : Q, term q) - N • f := by
        simp [hψ, N, Nat.cast_smul_eq_nsmul]
  have hNnat : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
  have hN : N ≠ 0 := by
    dsimp [N]
    exact Nat.cast_ne_zero.mpr hNnat
  have hsumZero : (N⁻¹) • (∑ q : Q, term q) = 0 := by
    simpa [localWhitAux_wh_coinv_average, term, N] using havg
  have hrawZero : (∑ q : Q, term q) = 0 := by
    rcases smul_eq_zero.mp hsumZero with hzero | hzero
    · exact (inv_ne_zero hN hzero).elim
    · exact hzero
  have hrelSum : (∑ q : Q, relterm q) ∈ localWhitAux_wh_coinv_relation_span L T A E := by
    apply Submodule.sum_mem
    intro q hq
    apply (localWhitAux_wh_coinv_relation_span L T A E).smul_mem
    apply Submodule.subset_span
    exact ⟨(⟨f, hf⟩, (localWhitAux_wh_coinv_rep (v := v) k m q : U)), rfl⟩
  have hscale : (-(N⁻¹)) • (∑ q : Q, relterm q) = f := by
    rw [hsumEq, hrawZero]
    calc
      (-(N⁻¹)) • (0 - N • f) = (-(N⁻¹)) • ((-N) • f) := by simp
      _ = ((-(N⁻¹)) * (-N)) • f := by rw [smul_smul]
      _ = f := by
        have hcoeff : (-(N⁻¹)) * (-N) = 1 := by
          field_simp
        rw [hcoeff, one_smul]
  have := (localWhitAux_wh_coinv_relation_span L T A E).smul_mem (-(N⁻¹)) hrelSum
  rw [hscale] at this
  exact this


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
