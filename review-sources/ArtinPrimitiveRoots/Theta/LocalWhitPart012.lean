import ArtinPrimitiveRoots.Theta.LocalWhitPart011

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


theorem localWhitAux_localCoeff_psi_div_ideal (A : AddCharData F) (v : FinPlace F)
    (a : 𝓞 F) (ha : a ∈ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / unif v)) = 1 := by
  let K := v.adicCompletion F
  let π : F := unif v
  have hπ : v.valuation F π = WithZero.exp (-1 : ℤ) := by
    dsimp [π, unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hvala : v.valuation F (a : F) ≤ WithZero.exp (-1 : ℤ) := by
    have hlt : v.valuation F (a : F) < 1 :=
      (v.valuation_lt_one_iff_mem (K := F) a).2 ha
    by_cases ha0 : (a : F) = 0
    · simp [ha0]
    · have hne : v.valuation F (a : F) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ha0
      lift v.valuation F (a : F) to ℤ using hne with n hn
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      have hnlt : n < 0 := hlt
      exact WithZero.exp_le_exp.mpr (by omega)
  have hquot : v.valuation F ((a : F) / π) ≤ 1 := by
    rw [map_div₀, hπ]
    by_cases ha0 : (a : F) = 0
    · simp [ha0]
    · have hne : v.valuation F (a : F) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ha0
      lift v.valuation F (a : F) to ℤ using hne with n hn
      have hlt : v.valuation F (a : F) < 1 :=
        (v.valuation_lt_one_iff_mem (K := F) a).2 ha
      rw [← hn] at hlt
      simp only [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      have hnlt : n < 0 := hlt
      have hnle : n ≤ -1 := by omega
      calc
        WithZero.exp n / WithZero.exp (-1) = WithZero.exp n * WithZero.exp 1 := by
          rw [div_eq_mul_inv]
          simp
        _ = WithZero.exp (n + 1) := by rw [← WithZero.exp_add]
        _ ≤ WithZero.exp 0 := by
          rw [WithZero.exp_le_exp]
          omega
  have hmem : algebraMap F K ((a : F) / π) ∈ v.adicCompletionIntegers F := by
    change Valued.v ((((a : F) / π : F) : K)) ≤ 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hquot
  exact A.integral v _ hmem

theorem localWhitAux_localCoeff_psi_rep_eq (A : AddCharData F) (v : FinPlace F)
    (a b : 𝓞 F) (h : Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / unif v)) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / unif v)) := by
  have hab : a - b ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      Ideal.Quotient.mk v.asIdeal (a - b) =
          Ideal.Quotient.mk v.asIdeal a - Ideal.Quotient.mk v.asIdeal b := by simp
      _ = 0 := sub_eq_zero.mpr h
  have harg : (a : F) / unif v = (b : F) / unif v + ((a - b : 𝓞 F) : F) / unif v := by
    push_cast
    ring
  rw [harg, map_add, AddChar.map_add_eq_mul,
    localWhitAux_localCoeff_psi_div_ideal A v (a - b) hab, mul_one]

theorem localWhitAux_gaussLoc_zero (D : FieldData F) (A : AddCharData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) :
    gaussLoc D A v 0 = -(((qv v : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  classical
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let Q := 𝓞 F ⧸ v.asIdeal
  have hqpos : 0 < Ideal.absNorm v.asIdeal := by
    have hq := NumberField.HeightOneSpectrum.one_lt_absNorm v
    omega
  letI : Finite Q := (Ideal.absNorm_ne_zero_iff v.asIdeal).mp hqpos.ne'
  letI : Fintype Q := Fintype.ofFinite _
  let π : F := unif v
  have hπ : v.valuation F π = WithZero.exp (-1 : ℤ) := by
    dsimp [π, unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  obtain ⟨_, hnontriv⟩ := A.unramified v hd
  obtain ⟨a, haψ⟩ := hnontriv π hπ
  let X : Q := Ideal.Quotient.mk v.asIdeal a
  have he (x : Q) : residue v (algebraMap (𝓞 F) F x.out) = x := by
    rw [localWhitAux_localCoeff_residue_int]
    simp
  let ψbar : Q → ℂ := fun x => A.ψ v
    (algebraMap F (v.adicCompletion F) (((x.out : 𝓞 F) : F) / π))
  have hψrep (b c : 𝓞 F)
      (hbc : Ideal.Quotient.mk v.asIdeal b = Ideal.Quotient.mk v.asIdeal c) :
      A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / π)) =
        A.ψ v (algebraMap F (v.adicCompletion F) ((c : F) / π)) := by
    exact localWhitAux_localCoeff_psi_rep_eq A v b c hbc
  have hψadd (x y : Q) : ψbar (x + y) = ψbar x * ψbar y := by
    dsimp [ψbar]
    have hclass : Ideal.Quotient.mk v.asIdeal (x + y).out =
        Ideal.Quotient.mk v.asIdeal (x.out + y.out) := by simp
    rw [localWhitAux_localCoeff_psi_rep_eq A v (x + y).out (x.out + y.out) hclass]
    have hargK : algebraMap F (v.adicCompletion F)
        ((((x.out + y.out : 𝓞 F) : F) / π)) =
      algebraMap F (v.adicCompletion F) (((x.out : 𝓞 F) : F) / π) +
        algebraMap F (v.adicCompletion F) (((y.out : 𝓞 F) : F) / π) := by
      simp only [map_div₀, map_add]
      ring
    rw [hargK, AddChar.map_add_eq_mul]
  have hψzero : ψbar 0 = 1 := by
    have hmk0 : Ideal.Quotient.mk v.asIdeal (0 : Q).out = 0 := by simp
    have h0mem : (0 : Q).out ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    simpa [ψbar, π] using localWhitAux_localCoeff_psi_div_ideal A v (0 : Q).out h0mem
  have hXψ : ψbar X ≠ 1 := by
    have hclass : Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal X.out := by
      calc
        Ideal.Quotient.mk v.asIdeal a = X := rfl
        _ = Ideal.Quotient.mk v.asIdeal X.out := by simp
    have hrep := hψrep X.out a hclass.symm
    have hrep' : ψbar X = A.ψ v
        (algebraMap F (v.adicCompletion F) ((a : F) / π)) := by
      simpa [ψbar] using hrep
    rw [hrep']
    exact haψ
  have hsumzero : (∑ x : Q, ψbar x) = 0 := by
    have hshift : (∑ x : Q, ψbar (X + x)) = ∑ x : Q, ψbar x := by
      exact Fintype.sum_equiv (Equiv.addLeft X) (fun x : Q => ψbar (X + x)) ψbar
        (by intro x; rfl)
    have hfactor : (∑ x : Q, ψbar (X + x)) = ψbar X * ∑ x : Q, ψbar x := by
      rw [show (∑ x : Q, ψbar (X + x)) = ∑ x : Q, ψbar X * ψbar x by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hψadd]]
      rw [Finset.mul_sum]
    have hmul : (ψbar X - 1) * ∑ x : Q, ψbar x = 0 := by
      calc
        (ψbar X - 1) * ∑ x : Q, ψbar x =
            ψbar X * ∑ x : Q, ψbar x - ∑ x : Q, ψbar x := by ring
        _ = 0 := by rw [← hfactor, hshift]; ring
    rcases mul_eq_zero.mp hmul with h | h
    · exact (hXψ (sub_eq_zero.mp h)).elim
    · exact h
  have hsumchi : (∑ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) 0 * ψbar x) = -1 := by
    have hterm (x : Q) : chiPow D v (algebraMap (𝓞 F) F x.out) 0 =
        if x = 0 then 0 else 1 := by
      rw [chiPow]
      rw [he x]
      by_cases hx : x = 0 <;> simp [hx]
    have hsplit : (∑ x : Q, (if x = 0 then 0 else ψbar x)) =
        (∑ x : Q, ψbar x) - ψbar 0 := by
      calc
        _ = ∑ x ∈ Finset.univ.erase (0 : Q), ψbar x := by
          have hsub : Finset.univ.erase (0 : Q) ⊆ Finset.univ := Finset.erase_subset _ _
          have hzero : ∀ x ∈ Finset.univ, x ∉ Finset.univ.erase (0 : Q) →
              (if x = 0 then 0 else ψbar x) = 0 := by
            intro x hx hnot
            have hx0 : x = 0 := by
              by_contra hne
              exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
            simp [hx0]
          have hsumE := Finset.sum_subset hsub hzero
          calc
            _ = ∑ x ∈ Finset.univ, (if x = 0 then 0 else ψbar x) := by rfl
            _ = ∑ x ∈ Finset.univ.erase (0 : Q), (if x = 0 then 0 else ψbar x) := hsumE.symm
            _ = _ := by
              apply Finset.sum_congr rfl
              intro x hx
              have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
              simp [hne]
        _ = (∑ x : Q, ψbar x) - ψbar 0 := by
          have hfull : (∑ x : Q, ψbar x) =
              (∑ x ∈ Finset.univ.erase (0 : Q), ψbar x) + ψbar 0 := by
            simpa using Finset.sum_erase_add Finset.univ ψbar (Finset.mem_univ (0 : Q))
          rw [hfull]
          ring
    simp_rw [hterm, ite_mul, zero_mul, one_mul]
    rw [hsplit, hsumzero, hψzero]
    ring
  have htsum : (∑ᶠ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) 0 * ψbar x) = -1 := by
    rw [finsum_eq_finsetSum_of_support_subset
      (fun x : Q => chiPow D v (algebraMap (𝓞 F) F x.out) 0 * ψbar x)
      (s := Finset.univ) (by intro x hx; simp)]
    exact hsumchi
  unfold gaussLoc
  change ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) *
      (∑ᶠ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) 0 * ψbar x) = _
  rw [htsum]
  simp [qv]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
