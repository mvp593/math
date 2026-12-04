import ArtinPrimitiveRoots.Theta.LocalIntFin03

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- **jq:psi-conductor**: `ψ_v` is trivial on `𝔭^{-d}` and not on `𝔭^{-d-1}` for some `d ≥ 0`
(derived from `AddCharData.trivial_on_F` and `integral`). -/
theorem psi_conductor (A : AddCharData F) (v : FinPlace F) :
    ∃ d : ℕ, (∀ x ∈ ball v (-(d : ℤ)), A.ψ v x = 1) ∧
      ∃ x ∈ ball v (-((d : ℤ) + 1)), A.ψ v x ≠ 1 := by
  classical
  rcases localIntAux_psi_global_trace_witness v with ⟨z, hzIntegral, hzNotInt⟩
  have hlocalNontriv : ∃ x : v.adicCompletion F, A.ψ v x ≠ 1 := by
    by_contra h
    have htriv (x : v.adicCompletion F) : A.ψ v x = 1 := by
      by_contra hx
      exact h ⟨x, hx⟩
    have hfinprod :
        (∏ᶠ w : FinPlace F, A.ψ w (algebraMap F (w.adicCompletion F) z)) =
          A.ψ v (algebraMap F (v.adicCompletion F) z) := by
      apply finprod_eq_single
      intro w hw
      exact A.integral w _ (hzIntegral w hw)
    have hglobal := (A.trivial_on_F z).2
    rw [hfinprod] at hglobal
    have hexp : Complex.exp
        (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) = 1 := by
      rw [htriv] at hglobal
      simpa using hglobal
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hcoef : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · exact_mod_cast Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have hcancel : (2 * Real.pi * Complex.I : ℂ) *
        (-(Algebra.trace ℚ F z : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
      calc
        _ = -(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by ring
    have hneg : -(Algebra.trace ℚ F z : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ hcoef hcancel
    have htrace : (Algebra.trace ℚ F z : ℂ) = (-m : ℂ) := by
      calc
        (Algebra.trace ℚ F z : ℂ) = -(-(Algebra.trace ℚ F z : ℂ)) := by ring
        _ = -(m : ℂ) := by rw [hneg]
    have htraceQ : Algebra.trace ℚ F z = (-m : ℚ) := by exact_mod_cast htrace
    exact hzNotInt ⟨-m, htraceQ⟩
  obtain ⟨x, hx⟩ := hlocalNontriv
  have hx0 : x ≠ 0 := by
    intro hzero
    subst x
    simpa using hx
  have hxVne : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  let k : ℤ := WithZero.log (Valued.v x)
  have hxVal : Valued.v x = WithZero.exp k := by
    simpa [k] using (WithZero.exp_log hxVne).symm
  let N : ℕ := Int.toNat (max 0 k)
  have hkN : k ≤ (N : ℤ) := by
    by_cases hk : 0 ≤ k
    · simp [N, max_eq_right hk, Int.toNat_of_nonneg hk]
    · have hkneg : k < 0 := lt_of_not_ge hk
      simp [N, max_eq_left (le_of_lt hkneg)]
      omega
  have hxBall : x ∈ ball v (-(N : ℤ)) := by
    simp only [ball, Set.mem_setOf_eq, neg_neg]
    rw [hxVal]
    exact WithZero.exp_le_exp.mpr (by exact_mod_cast hkN)
  let P : ℕ → Prop := fun r => ∀ y ∈ ball v (-(r : ℤ)), A.ψ v y = 1
  have hP0 : P 0 := by
    intro y hy
    apply A.integral v y
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simpa [ball] using hy
  have hfail : ∃ r : ℕ, ¬ P r := by
    refine ⟨N, ?_⟩
    intro h
    exact hx (h x hxBall)
  let n : ℕ := Nat.find hfail
  have hnfail : ¬ P n := by simpa [n] using Nat.find_spec hfail
  have hmin (r : ℕ) (hr : r < n) : P r := by
    by_contra hnot
    have hle : Nat.find hfail ≤ r := Nat.find_min' hfail hnot
    omega
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : Nat.find hfail = 0 := by
      simpa [n] using (show n = 0 by omega)
    apply hnfail
    simpa [n, hn0] using hP0
  let d : ℕ := n - 1
  have hdAdd : d + 1 = n := Nat.sub_add_cancel hnpos
  have hPd : P d := hmin d (by omega)
  have hbad : ∃ y : v.adicCompletion F,
      y ∈ ball v (-(n : ℤ)) ∧ A.ψ v y ≠ 1 := by
    by_contra h
    apply hnfail
    intro y hy
    by_contra hψ
    exact h ⟨y, hy, hψ⟩
  refine ⟨d, ?_, ?_⟩
  · intro y hy
    exact hPd y hy
  · obtain ⟨y, hyBall, hyNot⟩ := hbad
    refine ⟨y, ?_, hyNot⟩
    have hcast : (n : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hdAdd.symm
    simpa only [hcast] using hyBall

/-- At `v ∤ 𝔇` the conductor exponent is `0`. -/
theorem psi_conductor_unramified (A : AddCharData F) (v : FinPlace F)
    (hv : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) : ∃ x ∈ ball v (-1), A.ψ v x ≠ 1 := by
  rcases A.unramified v hv with ⟨_, hnontriv⟩
  let π : F := unif v
  have hπ : v.valuation F π = WithZero.exp (-1) := by
    dsimp [π, unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  obtain ⟨x, hx⟩ := hnontriv π hπ
  refine ⟨algebraMap F (v.adicCompletion F) ((x : F) / π), ?_, hx⟩
  change Valued.v (((x : F) / π : F) : v.adicCompletion F) ≤ WithZero.exp 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_div₀]
  calc
    v.valuation F (x : F) / v.valuation F π ≤ 1 / WithZero.exp (-1) := by
      rw [hπ]
      exact div_le_div_of_nonneg_right
        (v.valuation_le_one (R := 𝓞 F) (K := F) (x : 𝓞 F))
        (pos_iff_ne_zero.mpr WithZero.exp_ne_zero).le
    _ = WithZero.exp 1 := by simp


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
