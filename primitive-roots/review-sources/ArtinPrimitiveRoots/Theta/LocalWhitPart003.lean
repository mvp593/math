import ArtinPrimitiveRoots.Theta.LocalWhitPart002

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

theorem localWhitAux_wh_ball_coset_integrand_eq_indicator (A : AddCharData F) (m : ℕ)
    (a : v.adicCompletion F) {V : Type} [AddCommGroup V] [Module ℂ V] (x : V) :
    (fun t => A.ψ v (-t) • (ball v (m : ℤ)).indicator (fun _ => x) (t - a)) =
      ({t | t - a ∈ ball v (m : ℤ)}).indicator (fun _ => A.ψ v (-a) • x) := by
  funext t
  by_cases ht : t - a ∈ ball v (m : ℤ)
  · have hψ : A.ψ v (-t) = A.ψ v (-a) := by
      have huO := localWhitAux_wh_ball_subset_integers (v := v) m ht
      have hψu : A.ψ v (-(t - a)) = 1 := by
        apply A.integral
        exact (v.adicCompletionIntegers F).neg_mem (t - a) huO
      calc
        A.ψ v (-t) = A.ψ v (-((t - a) + a)) := by congr 1 <;> abel
        _ = A.ψ v (-(t - a) + -a) := by congr 1 <;> abel
        _ = A.ψ v (-(t - a)) * A.ψ v (-a) := (A.ψ v).map_add_eq_mul _ _
        _ = A.ψ v (-a) := by rw [hψu]; simp
    simp [Set.indicator, ht, hψ]
  · simp [Set.indicator, ht]

theorem localWhitAux_wh_ball_coset_isOpen (m : ℕ) (a : v.adicCompletion F) :
    IsOpen {t | t - a ∈ ball v (m : ℤ)} := by
  exact (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)).preimage
    (continuous_id.sub continuous_const)

theorem localWhitAux_wh_ball_coset_isCompact (m : ℕ) (a : v.adicCompletion F) :
    IsCompact {t | t - a ∈ ball v (m : ℤ)} := by
  let K := v.adicCompletion F
  let e : K ≃ₜ K := Homeomorph.addRight a
  have heq : {t | t - a ∈ ball v (m : ℤ)} = e '' ball v (m : ℤ) := by
    ext t
    constructor
    · intro ht
      refine ⟨t - a, ht, ?_⟩
      simp [e]
    · rintro ⟨u, hu, rfl⟩
      simpa [e] using hu
  rw [heq]
  exact (localWhitAux_wh_ball_compact (v := v) m).image e.continuous

theorem localWhitAux_wh_indicator_integrable {K V : Type} [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [NormedAddCommGroup V] {μ : Measure K}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    (S : Set K) (hS : IsCompact S) (x : V) : Integrable (S.indicator (fun _ => x)) μ := by
  have hmeas : MeasurableSet S := hS.isClosed.measurableSet
  have hfinite : μ S ≠ ⊤ := hS.measure_ne_top
  exact (integrableOn_const hfinite).integrable_indicator hmeas

def localWhitAux_wh_ball_subgroup (m : ℕ) : AddSubgroup (v.adicCompletion F) where
  carrier := ball v (m : ℤ)
  zero_mem' := by
    change Valued.v (0 : v.adicCompletion F) ≤ WithZero.exp (-(m : ℤ))
    rw [map_zero]
    exact zero_le
  add_mem' := by
    intro x y hx hy
    exact localWhitAux_wh_ball_add hx hy
  neg_mem' := by
    intro x hx
    exact localWhitAux_wh_ball_neg hx

def localWhitAux_wh_integer_ball (m : ℕ) : AddSubgroup (v.adicCompletionIntegers F) :=
  (localWhitAux_wh_ball_subgroup (v := v) m).comap
    (v.adicCompletionIntegers F).subtype.toAddMonoidHom

theorem localWhitAux_wh_integer_ball_quotient_finite (m : ℕ) :
    Finite ((v.adicCompletionIntegers F) ⧸ localWhitAux_wh_integer_ball (v := v) m) := by
  classical
  let O := v.adicCompletionIntegers F
  let H := localWhitAux_wh_integer_ball (v := v) m
  let U : O → Set (v.adicCompletion F) := fun a => {x | x - a.1 ∈ ball v (m : ℤ)}
  have hUopen (a : O) : IsOpen (U a) := by
    apply (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)).preimage
    exact continuous_id.sub continuous_const
  have hcover : (O : Set (v.adicCompletion F)) ⊆ ⋃ a : O, U a := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    change x - x ∈ ball v (m : ℤ)
    change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
    rw [sub_self, map_zero]
    exact zero_le
  obtain ⟨t, ht⟩ :=
    (localWhitAux_wh_adicIntegers_compact (v := v)).elim_finite_subcover U hUopen hcover
  let f : t → O ⧸ H := fun a => QuotientAddGroup.mk' H a.1
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ht x.2)
    refine ⟨⟨a, ha⟩, ?_⟩
    apply (QuotientAddGroup.mk'_eq_mk' H).2
    have hmem : x - a ∈ H := by
      change (x.1 - a.1 : v.adicCompletion F) ∈ ball v (m : ℤ)
      exact hxa
    exact ⟨x - a, hmem, by abel⟩
  exact Finite.of_surjective f hsurj

theorem localWhitAux_wh_quotient_eq_of_sub_mem {K : Type} [AddCommGroup K]
    (H : AddSubgroup K) {x y : K} (hxy : x - y ∈ H) :
    QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y := by
  apply (QuotientAddGroup.mk'_eq_mk' H).2
  refine ⟨y - x, ?_, by abel⟩
  simpa using H.neg_mem hxy

theorem localWhitAux_wh_sub_mem_of_quotient_eq {K : Type} [AddCommGroup K]
    (H : AddSubgroup K) {x y : K}
    (hxy : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y) : x - y ∈ H := by
  obtain ⟨z, hz, hsum⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp hxy
  have hsub : x - y = -z := by rw [← hsum]; abel
  rw [hsub]
  exact H.neg_mem hz

def localWhitAux_wh_coinv_ball_group (i : ℤ) : AddSubgroup (v.adicCompletion F) where
  carrier := ball v i
  zero_mem' := by
    change Valued.v (0 : v.adicCompletion F) ≤ WithZero.exp (-i)
    rw [map_zero]
    exact zero_le
  add_mem' := by
    intro x y hx hy
    exact localWhitAux_wh_ball_add hx hy
  neg_mem' := by
    intro x hx
    exact localWhitAux_wh_ball_neg hx

def localWhitAux_wh_coinv_large_ball (k : ℕ) : AddSubgroup (v.adicCompletion F) :=
  localWhitAux_wh_coinv_ball_group (v := v) (-(k : ℤ))

def localWhitAux_wh_coinv_small_ball (k m : ℕ) : AddSubgroup (localWhitAux_wh_coinv_large_ball (v := v) k) :=
  (localWhitAux_wh_coinv_ball_group (v := v) (m : ℤ)).comap
    (localWhitAux_wh_coinv_large_ball (v := v) k).subtype

theorem localWhitAux_wh_coinv_quotient_finite (k m : ℕ) :
    Finite (localWhitAux_wh_coinv_large_ball (v := v) k ⧸ localWhitAux_wh_coinv_small_ball (v := v) k m) := by
  classical
  let U := localWhitAux_wh_coinv_large_ball (v := v) k
  let H := localWhitAux_wh_coinv_small_ball (v := v) k m
  let Q := U ⧸ H
  let C : Set (v.adicCompletion F) := ball v (-(k : ℤ))
  let V : U → Set (v.adicCompletion F) := fun a => {x | x - a.1 ∈ ball v (m : ℤ)}
  have hVopen (a : U) : IsOpen (V a) := by
    apply (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)).preimage
    exact continuous_id.sub continuous_const
  have hcover : C ⊆ ⋃ a : U, V a := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    change x - x ∈ ball v (m : ℤ)
    change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
    rw [sub_self, map_zero]
    exact zero_le
  obtain ⟨t, ht⟩ := (localWhitAux_wh_ball_compact_int (v := v) (-(k : ℤ))).elim_finite_subcover
    V hVopen hcover
  let f : t → Q := fun a => QuotientAddGroup.mk' H a.1
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ht x.2)
    refine ⟨⟨a, ha⟩, ?_⟩
    have hmem : x - a ∈ H := by
      change ((x - a : U) : v.adicCompletion F) ∈ ball v (m : ℤ)
      exact hxa
    exact (localWhitAux_wh_quotient_eq_of_sub_mem H hmem).symm
  exact Finite.of_surjective f hsurj

noncomputable def localWhitAux_wh_coinv_rep (k m : ℕ)
    (q : localWhitAux_wh_coinv_large_ball (v := v) k ⧸ localWhitAux_wh_coinv_small_ball (v := v) k m) :
    localWhitAux_wh_coinv_large_ball (v := v) k :=
  Classical.choose (QuotientAddGroup.mk'_surjective
    (localWhitAux_wh_coinv_small_ball (v := v) k m) q)

theorem localWhitAux_wh_coinv_rep_class (k m : ℕ)
    (q : localWhitAux_wh_coinv_large_ball (v := v) k ⧸ localWhitAux_wh_coinv_small_ball (v := v) k m) :
    QuotientAddGroup.mk' (localWhitAux_wh_coinv_small_ball (v := v) k m) (localWhitAux_wh_coinv_rep (v := v) k m q) = q :=
  Classical.choose_spec (QuotientAddGroup.mk'_surjective
    (localWhitAux_wh_coinv_small_ball (v := v) k m) q)

noncomputable def localWhitAux_wh_coinv_average (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (k m : ℕ) :
    (L.L → T.V) →ₗ[ℂ] (L.L → T.V) := by
  classical
  let U := localWhitAux_wh_coinv_large_ball (v := v) k
  let H := localWhitAux_wh_coinv_small_ball (v := v) k m
  let Q := U ⧸ H
  letI : Finite Q := localWhitAux_wh_coinv_quotient_finite (v := v) k m
  letI : Fintype Q := Fintype.ofFinite Q
  refine
    { toFun := fun f => ((Fintype.card Q : ℂ)⁻¹) •
        ∑ q : Q, A.ψ v (-((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F)) •
          rtr (L.n (Multiplicative.ofAdd
            ((localWhitAux_wh_coinv_rep (v := v) k m q : U) : v.adicCompletion F))) f
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext x
    simp [Finset.sum_add_distrib, smul_add, rtr]
  · intro c f
    funext x
    simp [Finset.smul_sum, smul_smul, rtr, mul_comm, mul_left_comm, mul_assoc]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
