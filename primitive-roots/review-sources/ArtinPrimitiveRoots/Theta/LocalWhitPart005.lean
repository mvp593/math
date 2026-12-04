import ArtinPrimitiveRoots.Theta.LocalWhitPart004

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

theorem localWhitAux_wh_coinv_relation_average_zero (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (s : ℂ)
    (E : Submodule ℂ (L.L → T.V)) (hE : ∀ f ∈ E, IsSection L T s f)
    (f : L.L → T.V) (hf : f ∈ localWhitAux_wh_coinv_relation_span L T A E) :
    ∃ k m, L.m0 ≤ m ∧ localWhitAux_wh_coinv_average L T A k m f = 0 := by
  classical
  obtain ⟨S, hS, hfS⟩ := Submodule.mem_span_finite_of_mem_span hf
  let relGen : E × v.adicCompletion F → (L.L → T.V) := fun p =>
    localWhitAux_wh_coinv_relation L A p.1.1 p.2
  let tsub : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))} → E × v.adicCompletion F :=
    fun z => Classical.choose (Set.mem_range.mp (hS z.2))
  have htsub (z : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))}) :
      relGen (tsub z) = z.1 :=
    Classical.choose_spec (Set.mem_range.mp (hS z.2))
  let depth : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))} → ℕ := fun z =>
    Classical.choose (hE (tsub z).1.1 (tsub z).1.2 |>.2.2)
  have hdepth (z : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))}) :
      L.m0 ≤ depth z ∧ ∀ g, ∀ a ∈ L.Kc (depth z),
        (tsub z).1.1 (g * a) = (tsub z).1.1 g :=
    Classical.choose_spec (hE (tsub z).1.1 (tsub z).1.2 |>.2.2)
  let kdepth : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))} → ℕ := fun z =>
    Classical.choose (localWhitAux_wh_coinv_ball_eventually (v := v) (tsub z).2)
  have hkdepth (z : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))}) :
      (tsub z).2 ∈ ball v (-(kdepth z : ℤ)) :=
    Classical.choose_spec (localWhitAux_wh_coinv_ball_eventually (v := v) (tsub z).2)
  let kfun : (L.L → T.V) → ℕ := fun z =>
    if hz : z ∈ (S : Set (L.L → T.V)) then kdepth ⟨z, hz⟩ else 0
  let depthFun : (L.L → T.V) → ℕ := fun z =>
    if hz : z ∈ (S : Set (L.L → T.V)) then depth ⟨z, hz⟩ else 0
  let k := S.sup kfun
  let m := max L.m0 (S.sup depthFun)
  have hm : L.m0 ≤ m := Nat.le_max_left _ _
  let P := localWhitAux_wh_coinv_average L T A k m
  have hSker : (S : Set (L.L → T.V)) ⊆ LinearMap.ker P := by
    intro z hz
    let zS : {z : L.L → T.V // z ∈ (S : Set (L.L → T.V))} := ⟨z, hz⟩
    let p := tsub zS
    have hp : relGen p = z := htsub zS
    have hkz : kdepth zS ≤ k := by
      have hsup : kfun z ≤ k := by
        simpa [k] using (Finset.le_sup (s := S) (f := kfun) hz)
      have hfun : kfun z = kdepth zS := by
        dsimp [kfun]
        rw [dif_pos hz]
      rw [hfun] at hsup
      exact hsup
    have hkzZ : (kdepth zS : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkz
    have hidx : -(k : ℤ) ≤ -(kdepth zS : ℤ) := neg_le_neg hkzZ
    have ht : p.2 ∈ ball v (-(k : ℤ)) := localWhitAux_wh_ball_anti hidx (hkdepth zS)
    have hdepthle : depth zS ≤ S.sup depthFun := by
      have hsup : depthFun z ≤ S.sup depthFun :=
        Finset.le_sup (s := S) (f := depthFun) hz
      have hfun : depthFun z = depth zS := by
        dsimp [depthFun]
        rw [dif_pos hz]
      rw [hfun] at hsup
      exact hsup
    have hdepthZ : (depth zS : ℤ) ≤ (m : ℤ) := by
      have hdepthNat : depth zS ≤ m := by
        dsimp [m]
        exact Nat.le_trans hdepthle (Nat.le_max_right _ _)
      exact_mod_cast hdepthNat
    have hInv : ∀ u, u ∈ ball v (m : ℤ) →
        rtr (L.n (Multiplicative.ofAdd u)) p.1.1 = p.1.1 := by
      intro u hu
      have hu' : u ∈ ball v (depth zS : ℤ) := localWhitAux_wh_ball_anti hdepthZ hu
      funext g
      change p.1.1 (g * L.n (Multiplicative.ofAdd u)) = p.1.1 g
      exact hdepth zS |>.2 g _ (L.n_Kc (depth zS) (hdepth zS).1 u hu')
    have htrans := localWhitAux_wh_coinv_average_translate L T A k m p.1.1 hInv p.2 ht
    have hrelavg : P (relGen p) = 0 := by
      change localWhitAux_wh_coinv_average L T A k m
        (rtr (L.n (Multiplicative.ofAdd p.2)) p.1.1 - A.ψ v p.2 • p.1.1) = 0
      rw [map_sub, map_smul, htrans]
      simp
    apply LinearMap.mem_ker.mpr
    rw [← hp]
    exact hrelavg
  have hspan : Submodule.span ℂ (S : Set (L.L → T.V)) ≤ LinearMap.ker P :=
    Submodule.span_le.mpr hSker
  have hP := hspan hfS
  exact ⟨k, m, hm, LinearMap.mem_ker.mp hP⟩

theorem localWhitAux_wh_locallyConstant_compactSupport_invariant {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : v.adicCompletion F → V)
    (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) :
    ∃ m : ℕ, ∀ x t, t ∈ ball v (m : ℤ) → φ (x + t) = φ x := by
  classical
  let K := v.adicCompletion F
  let S : Set K := tsupport φ
  let I := Σ x : S, {m : ℕ // ∀ t ∈ ball v (m : ℤ), φ (x.1 + t) = φ x.1}
  let U : I → Set K := fun i => {y | y - i.1.1 ∈ ball v (i.2.1 : ℤ)}
  have hex : ∀ x : S, ∃ m : ℕ, ∀ t ∈ ball v (m : ℤ), φ (x.1 + t) = φ x.1 := by
    intro x
    rcases hφ.exists_open x.1 with ⟨W, hWo, hxW, hconst⟩
    obtain ⟨m, hm⟩ := localWhitAux_wh_ball_subset_nhds x.1 (hWo.mem_nhds hxW)
    exact ⟨m, fun t ht => hconst (x.1 + t) (hm t ht)⟩
  have hUopen (i : I) : IsOpen (U i) := by
    apply (localWhitAux_wh_ball_isOpen (v := v) (i.2.1 : ℤ)).preimage
    exact continuous_id.sub continuous_const
  have hcover : S ⊆ ⋃ i : I, U i := by
    intro x hx
    obtain ⟨m, hm⟩ := hex ⟨x, hx⟩
    refine Set.mem_iUnion.2 ⟨⟨⟨x, hx⟩, ⟨m, hm⟩⟩, ?_⟩
    change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
    rw [sub_self, map_zero]
    exact zero_le
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hUopen hcover
  let m : ℕ := t.sup fun i => i.2.1
  have hdepth (i : I) (hi : i ∈ t) : i.2.1 ≤ m := by
    dsimp [m]
    exact Finset.le_sup (s := t) (f := fun j : I => j.2.1) hi
  have hsmall (x : K) (hx : x ∈ S) (u : K) (hu : u ∈ ball v (m : ℤ)) :
      φ (x + u) = φ x := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
    have hmi : (i.2.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hdepth i hi
    have hu' : u ∈ ball v (i.2.1 : ℤ) := localWhitAux_wh_ball_anti hmi hu
    have hxi' : x - i.1.1 ∈ ball v (i.2.1 : ℤ) := hxi
    have hsum : (x - i.1.1) + u ∈ ball v (i.2.1 : ℤ) := localWhitAux_wh_ball_add hxi' hu'
    calc
      φ (x + u) = φ (i.1.1 + ((x - i.1.1) + u)) := by congr 1 <;> ring
      _ = φ i.1.1 := i.2.2 ((x - i.1.1) + u) hsum
      _ = φ (i.1.1 + (x - i.1.1)) := (i.2.2 (x - i.1.1) hxi').symm
      _ = φ x := by congr 1 <;> ring
  have hzero (x : K) (hx : x ∉ S) : φ x = 0 := by
    by_contra hne
    apply hx
    change x ∈ closure (Function.support φ)
    have hmem : x ∈ Function.support φ := by
      change φ x ≠ 0
      exact hne
    exact subset_closure hmem
  refine ⟨m, ?_⟩
  intro x u hu
  by_cases hx : x ∈ S
  · exact hsmall x hx u hu
  · by_cases hxu : x + u ∈ S
    · have hneg : -u ∈ ball v (m : ℤ) := localWhitAux_wh_ball_neg hu
      have hh := hsmall (x + u) hxu (-u) hneg
      have heq : (x + u) + (-u) = x := by abel
      rw [heq] at hh
      exact hh.symm
    · rw [hzero x hx, hzero (x + u) hxu]

theorem localWhitAux_wh_invariant_compact_support_coset_sum {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : v.adicCompletion F → V) (m : ℕ)
    (hInv : ∀ x t, t ∈ ball v (m : ℤ) → φ (x + t) = φ x) (hc : HasCompactSupport φ) :
    ∃ s : Finset (v.adicCompletion F ⧸ localWhitAux_wh_ball_subgroup (v := v) m),
      ∃ rep : {q // q ∈ s} → v.adicCompletion F,
        (∀ q, rep q ∈ tsupport φ) ∧
        (∀ q, QuotientAddGroup.mk' (localWhitAux_wh_ball_subgroup (v := v) m) (rep q) = q.1) ∧
        ∀ x, φ x = ∑ q : {q // q ∈ s},
          ({y | y - rep q ∈ ball v (m : ℤ)}).indicator (fun _ => φ (rep q)) x := by
  classical
  let K := v.adicCompletion F
  let S : Set K := tsupport φ
  let U : S → Set K := fun a => {x | x - a.1 ∈ ball v (m : ℤ)}
  have hUopen (a : S) : IsOpen (U a) := by
    apply (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)).preimage
    exact continuous_id.sub continuous_const
  have hcover : S ⊆ ⋃ a : S, U a := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    change x - x ∈ ball v (m : ℤ)
    rw [sub_self]
    exact (localWhitAux_wh_ball_subgroup (v := v) m).zero_mem
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hUopen hcover
  let H := localWhitAux_wh_ball_subgroup (v := v) m
  let qmap : K → K ⧸ H := QuotientAddGroup.mk' H
  let s : Finset (K ⧸ H) := t.image (fun a : S => qmap a.1)
  let rep : {q // q ∈ s} → K := fun q =>
    (Classical.choose (Finset.mem_image.mp q.2)).1
  have hrep (q : {q // q ∈ s}) : rep q ∈ S ∧ qmap (rep q) = q.1 := by
    constructor
    · change (Classical.choose (Finset.mem_image.mp q.2)).1 ∈ S
      exact (Classical.choose (Finset.mem_image.mp q.2)).2
    · exact (Classical.choose_spec (Finset.mem_image.mp q.2)).2
  have hzero (x : K) (hx : x ∉ S) : φ x = 0 := by
    by_contra hne
    apply hx
    change x ∈ closure (Function.support φ)
    have hmem : x ∈ Function.support φ := by
      change φ x ≠ 0
      exact hne
    exact subset_closure hmem
  refine ⟨s, rep, (fun q => (hrep q).1), (fun q => (hrep q).2), ?_⟩
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ht hx)
    have hax : a.1 - x ∈ ball v (m : ℤ) := by simpa using localWhitAux_wh_ball_neg hxa
    have hclass : qmap a.1 = qmap x := localWhitAux_wh_quotient_eq_of_sub_mem H hax
    have hqx : qmap x ∈ s := Finset.mem_image.mpr ⟨a, ha, hclass⟩
    let qx : {q // q ∈ s} := ⟨qmap x, hqx⟩
    have hxrepH : x - rep qx ∈ H :=
      localWhitAux_wh_sub_mem_of_quotient_eq H (hrep qx).2.symm
    have hxrep : x - rep qx ∈ ball v (m : ℤ) := hxrepH
    have hvalue : φ x = φ (rep qx) := by
      have h := hInv (rep qx) (x - rep qx) hxrep
      have heq : rep qx + (x - rep qx) = x := by abel
      rw [heq] at h
      exact h
    have hsingle :
        (∑ q : {q // q ∈ s},
          ({y | y - rep q ∈ ball v (m : ℤ)}).indicator (fun _ => φ (rep q)) x) =
          φ (rep qx) := by
      rw [Finset.sum_eq_single_of_mem qx (Finset.mem_univ qx) (by
        intro q _ hne
        have hnot : x ∉ {y | y - rep q ∈ ball v (m : ℤ)} := by
          intro hq
          have hqclass : q.1 = qx.1 := by
            calc
              q.1 = qmap (rep q) := (hrep q).2.symm
              _ = qmap x := (localWhitAux_wh_quotient_eq_of_sub_mem H hq).symm
              _ = qx.1 := rfl
          exact hne (Subtype.ext hqclass)
        simp [hnot])]
      simp [Set.indicator, hxrep]
    calc
      φ x = φ (rep qx) := hvalue
      _ = ∑ q : {q // q ∈ s},
        ({y | y - rep q ∈ ball v (m : ℤ)}).indicator (fun _ => φ (rep q)) x := hsingle.symm
  · rw [hzero x hx]
    symm
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq : x - rep q ∈ ball v (m : ℤ)
    · have hvalue : φ (rep q) = 0 := by
        have h := hInv (rep q) (x - rep q) hq
        have heq : rep q + (x - rep q) = x := by abel
        rw [heq] at h
        exact h.symm.trans (hzero x hx)
      simp [Set.indicator, hq, hvalue]
    · simp [hq]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
