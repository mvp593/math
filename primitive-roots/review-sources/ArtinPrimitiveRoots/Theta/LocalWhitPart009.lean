import ArtinPrimitiveRoots.Theta.LocalWhitPart008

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

set_option maxHeartbeats 0 in
/-- **wh:coinvariants** (left exactness of `ψ`-twisted coinvariants, Bernstein–Zelevinsky): a
Whittaker functional on an `rtr`-stable subspace of `I(T, s)` extends to `I(T, s)`. -/
theorem whittaker_extend (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (s : ℂ) (W : Submodule ℂ (L.L → T.V)) (hW : W ≤ sectionSpace L T s) (hst : IsRtrStable W)
    (Λ : (L.L → T.V) →ₗ[ℂ] ℂ) (hΛ : IsWhittakerOn L A W Λ) :
    ∃ Λ' : (L.L → T.V) →ₗ[ℂ] ℂ, IsWhittakerOn L A (sectionSpace L T s) Λ' ∧
      ∀ f ∈ W, Λ' f = Λ f := by
  classical
  let I := sectionSpace L T s
  let RI := localWhitAux_wh_coinv_relation_span L T A I
  let RW := localWhitAux_wh_coinv_relation_span L T A W
  have hRIle : RI ≤ I := by
    apply Submodule.span_le.mpr
    rintro z ⟨p, rfl⟩
    have hrt : rtr (L.n (Multiplicative.ofAdd p.2)) p.1.1 ∈ I := by
      change IsSection L T s (rtr (L.n (Multiplicative.ofAdd p.2)) p.1.1)
      exact IsSection.rtr p.1.2 (L.n (Multiplicative.ofAdd p.2))
    have hsmul : A.ψ v p.2 • p.1.1 ∈ I := I.smul_mem (A.ψ v p.2) p.1.2
    exact I.sub_mem hrt hsmul
  have hRWleRI : RW ≤ RI := by
    apply Submodule.span_le.mpr
    rintro z ⟨p, rfl⟩
    exact Submodule.subset_span
      ⟨(⟨p.1.1, hW p.1.2⟩, p.2), rfl⟩
  have hΛzeroRW : RW ≤ LinearMap.ker Λ := by
    apply Submodule.span_le.mpr
    rintro z ⟨p, rfl⟩
    have h := hΛ p.1.1 p.1.2 p.2
    change Λ (rtr (L.n (Multiplicative.ofAdd p.2)) p.1.1 - A.ψ v p.2 • p.1.1) = 0
    rw [map_sub, map_smul, h]
    simp
  let R : Submodule ℂ I := Submodule.comap I.subtype RI
  let WI : Submodule ℂ I := Submodule.comap I.subtype W
  letI : AddCommGroup (↥WI) := inferInstance
  letI : Module ℂ (↥WI) := inferInstance
  let qW : WI →ₗ[ℂ] I ⧸ R := R.mkQ.comp WI.subtype
  let lambdaW : WI →ₗ[ℂ] ℂ := Λ.comp (I.subtype.comp WI.subtype)
  have hker : LinearMap.ker qW ≤ LinearMap.ker lambdaW := by
    intro x hx
    have hq : qW x = 0 := LinearMap.mem_ker.mp hx
    have hxR : WI.subtype x ∈ R := by
      have hxker : WI.subtype x ∈ LinearMap.ker R.mkQ := LinearMap.mem_ker.mpr hq
      simpa [Submodule.ker_mkQ] using hxker
    have hxRI : I.subtype (WI.subtype x) ∈ RI := hxR
    let f : L.L → T.V := I.subtype (WI.subtype x)
    have hfW : f ∈ W := x.2
    have hfsec : IsSection L T s f := (WI.subtype x).2
    obtain ⟨k, m, hm, havg⟩ := localWhitAux_wh_coinv_relation_average_zero
      L T A s I (by intro g hg; exact hg) f hxRI
    have hfRW : f ∈ RW := localWhitAux_wh_coinv_average_zero_mem L T A k m W f hfW havg
    have hΛf : Λ f = 0 := LinearMap.mem_ker.mp (hΛzeroRW hfRW)
    apply LinearMap.mem_ker.mpr
    change Λ f = 0
    exact hΛf
  let lift : WI ⧸ LinearMap.ker qW →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker qW) lambdaW hker
  let ellRange : LinearMap.range qW →ₗ[ℂ] ℂ :=
    lift.comp qW.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ellQ, hellQ⟩ := LinearMap.exists_extend ellRange
  let ellI : I →ₗ[ℂ] ℂ := ellQ.comp R.mkQ
  have hrestrict (x : WI) : ellI (WI.subtype x) = lambdaW x := by
    let y : LinearMap.range qW := ⟨qW x, LinearMap.mem_range_self qW x⟩
    have hy : qW.quotKerEquivRange.symm y = (LinearMap.ker qW).mkQ x := by
      have hyEq : qW.quotKerEquivRange ((LinearMap.ker qW).mkQ x) = y := by
        apply Subtype.ext
        simp [y, LinearMap.quotKerEquivRange_apply_mk]
      rw [← hyEq]
      exact qW.quotKerEquivRange.symm_apply_apply _
    have hEllRange : ellRange y = lambdaW x := by
      simp [ellRange, hy, lift, Submodule.liftQ_apply]
    have hExtAt : ellQ y = ellRange y := by
      have h := congrArg (fun g : LinearMap.range qW →ₗ[ℂ] ℂ => g y) hellQ
      simpa using h
    calc
      ellI (WI.subtype x) = ellQ (qW x) := by rfl
      _ = ellQ y := rfl
      _ = ellRange y := hExtAt
      _ = lambdaW x := hEllRange
  have hEllWhittaker : ∀ f : I, ∀ t : v.adicCompletion F,
      ellI ⟨rtr (L.n (Multiplicative.ofAdd t)) f.1,
        (by change IsSection L T s (rtr (L.n (Multiplicative.ofAdd t)) f.1)
            exact IsSection.rtr f.2 (L.n (Multiplicative.ofAdd t)))⟩ =
        A.ψ v t * ellI f := by
    intro f t
    have hrt : rtr (L.n (Multiplicative.ofAdd t)) f.1 ∈ I := by
      change IsSection L T s (rtr (L.n (Multiplicative.ofAdd t)) f.1)
      exact IsSection.rtr f.2 (L.n (Multiplicative.ofAdd t))
    let fr : I := ⟨rtr (L.n (Multiplicative.ofAdd t)) f.1, hrt⟩
    have hrelsec : localWhitAux_wh_coinv_relation L A f.1 t ∈ I := by
      change IsSection L T s (rtr (L.n (Multiplicative.ofAdd t)) f.1 - A.ψ v t • f.1)
      exact I.sub_mem hrt (I.smul_mem (A.ψ v t) f.2)
    let rel : I := ⟨localWhitAux_wh_coinv_relation L A f.1 t, hrelsec⟩
    have hrelRI : rel ∈ R := by
      change I.subtype rel ∈ RI
      apply Submodule.subset_span
      exact ⟨(f, t), rfl⟩
    have hqrel : R.mkQ rel = 0 := by
      have hkerrel : rel ∈ LinearMap.ker R.mkQ := by
        simpa [Submodule.ker_mkQ] using hrelRI
      exact LinearMap.mem_ker.mp hkerrel
    have hEllRel : ellI rel = 0 := by
      simp [ellI, hqrel]
    have hdiff : ellI fr - A.ψ v t * ellI f = 0 := by
      calc
        ellI fr - A.ψ v t * ellI f = ellI fr - ellI (A.ψ v t • f) := by
          rw [map_smul]
          simp
        _ = ellI (fr - A.ψ v t • f) := (map_sub ellI fr (A.ψ v t • f)).symm
        _ = ellI rel := by
          have hrelEq : rel = fr - A.ψ v t • f := by
            apply Subtype.ext
            rfl
          rw [hrelEq]
        _ = 0 := hEllRel
    exact sub_eq_zero.mp hdiff
  obtain ⟨ellExt, hellExt⟩ := LinearMap.exists_extend ellI
  have hellExtAt (f : I) : ellExt f.1 = ellI f := by
    have h := congrArg (fun g : I →ₗ[ℂ] ℂ => g f) hellExt
    simpa using h
  refine ⟨ellExt, ?_, ?_⟩
  · intro f hf t
    let fI : I := ⟨f, hf⟩
    let rtI : I := ⟨rtr (L.n (Multiplicative.ofAdd t)) f,
      (by change IsSection L T s (rtr (L.n (Multiplicative.ofAdd t)) f)
          exact IsSection.rtr hf (L.n (Multiplicative.ofAdd t)))⟩
    calc
      ellExt (rtr (L.n (Multiplicative.ofAdd t)) f) = ellI rtI := hellExtAt rtI
      _ = A.ψ v t * ellI fI := hEllWhittaker fI t
      _ = A.ψ v t * ellExt f := by rw [← hellExtAt fI]
  · intro f hf
    let fI : I := ⟨f, hW hf⟩
    let fWI : WI := ⟨fI, hf⟩
    calc
      ellExt f = ellI fI := hellExtAt fI
      _ = lambdaW fWI := by simpa [fWI] using hrestrict fWI
      _ = Λ f := rfl

/-- **wh:local-coefficient**: `𝒥 ∘ M(s) = τ(s) ∘ 𝒥` on `I(T, s)`, `Re s > 0`. -/
theorem local_coefficient (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (hs : 0 < s.re) :
    ∃ τ : T.V →ₗ[ℂ] T.V, ∀ f ∈ sectionSpace L T s,
      jacquet L A μ (intertwine L μ f) = τ (jacquet L A μ f) := by
  classical
  have hV : T.weyl.V = T.V := rfl
  cases hV
  have hAdd : T.weyl.nacg.toAddCommMonoid = T.nacg.toAddCommMonoid := rfl
  have hModule : T.weyl.nsp.toModule = T.nsp.toModule := rfl
  cases hAdd
  let P : Submodule ℂ (L.L → T.V) := sectionSpace L T s
  let Q : Submodule ℂ (L.L → T.V) := sectionSpace L T.weyl (-s)
  have hJzero (R : TorusRep D H v) (r : ℂ) :
      jacquet L A μ (0 : L.L → R.V) = 0 := by
    have h0 : IsSection L R r (0 : L.L → R.V) := by
      change (0 : L.L → R.V) ∈ sectionSpace L R r
      exact Submodule.zero_mem _
    have h := jacquet_linear L R A μ r 0 0 h0 h0 1
    have h' : jacquet L A μ (0 : L.L → R.V) + 0 =
        jacquet L A μ (0 : L.L → R.V) + jacquet L A μ (0 : L.L → R.V) := by
      simpa using h
    exact (add_left_cancel h').symm
  let Js : P →ₗ[ℂ] T.V := {
    toFun := fun f => jacquet L A μ f.1
    map_add' := by
      intro f g
      change jacquet L A μ (f.1 + g.1) = jacquet L A μ f.1 + jacquet L A μ g.1
      have hf : IsSection L T s f.1 := by
        change f.1 ∈ sectionSpace L T s
        exact f.2
      have hg : IsSection L T s g.1 := by
        change g.1 ∈ sectionSpace L T s
        exact g.2
      simpa using jacquet_linear L T A μ s f.1 g.1 hf hg 1
    map_smul' := by
      intro c f
      change jacquet L A μ (c • f.1) = c • jacquet L A μ f.1
      have h0 : IsSection L T s (0 : L.L → T.V) := by
        change (0 : L.L → T.V) ∈ sectionSpace L T s
        exact Submodule.zero_mem _
      have hf : IsSection L T s f.1 := by
        change f.1 ∈ sectionSpace L T s
        exact f.2
      have h := jacquet_linear L T A μ s 0 f.1 h0 hf c
      rw [hJzero T s] at h
      simpa using h
  }
  let Jt : Q →ₗ[ℂ] T.V := {
    toFun := fun f => jacquet L A μ f.1
    map_add' := by
      intro f g
      change jacquet L A μ (f.1 + g.1) = jacquet L A μ f.1 + jacquet L A μ g.1
      have hf : IsSection L T.weyl (-s) f.1 := by
        change f.1 ∈ sectionSpace L T.weyl (-s)
        exact f.2
      have hg : IsSection L T.weyl (-s) g.1 := by
        change g.1 ∈ sectionSpace L T.weyl (-s)
        exact g.2
      have h := jacquet_linear L T.weyl A μ (-s) f.1 g.1 hf hg 1
      rw [hModule] at h
      have hfg : f.1 + g.1 = f.1 + (1 : ℂ) • g.1 := by
        rw [one_smul]
      calc
        jacquet L A μ (f.1 + g.1) = jacquet L A μ (f.1 + (1 : ℂ) • g.1) := by rw [hfg]
        _ = jacquet L A μ f.1 + (1 : ℂ) • jacquet L A μ g.1 := h
        _ = jacquet L A μ f.1 + jacquet L A μ g.1 := by rw [one_smul]
    map_smul' := by
      intro c f
      change jacquet L A μ (c • f.1) = c • jacquet L A μ f.1
      have h0 : IsSection L T.weyl (-s) (0 : L.L → T.V) := by
        change (0 : L.L → T.V) ∈ sectionSpace L T.weyl (-s)
        exact Submodule.zero_mem _
      have hf : IsSection L T.weyl (-s) f.1 := by
        change f.1 ∈ sectionSpace L T.weyl (-s)
        exact f.2
      have h := jacquet_linear L T.weyl A μ (-s) 0 f.1 h0 hf c
      rw [zero_add] at h
      rw [hModule] at h
      rw [hJzero T.weyl (-s)] at h
      exact h.trans (zero_add _)
  }
  let M : P →ₗ[ℂ] Q := {
    toFun := fun f => ⟨intertwine L μ f.1,
      (intertwine_isSection L T μ s hs f.1 (by
        change f.1 ∈ sectionSpace L T s
        exact f.2)).2⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      funext y
      have hf : IsSection L T s f.1 := by
        change f.1 ∈ sectionSpace L T s
        exact f.2
      have hg : IsSection L T s g.1 := by
        change g.1 ∈ sectionSpace L T s
        exact g.2
      have hfI := (intertwine_isSection L T μ s hs f.1 hf).1
      have hgI := (intertwine_isSection L T μ s hs g.1 hg).1
      simp only [intertwine]
      exact integral_add (hfI y) (hgI y)
    map_smul' := by
      intro c f
      apply Subtype.ext
      change intertwine L μ (c • f.1) = c • intertwine L μ f.1
      funext y
      change (∫ x, c • f.1 (L.w * L.n (Multiplicative.ofAdd x) * y) ∂μ.μ) =
        c • ∫ x, f.1 (L.w * L.n (Multiplicative.ofAdd x) * y) ∂μ.μ
      exact integral_smul c _
  }
  let b := Module.finBasis ℂ T.V
  let coordMap (i : Fin (Module.finrank ℂ T.V)) : P →ₗ[ℂ] ℂ :=
    (b.coord i).comp (Jt.comp M)
  let bigLambda : (i : Fin (Module.finrank ℂ T.V)) → (L.L → T.V) →ₗ[ℂ] ℂ :=
    fun i => Classical.choose (LinearMap.exists_extend (coordMap i))
  have hΛext (i : Fin (Module.finrank ℂ T.V)) :
      (bigLambda i).comp P.subtype = coordMap i :=
    Classical.choose_spec (LinearMap.exists_extend (coordMap i))
  have hΛat (i : Fin (Module.finrank ℂ T.V)) (f : P) :
      bigLambda i f.1 = coordMap i f := by
    have h := congrArg (fun g : P →ₗ[ℂ] ℂ => g f) (hΛext i)
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using h
  have hWh (i : Fin (Module.finrank ℂ T.V)) : IsWhittakerOn L A P (bigLambda i) := by
    intro f hf t
    have hfS : IsSection L T s f := by
      change f ∈ P
      exact hf
    have hfr : IsSection L T s (rtr (L.n (Multiplicative.ofAdd t)) f) :=
      hfS.rtr (L.n (Multiplicative.ofAdd t))
    have hMf : IsSection L T.weyl (-s) (intertwine L μ f) :=
      (intertwine_isSection L T μ s hs f hfS).2
    have hJ := (jacquet_equiv L T.weyl A μ (-s) (intertwine L μ f) hMf).1 t
    have hJ' : jacquet L A μ (rtr (L.n (Multiplicative.ofAdd t))
        (intertwine L μ f)) = A.ψ v t • jacquet L A μ (intertwine L μ f) := by
      rw [← hModule]
      exact hJ
    have hcoord :
        b.coord i (jacquet L A μ (intertwine L μ (rtr (L.n (Multiplicative.ofAdd t)) f))) =
          A.ψ v t * b.coord i (jacquet L A μ (intertwine L μ f)) := by
      have hcomm := intertwine_rtr L μ f (L.n (Multiplicative.ofAdd t))
      rw [hcomm, hJ']
      simp only [map_smul, smul_eq_mul]
    calc
      bigLambda i (rtr (L.n (Multiplicative.ofAdd t)) f) =
          coordMap i ⟨rtr (L.n (Multiplicative.ofAdd t)) f, hfr⟩ := by
        simpa only [Submodule.coe_subtype] using hΛat i ⟨rtr (L.n (Multiplicative.ofAdd t)) f, hfr⟩
      _ = b.coord i (jacquet L A μ (intertwine L μ (rtr (L.n (Multiplicative.ofAdd t)) f))) := rfl
      _ = A.ψ v t * b.coord i (jacquet L A μ (intertwine L μ f)) := hcoord
      _ = A.ψ v t * coordMap i ⟨f, hfS⟩ := rfl
      _ = A.ψ v t * bigLambda i f := by rw [hΛat i ⟨f, hfS⟩]
  let c : (i : Fin (Module.finrank ℂ T.V)) → T.V →ₗ[ℂ] ℂ := fun i =>
    Classical.choose (whittaker_twoCell L T A μ s (bigLambda i) (hWh i))
  have hc (i : Fin (Module.finrank ℂ T.V)) :
      ∀ f ∈ P, bigLambda i f = c i (jacquet L A μ f) :=
    Classical.choose_spec (whittaker_twoCell L T A μ s (bigLambda i) (hWh i))
  have hcoeff (i : Fin (Module.finrank ℂ T.V)) (f : P) :
      b.coord i (jacquet L A μ (intertwine L μ f.1)) = c i (Js f) := by
    calc
      b.coord i (jacquet L A μ (intertwine L μ f.1)) = coordMap i f := rfl
      _ = bigLambda i f.1 := (hΛat i f).symm
      _ = c i (jacquet L A μ f.1) := hc i f.1 f.2
      _ = c i (Js f) := rfl
  let τ : T.V →ₗ[ℂ] T.V := {
    toFun := fun z => ∑ i, c i z • b i
    map_add' := by
      intro x y
      simp only [map_add, add_smul]
      exact Finset.sum_add_distrib
    map_smul' := by
      intro a x
      simp only [map_smul, smul_eq_mul]
      calc
        (∑ i, (a * c i x) • b i) = ∑ i, a • (c i x • b i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [smul_smul]
        _ = a • ∑ i, c i x • b i := (Finset.smul_sum).symm
  }
  have hτcoord (i : Fin (Module.finrank ℂ T.V)) (z : T.V) :
      b.coord i (τ z) = c i z := by
    change b.repr (∑ j, c j z • b j) i = c i z
    exact congrArg (fun a => a i) (b.repr_sum_self fun j => c j z)
  refine ⟨τ, ?_⟩
  intro f hf
  let x : P := ⟨f, hf⟩
  apply b.ext_elem
  intro i
  calc
    b.repr (jacquet L A μ (intertwine L μ f)) i = c i (Js x) := by
      simpa only [b.coord_apply] using hcoeff i x
    _ = b.repr (τ (Js x)) i := by
      symm
      simpa only [b.coord_apply] using hτcoord i (Js x)


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
