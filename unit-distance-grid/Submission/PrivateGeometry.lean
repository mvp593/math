import Submission.SplitRadical

/-! The upstream private valuations apply after enlargement of coefficients.
These adaptations pass *normalized* velocities into the Cramer argument,
not derivation values erroneously assumed to lie in the enlarged field. -/

namespace OAI.PlanarUnitDistances.Radicals
open GridRefinement UnitDistanceGrid Polynomial BivariateMaps CurveValuations

universe u
variable {B K L : Type u} [Field B] [CharZero B] [Field K] [CharZero K]
  [Field L] [CharZero L] [Algebra B K] [Algebra K L] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem plane_normalized_obstruction (I : L) (hI : I^2 = -1)
    (x : Fin 2 → L) (hx : AlgebraicIndependent K x)
    (a b da db t : Fin 4 → K) (hab : Function.Injective (fun i => (a i,b i)))
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i ≠ 0)
    (hdist : ∀ i, (x 0-algebraMap K L (a i))*(x 1-algebraMap K L (b i))=
      2-l i-(l i)⁻¹)
    (he : ∀ j, SysEq (euclidean I (x 0) (x 1))
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  obtain ⟨f,hw,hz,hc⟩ := GenericPlane.exists_plane_embedding x hx
  let C : K →+* RatFunc (RatFunc K) := RatFunc.C.comp RatFunc.C
  have hC (q : K) : f (C q)=algebraMap K L q := hc q
  have hind := plane_radicands_squareIndependent (List.ofFn (fun i => (a i,b i)))
    (List.nodup_ofFn.mpr hab)
  have hind' : SquareIndependent (List.ofFn (fun i : Fin 4 =>
      ((RatFunc.C (RatFunc.X : RatFunc K)-C (a i))*(RatFunc.X-C (b i)))*
      ((RatFunc.C (RatFunc.X : RatFunc K)-C (a i))*(RatFunc.X-C (b i))-4))) := by
    simpa only [List.map_ofFn, planeRadicandPoly, planeDistancePoly,
      map_mul, map_sub, map_ofNat, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      Function.comp_def, C, RingHom.comp_apply] using hind
  apply split_radical_row_four f I hI (RatFunc.C RatFunc.X) RatFunc.X
    (C ∘ a) (C ∘ b) (C ∘ da) (C ∘ db) (C ∘ t) l hl ?_ hind' H A
  · intro i; simpa only [hz,hw,hC,Function.comp_apply] using he i
  · intro i; simpa only [hC,Function.comp_apply] using hne i
  · intro i; simpa only [hz,hw,Function.comp_apply,hC] using hdist i

omit [IsAlgClosed K] in
theorem curve_normalized_obstruction (I : L) (hI : I^2 = -1)
    (f : K[X][X]) (hf : Irreducible f) (hfdeg : f.natDegree≠0)
    (z w : L) (hz : Transcendental K z)
    (hroot : f.eval₂ (aeval z).toRingHom w=0)
    (a b da db t : Fin 4 → K)
    (hsheet : ∀ i, ∃ c : K, f.leadingCoeff.eval (a i)≠0 ∧
      f.eval₂ (evalRingHom (a i)) c=0 ∧ f.derivative.eval₂ (evalRingHom (a i)) c≠0 ∧
      c≠b i ∧ ∀ j, j≠i → (a i-a j)*(c-b j)≠0 ∧ (a i-a j)*(c-b j)≠4)
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i≠0)
    (hdist : ∀ i, (z-algebraMap K L (a i))*(w-algebraMap K L (b i))=2-l i-(l i)⁻¹)
    (he : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  let : Fact (Irreducible (f.map (algebraMap K[X] (RatFunc K)))) :=
    ⟨GenericCurve.irreducible_fraction_curve f hf hfdeg⟩
  let : CharZero (CurveField f) :=
    charZero_of_injective_algebraMap (algebraMap K (CurveField f)).injective
  obtain ⟨φ,hφ,hφw,hφp⟩ := GenericCurve.exists_curve_embedding f hf hfdeg z w hz hroot
  have hφz : φ (curveZ f)=z := by simpa only [curveZ,aeval_X] using hφp X
  have hφc (c : K) : φ (curveC f c)=algebraMap K L c := by
    simpa only [curveC,aeval_C] using hφp (C c)
  have hind : SquareIndependent (List.ofFn (fun i => curveD f (a i) (b i))) := by
    have hh := squareIndependent_of_private_valuations
      (List.ofFn (id : Fin 4 → Fin 4)) (List.nodup_ofFn.mpr Function.injective_id)
      (fun i => curveD f (a i) (b i)) ?_
    · simpa only [List.map_ofFn,Function.comp_def,id_eq] using hh
    intro i _
    obtain ⟨c,hlead,hc,hcd,hcb,hcs⟩ := hsheet i
    obtain ⟨v,hv,hw⟩ := exists_curve_private_valuation f (a i) c (b i) hlead hc hcd hcb
    exact ⟨v,hv,fun j _ hji => hw _ _ (hcs j hji).1 (hcs j hji).2⟩
  apply split_radical_row_four φ.toRingHom I hI (curveZ f) (AdjoinRoot.root _)
    (curveC f ∘ a) (curveC f ∘ b) (curveC f ∘ da) (curveC f ∘ db) (curveC f ∘ t)
    l hl ?_ hind H A
  · intro i; simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      hφz,hφw,Function.comp_apply,hφc] using he i
  · intro i; simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      Function.comp_apply,hφc] using hne i
  · intro i; simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      hφz,hφw,Function.comp_apply,hφc] using hdist i

theorem circle_normalized_obstruction (I : L) (hI : I^2 = -1)
    (u v b₀ : B) (hb₀ : b₀ ≠ 0) (hb₁ : b₀ ≠ 1)
    (z w : L) (hz : Transcendental K z)
    (hw : (z-algebraMap K L (algebraMap B K u))*
      (w-algebraMap K L (algebraMap B K v))=algebraMap K L (algebraMap B K b₀))
    (a b da db t : Fin 4 → K) (ha : AlgebraicIndependent B a)
    (hb : ∀ i, (a i-algebraMap B K u)*(b i-algebraMap B K v)=algebraMap B K b₀)
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i ≠ 0)
    (hdist : ∀ i, (z-algebraMap K L (a i))*(w-algebraMap K L (b i))=
      2-l i-(l i)⁻¹)
    (he : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  let f : RatFunc K →+* L := (GenericCurve.ratEval z hz).toRingHom
  have hfX : f RatFunc.X=z := GenericCurve.ratEval_X z hz
  have hfC (q : K) : f (RatFunc.C q)=algebraMap K L q := GenericCurve.ratEval_C z hz q
  let w' : RatFunc K := RatFunc.C (algebraMap B K v)+
    RatFunc.C (algebraMap B K b₀)/(RatFunc.X-RatFunc.C (algebraMap B K u))
  have hz' : z-algebraMap K L (algebraMap B K u) ≠ 0 := by
    intro hh
    apply hz
    rw [sub_eq_zero.mp hh]
    exact isAlgebraic_algebraMap _
  have hfw : f w'=w := by
    simp only [w',map_add,map_div₀,map_sub,hfC,hfX]
    apply mul_left_cancel₀ hz'
    field_simp
    linear_combination -hw
  have hind := circle_radicands_squareIndependent_over_constants b₀ u hb₀ hb₁
    (List.ofFn (id : Fin 4 → Fin 4)) (List.nodup_ofFn.mpr Function.injective_id) ha
  have hd (i : Fin 4) :
      (RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i))=
        circleDistance (algebraMap B K b₀) (algebraMap B K u) (a i) := by
    apply circleDistance_is_locus_distance _ _ _ _ _ _ (hb i)
    intro hh
    exact ha.transcendental i (hh ▸ isAlgebraic_algebraMap u)
  have hind' : SquareIndependent (List.ofFn (fun i : Fin 4 =>
      ((RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i)))*
      ((RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i))-4))) := by
    simpa only [hd,circleRadicand,List.map_ofFn,Function.comp_def,id_eq] using hind
  apply split_radical_row_four f I hI RatFunc.X w'
    (RatFunc.C ∘ a) (RatFunc.C ∘ b) (RatFunc.C ∘ da) (RatFunc.C ∘ db)
    (RatFunc.C ∘ t) l hl ?_ hind' H A
  · intro i; simpa only [hfX,hfw,hfC,Function.comp_apply] using he i
  · intro i; simpa only [hfC,Function.comp_apply] using hne i
  · intro i; simpa only [hfX,hfw,Function.comp_apply,hfC] using hdist i


theorem curve_curve_normalized_obstruction (I : L) (hI : I^2 = -1)
    (f g : B[X][X]) (hfK : Irreducible (bimap (algebraMap B K) f))
    (hfdeg : f.natDegree≠0) (hgK : Irreducible (bimap (algebraMap B K) g))
    (hgswap : (Bivariate.swap g).natDegree≠0)
    (z w : L) (hz : Transcendental K z)
    (hroot : (bimap (algebraMap B K) f).eval₂ (aeval z).toRingHom w=0)
    (a b da db t : Fin 4 → K) (ha : AlgebraicIndependent B a)
    (hb : ∀ i, g.eval₂ (aeval (a i)).toRingHom (b i)=0)
    (halt : ∀ i, f.eval₂ (aeval (a i)).toRingHom (b i)≠0 ∨ 2≤f.natDegree)
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i≠0)
    (hdist : ∀ i, (z-algebraMap K L (a i))*(w-algebraMap K L (b i))=2-l i-(l i)⁻¹)
    (he : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  apply curve_normalized_obstruction I hI _ hfK (by simpa only [bimap_natDegree] using hfdeg)
    z w hz hroot a b da db t ?_ l H A hl hdist he hne
  intro i
  have hf := irreducible_of_bimap (algebraMap B K) hfK
  obtain ⟨c,hc,hcd,hcb,hcs⟩ := GenericSheets.exists_private_sheet_curve f g hf hfdeg hgK
    hgswap a b ha hb i (halt i)
  refine ⟨c,?_,?_,?_,hcb,hcs⟩
  · rw [GenericSheets.mapped_leading_eval]
    exact GenericCurve.fiber_leadingCoeff_ne_zero f hf.ne_zero (a i) (ha.transcendental i)
  · simpa only [GenericSheets.mapped_eval] using hc
  · simpa only [GenericSheets.mapped_derivative_eval] using hcd

theorem curve_plane_normalized_obstruction (I : L) (hI : I^2 = -1)
    (f : B[X][X]) (hfK : Irreducible (bimap (algebraMap B K) f)) (hfdeg : f.natDegree≠0)
    (z w : L) (hz : Transcendental K z)
    (hroot : (bimap (algebraMap B K) f).eval₂ (aeval z).toRingHom w=0)
    (x : Fin 4 × Fin 2 → K) (hx : AlgebraicIndependent B x) (da db t : Fin 4 → K)
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i≠0)
    (hdist : ∀ i, (z-algebraMap K L (x (i,0)))*(w-algebraMap K L (x (i,1)))=2-l i-(l i)⁻¹)
    (he : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (x (j,0))) (algebraMap K L (x (j,1)))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  apply curve_normalized_obstruction I hI _ hfK (by simpa only [bimap_natDegree] using hfdeg)
    z w hz hroot (fun i=>x (i,0)) (fun i=>x (i,1)) da db t ?_ l H A hl hdist he hne
  intro i
  have hf := irreducible_of_bimap (algebraMap B K) hfK
  obtain ⟨c,hc,hcd,hcb,hcs⟩ := GenericSheets.exists_private_sheet_plane f hf hfdeg x hx i
  refine ⟨c,?_,?_,?_,hcb,hcs⟩
  · rw [GenericSheets.mapped_leading_eval]
    exact GenericCurve.fiber_leadingCoeff_ne_zero f hf.ne_zero (x (i,0)) (hx.transcendental (i,0))
  · simpa only [GenericSheets.mapped_eval] using hc
  · simpa only [GenericSheets.mapped_derivative_eval] using hcd


theorem line_normalized_obstruction (I : L) (hI : I^2 = -1)
    (e e' : B) (he : e ≠ 0)
    (z w : L) (hz : Transcendental K z)
    (hw : w=algebraMap K L (algebraMap B K e)*z+algebraMap K L (algebraMap B K e'))
    (a b da db t : Fin 3 → K) (ha : AlgebraicIndependent B a)
    (hb : ∀ i, b i=algebraMap B K e*a i+algebraMap B K e')
    (l : Fin 3 → L) (H : L × L) (A : L) (hl : ∀ i, l i ≠ 0)
    (hdist : ∀ i, (z-algebraMap K L (a i))*(w-algebraMap K L (b i))=
      2-l i-(l i)⁻¹)
    (heq : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : A-algebraMap K L (t 2) ≠ 0) : False := by
  let f : RatFunc K →+* L := (GenericCurve.ratEval z hz).toRingHom
  have hfX : f RatFunc.X=z := GenericCurve.ratEval_X z hz
  have hfC (q : K) : f (RatFunc.C q)=algebraMap K L q := GenericCurve.ratEval_C z hz q
  let w' : RatFunc K := RatFunc.C (algebraMap B K e)*RatFunc.X+RatFunc.C (algebraMap B K e')
  have hfw : f w'=w := by simpa only [w',map_add,map_mul,hfC,hfX] using hw.symm
  have hind := line_radicands_squareIndependent_over_constants e he
    (List.ofFn (id : Fin 3 → Fin 3)) (List.nodup_ofFn.mpr Function.injective_id) ha
  have hd (i : Fin 3) :
      (RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i))=
        algebraMap K[X] (RatFunc K) (lineDistancePoly (algebraMap B K e) (a i)) := by
    simp only [hb,w',lineDistancePoly,map_mul,map_pow,map_sub,RatFunc.algebraMap_C,
      RatFunc.algebraMap_X,map_add]
    ring
  have hind' : SquareIndependent (List.ofFn (fun i : Fin 3 =>
      ((RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i)))*
      ((RatFunc.X-RatFunc.C (a i))*(w'-RatFunc.C (b i))-4))) := by
    simpa only [hd,lineRadicandPoly,List.map_ofFn,Function.comp_def,id_eq,
      map_mul,map_sub,map_ofNat] using hind
  let d : Fin 3 → RatFunc K := fun j => ((RatFunc.X-RatFunc.C (a j))*(w'-RatFunc.C (b j)))*
      ((RatFunc.X-RatFunc.C (a j))*(w'-RatFunc.C (b j))-4)
  let c : Fin 3 → RatFunc K := fun j =>
    (w'-RatFunc.C (b j))*RatFunc.C (da j)+(RatFunc.X-RatFunc.C (a j))*RatFunc.C (db j)
  have hind'' : SquareIndependent [d 0,d 1,d 2] := by
    simpa [List.ofFn_succ, Fin.succ, d] using hind'
  apply hne
  apply sub_eq_zero.mpr
  rw [← hfC]
  apply line_radical_forces_scalar f d (fun j => RatFunc.X-RatFunc.C (a j)) c
    (RatFunc.C ∘ t) hind'' (fun j => (l j)⁻¹-l j) (fun j => ?_)
    (ratFunc_X_sub_C_ne_zero _) (algebraMap K L (algebraMap B K e)*(split I H).1+(split I H).2) A
  · intro j
    have hI0 : I ≠ 0 := by intro hh; simp [hh] at hI
    have hh := heq j
    unfold SysEq at hh
    rw [split_dot I hI, split_sub, split_sub] at hh
    simp only [split_euclidean hI0, Prod.fst_sub, Prod.snd_sub] at hh
    simp only [c, Function.comp_apply, map_add, map_mul, map_sub, hfX, hfC, hfw]
    rw [hw, hb j, map_add, map_mul] at hh ⊢
    linear_combination hh
  · have h := OAI.UnitDistances.DifferentialSystem.edge_radicand (hl j) (hdist j)
    simpa only [d, map_mul, map_sub, map_ofNat, hfX, hfC, hfw] using h


section
variable [Algebra B L] [IsScalarTower B K L]

theorem curve_locus_normalized_obstruction (I : L) (hI : I^2 = -1)
    (f g : B[X][X]) (hfK : Irreducible (bimap (algebraMap B K) f))
    (hfdeg : f.natDegree≠0) (hfsym : (Bivariate.swap f).natDegree=f.natDegree)
    (hgK : Irreducible (bimap (algebraMap B K) g))
    (hgdeg : g.natDegree≠0) (hgswap : (Bivariate.swap g).natDegree≠0)
    (hnotline : g ∣ f → ¬ ∃ e c : B, e ≠ 0 ∧
      ∀ z w : L, f.eval₂ (aeval z).toRingHom w=0 ↔ w=algebraMap B L e*z+algebraMap B L c)
    (hunit : g ∣ f → ∀ u v : B, ∃ z' w' : L, f.eval₂ (aeval z').toRingHom w'=0 ∧
      (z'-algebraMap B L u)*(w'-algebraMap B L v)≠1)
    (z w : L) (hz : Transcendental K z)
    (hroot : f.eval₂ (aeval z).toRingHom w=0)
    (a b da db t : Fin 4 → K) (ha : AlgebraicIndependent B a)
    (hb : ∀ i, g.eval₂ (aeval (a i)).toRingHom (b i)=0)
    (l : Fin 4 → L) (H : L × L) (A : L) (hl : ∀ i, l i≠0)
    (hdist : ∀ i, (z-algebraMap K L (a i))*(w-algebraMap K L (b i))=2-l i-(l i)⁻¹)
    (heq : ∀ j, SysEq (euclidean I z w)
      (euclidean I (algebraMap K L (a j)) (algebraMap K L (b j))) H
      (euclidean I (algebraMap K L (da j)) (algebraMap K L (db j)))
      ((l j)⁻¹-l j) A (algebraMap K L (t j)))
    (hne : ∀ j, A-algebraMap K L (t j) ≠ 0) : False := by
  have hf := irreducible_of_bimap (algebraMap B K) hfK
  have hg := irreducible_of_bimap (algebraMap B K) hgK
  have hrootK : (bimap (algebraMap B K) f).eval₂ (aeval z).toRingHom w=0 := by
    rwa [eval_bimap]
  by_cases hgf : g ∣ f
  · by_cases hdegree : 2≤f.natDegree
    · exact curve_curve_normalized_obstruction I hI f g hfK hfdeg hgK hgswap z w hz
        hrootK a b da db t ha hb (fun _ => Or.inr hdegree) l H A hl hdist heq hne
    have hf1 : f.natDegree=1 := by omega
    have hfs1 : (Bivariate.swap f).natDegree=1 := hfsym.trans hf1
    have hbf (i) : f.eval₂ (aeval (a i)).toRingHom (b i)=0 := by
      obtain ⟨q,rfl⟩ := hgf
      rw [eval₂_mul,hb,zero_mul]
    have hbfL (i) : f.eval₂ (aeval (algebraMap K L (a i))).toRingHom
        (algebraMap K L (b i))=0 := by
      rw [← eval_transport,hbf,map_zero]
    rcases BiAffine.line_or_circle (U := L) f hf hf1 hfs1 with he|hc
    · exact hnotline hgf he
    · obtain ⟨u,v,c,hc,hcircle⟩ := hc
      have hc1 : c≠1 := by
        intro h
        obtain ⟨z',w',hr,hu⟩ := hunit hgf u v
        apply hu
        simpa only [h,map_one] using (hcircle z' w').mp hr
      have hw : (z-algebraMap K L (algebraMap B K u))*
          (w-algebraMap K L (algebraMap B K v))=algebraMap K L (algebraMap B K c) := by
        simpa only [← IsScalarTower.algebraMap_apply B K L] using (hcircle z w).mp hroot
      have hbr (i) : (a i-algebraMap B K u)*(b i-algebraMap B K v)=algebraMap B K c := by
        apply (algebraMap K L).injective
        simpa only [map_mul,map_sub,← IsScalarTower.algebraMap_apply B K L]
          using (hcircle _ _).mp (hbfL i)
      exact circle_normalized_obstruction I hI u v c hc hc1 z w hz hw a b da db t ha hbr
        l H A hl hdist heq hne
  · exact curve_curve_normalized_obstruction I hI f g hfK hfdeg hgK hgswap z w hz
      hrootK a b da db t ha hb
      (fun i => Or.inl (CurveSeparation.eval_ne_zero g f hg hgdeg hgf (a i) (b i)
        (ha.transcendental i) (hb i))) l H A hl hdist heq hne

end

end OAI.PlanarUnitDistances.Radicals
