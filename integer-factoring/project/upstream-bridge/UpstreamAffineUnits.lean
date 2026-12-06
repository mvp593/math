/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import FiniteMatrixBridge
import Cogentic.TargetUnits

namespace IntegerFactoring

open Cogentic
open Marking NumberField Polynomial
open scoped BigOperators NumberField Matrix

def unitWordSign (scale : Int) : Int := if 0 ≤ scale then -1 else 1

theorem unitWordSign_mul_scale (scale : Int) : unitWordSign scale * scale = -(scale.natAbs : Int) := by
  by_cases h : 0 ≤ scale
  · rw [unitWordSign, if_pos h, Int.natAbs_of_nonneg h]
    omega
  · rw [unitWordSign, if_neg h, Int.ofNat_natAbs_of_nonpos (by omega)]
    omega

theorem unitWordSign_real_abs (scale : Int) : |(unitWordSign scale : ℝ)| = 1 := by
  by_cases h : 0 ≤ scale <;> simp [unitWordSign, h]

theorem unitWordSign_real_mul_self (scale : Int) : (unitWordSign scale : ℝ) * (unitWordSign scale : ℝ) = 1 := by
  by_cases h : 0 ≤ scale <;> simp [unitWordSign, h]

def orientedMarkCoefficients {width : Nat} {rel : Marking.Relations} (hw : width = rel.marks.length)
    (scale : Int) (v : List Int) (j : Fin rel.marks.length) : Int :=
  unitWordSign scale * v[(Fin.cast hw.symm j).val]?.getD 0

theorem orientedMarkCoefficients_observe {width dim : Nat} {rel : Marking.Relations}
    (hw : width = rel.marks.length) (scale : Int) (v : List Int) (hlen : v.length = width)
    (M : Matrix (Fin dim) (Fin rel.marks.length) ℝ) (i : Fin dim) :
    (M *ᵥ (fun j => (orientedMarkCoefficients hw scale v j : ℝ))) i =
      (unitWordSign scale : ℝ) * realObservationDot v
        (List.ofFn (fun j : Fin width => M i (Fin.cast hw j))) := by
  let e : Fin width ≃ Fin rel.marks.length := finCongr hw
  let vals (j : Fin width) := v[j.val]?.getD 0
  have hv : List.ofFn vals = v := ofFn_getD_of_length v 0 hlen
  have hdot := realObservationDot_ofFn vals (fun j => M i (e j))
  rw [hv] at hdot
  change _ = (unitWordSign scale : ℝ) * realObservationDot v (List.ofFn (fun j => M i (e j)))
  rw [hdot, Finset.mul_sum]
  change (∑ j, M i j * (orientedMarkCoefficients hw scale v j : ℝ)) =
    ∑ j : Fin width, (unitWordSign scale : ℝ) * (vals j * M i (e j))
  rw [← e.sum_comp (fun j => M i j * (orientedMarkCoefficients hw scale v j : ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  have hcast : (Fin.cast hw.symm (e j)).val = j.val := rfl
  simp only [orientedMarkCoefficients, hcast, Int.cast_mul, vals]
  ring

/-- The guarded local computation supplies the signed particular word and
the signed kernel words for the retained marks, in upstream mark order. -/
theorem localAffineFamily_oriented_rows {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (hf : candidateFiniteFamily n target (s.first, s.second) = some (marks, family))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second))) :
    let t := orientedMarkCoefficients hw family.1 family.2.1
    0 < family.1.natAbs ∧
      (∀ i, (∑ j, rel.matrix i j * t j) = rel.rhs i * -(family.1.natAbs : Int)) ∧
      ∀ v ∈ family.2.2, ∀ i, ∑ j, rel.matrix i j * orientedMarkCoefficients hw family.1 v j = 0 := by
  intro t
  obtain ⟨hne, hwidth, hpart, hdirs⟩ := buildAffineRelationFamily_sound (candidateFiniteFamily_build hm hf)
  let e : Fin marks.length ≃ Fin rel.marks.length := finCongr hw
  let read (v : List Int) (j : Fin rel.marks.length) := v[(e.symm j).val]?.getD 0
  have form (v : List Int) (hlen : v.length = marks.length) :
      List.ofFn (read v ∘ e) = v := by
    calc
      _ = List.ofFn (fun j : Fin marks.length => v[j.val]?.getD 0) := by
        apply congrArg List.ofFn
        funext j
        simp only [Function.comp_apply, read, Equiv.symm_apply_apply]
      _ = _ := ofFn_getD_of_length v 0 hlen
  have unscaled {v : List Int} {scale : Int} (hlen : v.length = marks.length)
      (h : satisfiesEquations rows v scale) (i : Fin (rel.rows.length + 1)) :
      (∑ j, rel.matrix i j * read v j) = rel.rhs i * scale := by
    apply (upstreamScaledRows_iff_local hm ht hr hpos hw hbase (read v) scale).mpr ?_ i
    change satisfiesEquations rows (List.ofFn (read v ∘ e)) scale
    rwa [form v hlen]
  have oriented (v : List Int) (i : Fin (rel.rows.length + 1)) :
      (∑ j, rel.matrix i j * orientedMarkCoefficients hw family.1 v j) =
        unitWordSign family.1 * (∑ j, rel.matrix i j * read v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change rel.matrix i j * (unitWordSign family.1 * read v j) =
      unitWordSign family.1 * (rel.matrix i j * read v j)
    ring
  refine ⟨Int.natAbs_pos.mpr hne, ?_, ?_⟩
  · intro i
    change (∑ j, rel.matrix i j * orientedMarkCoefficients hw family.1 family.2.1 j) = _
    rw [oriented, unscaled hwidth hpart i, mul_left_comm, unitWordSign_mul_scale]
  · intro v hv i
    obtain ⟨hlen, hkernel⟩ := hdirs v hv
    rw [oriented, unscaled hlen hkernel i, Int.mul_zero, Int.mul_zero]

private theorem markedResidue_iff {p : Nat} [NeZero p] (a : Nat) (r : Int) :
    (p : Int) ∣ (a : Int) - r ↔ a % p = (r : ZMod p).val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero,
    ← (ZMod.val_injective p).eq_iff, ZMod.val_natCast]

private theorem markAt_residue_eval {p : Nat} [NeZero p] (f : Polynomial ℤ) (r : Int)
    (h : (p : Int) ∣ f.eval r) :
    f.eval₂ (Int.castRingHom (ZMod p)) (((r : ZMod p).val : Nat) : ZMod p) = 0 := by
  rw [ZMod.natCast_zmod_val]
  change f.eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) r) = 0
  rw [Polynomial.eval₂_at_apply]
  exact
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h

/-- Incidence sums on one field's recorded rows extend to every prime
root. Active residues are covered by a sampled mark or by the target rows. -/
theorem retainedAffineUnit_of_rows {s : Input} {rel : Relations}
    (hmarked : stageOne s = some rel) (side : Bool) {K : Type*} [Field K] [NumberField K]
    (θ : K) (hroot : (polynomial (s.coeffs side)).eval₂ (Int.castRingHom K) θ = 0)
    (c : Fin rel.marks.length → ℤ) (scale : Nat)
    (hrow : ∀ i, (∑ j, rel.matrix i j * c j) = rel.rhs i * -(scale : Int))
    (hclean : ∀ row ∈ s.rows, row.q = s.target → row ∈ s.clean) :
    let f := polynomial (s.coeffs side)
    let E := if side then 0 else scale
    (E ≠ 0 → (¬ (s.target : ℤ) ∣ f.leadingCoeff) ∧ ∃ (m : Nat) (rs : Fin m → ℤ),
      f.map (Int.castRingHom (ZMod s.target)) =
        (Polynomial.C f.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (rs j))).map
          (Int.castRingHom (ZMod s.target))) →
    ∃ u : (𝓞 K)ˣ, (u : K) = (s.target : K) ^ E * ∏ j, ((rel.marks.get j : K) - θ) ^ (c j) := by
  classical
  intro f E hfactor
  let a (j : Fin rel.marks.length) : ℤ := rel.marks.get j
  let Rows := {i : Fin rel.rows.length // (rel.rows.get i).second = side}
  let row (i : Rows) := rel.rows.get i.val
  let p (i : Rows) := (row i).q
  let res (i : Rows) : ℤ := (row i).r
  obtain ⟨_, htargetBase, htarget, hrows, _⟩ := rows_and_guards hmarked
  have hprime : s.target.Prime := (mem_base.mp htargetBase).2.1
  have hzero : ∑ j, c j = 0 := by
    simpa [Relations.matrix, Relations.rhs] using hrow 0
  have hsum (i : Rows) :
      (∑ j, (if (p i : ℤ) ∣ a j - res i then c j else 0)) =
        if p i = s.target then -(E : ℤ) else 0 := by
    have hmem : row i ∈ s.clean := hrows ▸ rel.rows.get_mem i.val
    obtain ⟨hbase, hbound, _⟩ := mem_rows.mp (mem_clean.mp hmem).1
    letI : NeZero (p i) := ⟨(mem_base.mp hbase).2.1.ne_zero⟩
    have hres (j : Fin rel.marks.length) :
        ((p i : ℤ) ∣ a j - res i) ↔ rel.marks.get j % p i = (row i).r := by
      change ((p i : ℤ) ∣ (rel.marks.get j : ℤ) - ((row i).r : ℤ)) ↔ _
      rw [markedResidue_iff, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hbound]
    have he := hrow i.val.succ
    change (∑ j, (if rel.marks.get j % p i = (row i).r then (1 : ℤ) else 0) * c j) =
      (if !(row i).second && p i == rel.target then (1 : ℤ) else 0) * -(scale : ℤ) at he
    have hside : (row i).second = side := i.property
    rw [htarget, hside] at he
    simp only [ite_mul, one_mul, zero_mul] at he
    simp_rw [hres]
    cases side <;> by_cases hp : p i = s.target <;> simpa [hp, E] using he
  have covers (q : Nat) (hq : q.Prime) (r : ℤ) (hr : (q : ℤ) ∣ f.eval r)
      (hactive : q = s.target ∧ E ≠ 0 ∨ ∃ j, (q : ℤ) ∣ a j - r) :
      ∃ i : Rows, p i = q ∧ (q : ℤ) ∣ res i - r := by
    letI : NeZero q := ⟨hq.ne_zero⟩
    let nr := (r : ZMod q).val
    let key := Row.mk side q nr
    have hkeyClean : key ∈ s.clean := by
      rcases hactive with ⟨ht, _⟩ | ⟨j, hj⟩
      · apply hclean key _ ht
        have hqBase : q ∈ s.base := by rwa [ht]
        exact mem_rows.mpr ⟨hqBase, ZMod.val_lt _, markAt_residue_eval f r hr⟩
      · have hdvd : (q : ℤ) ∣ f.eval (a j) := by
          simpa using dvd_add (dvd_trans hj (sub_dvd_eval_sub (a j) r f)) hr
        have hm := (stageOne_mark_primes hmarked side).2 q hq j hdvd
        have he : rel.marks.get j % q = nr := (markedResidue_iff _ _).mp hj
        simpa only [key, he] using hm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hrows.symm ▸ hkeyClean : key ∈ rel.rows)
    let i' : Rows := ⟨i, congrArg Row.second hi⟩
    refine ⟨i', congrArg Row.q hi, ?_⟩
    change (q : ℤ) ∣ ((rel.rows.get i).r : ℤ) - r
    rw [hi]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp only [key, nr, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  let clean := stageOne_affine_rows hmarked side
  have hfull := all_rows_of_finite_incidence f a c s.target E p res hsum covers
  simpa only [a, Int.cast_natCast] using unit_from_clean_affine_relations f θ hroot a
    (clean.nonzero_marks θ hroot) c hzero s.target E hprime clean.clean hfull hfactor

/-- A full set of simple roots of the reduced target polynomial supplies
the residue splitting and the unit leading coefficient. -/
theorem targetSplit_of_full_roots (f : ℤ[X]) (q : Nat) [Fact q.Prime] (hq : q.Prime) (hdeg : 0 < f.natDegree)
    (hcard : (f.map (Int.castRingHom (ZMod q))).roots.card = f.natDegree)
    (hnd : (f.map (Int.castRingHom (ZMod q))).roots.Nodup) :
    (¬ (q : ℤ) ∣ f.leadingCoeff) ∧ ∃ (m : Nat) (rs : Fin m → ℤ),
      f.map (Int.castRingHom (ZMod q)) =
        (Polynomial.C f.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (rs j))).map
          (Int.castRingHom (ZMod q)) := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  let F := f.map (Int.castRingHom (ZMod q))
  have hF : F ≠ 0 := by
    intro hz
    change F.roots.card = f.natDegree at hcard
    rw [hz, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  have hd : F.natDegree = f.natDegree :=
    Polynomial.natDegree_map_le.antisymm (hcard ▸ F.card_roots')
  have hl : ((f.leadingCoeff : ℤ) : ZMod q) = F.leadingCoeff := by
    change ((f.coeff f.natDegree : ℤ) : ZMod q) = F.coeff F.natDegree
    rw [hd, show F = f.map (Int.castRingHom (ZMod q)) from rfl, Polynomial.coeff_map] <;> rfl
  have hlead : ¬ (q : ℤ) ∣ f.leadingCoeff := by
    intro h
    exact Polynomial.leadingCoeff_ne_zero.mpr hF
      (hl.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h))
  let ls := F.roots.toList
  let r (i : Fin ls.length) : ℤ := ls[i].val
  have hr (i : Fin ls.length) : (r i : ZMod q) = ls[i] := by
    simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨hlead, ls.length, r, target_factorization_of_distinct_roots q hq f hlead r ?_ ?_ ?_⟩
  · change F.roots.card = f.natDegree at hcard
    simpa only [ls, Multiset.length_toList] using hcard.ge
  · intro i j hij
    change (r i : ZMod q) = (r j : ZMod q) at hij
    rw [hr, hr] at hij
    have hdList : ls.Nodup := by
      change ((ls : Multiset (ZMod q))).Nodup
      simpa only [ls, Multiset.coe_toList] using hnd
    exact hdList.get_inj_iff.mp hij
  · intro i
    have hx : F.IsRoot ls[i] :=
      (Polynomial.mem_roots hF).mp (Multiset.mem_toList.mp (List.getElem_mem i.isLt))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change (Int.castRingHom (ZMod q)) (f.eval (r i)) = 0
    rw [← Polynomial.eval₂_at_apply]
    change f.eval₂ _ (r i : ZMod q) = 0
    rw [hr]
    exact (Polynomial.eval_map ..).symm.trans hx

theorem constructedUnitTargetData {n ell : Nat} (hlarge : 3 ≤ Fixed.d (n.log2 + 1))
    (htarget : ell ∈ Cogentic.dyadicTargets (Fixed.beta (n.log2 + 1))) (u₀ u₁ v₀ v₁ : Nat) :
    let s := TryPair.fixedInput n ell (Construction.construct n ell u₀ u₁ v₀ v₁)
    let f := polynomial s.first
    (∀ row ∈ s.rows, row.q = s.target → row ∈ s.clean) ∧
      ((¬ (s.target : ℤ) ∣ f.leadingCoeff) ∧ ∃ (m : Nat) (rs : Fin m → ℤ),
        f.map (Int.castRingHom (ZMod s.target)) =
          (Polynomial.C f.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (rs j))).map
            (Int.castRingHom (ZMod s.target))) := by
  intro s f
  have hp := (Cogentic.mem_dyadicTargets.mp htarget).1
  letI : Fact ell.Prime := ⟨hp⟩
  have hd := (Construction.constructed_rational_fields hlarge htarget u₀ u₁ v₀ v₁).1.1
  change f.natDegree = Fixed.d (n.log2 + 1) at hd
  obtain ⟨hcount, hnd, _, _⟩ := Construction.target_roots hlarge htarget u₀ u₁ v₀ v₁
  refine ⟨fun row hrow he => (Construction.target_rows_clean hlarge htarget u₀ u₁ v₀ v₁ row hrow he).2, ?_⟩
  apply targetSplit_of_full_roots f ell hp (by rw [hd]; omega) _ hnd
  exact hcount.trans hd.symm

/-- Construct unit words for the oriented local particular solution and
for every local kernel direction by evaluating at the two field roots. -/
theorem localAffineFamily_unit_words {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (hf : candidateFiniteFamily n target (s.first, s.second) = some (marks, family))
    (hmarked : stageOne s = some rel) (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂]
    (θ₁ : K₁) (θ₂ : K₂)
    (h₁ : (polynomial s.first).eval₂ (Int.castRingHom K₁) θ₁ = 0)
    (h₂ : (polynomial s.second).eval₂ (Int.castRingHom K₂) θ₂ = 0)
    (hclean : ∀ row ∈ s.rows, row.q = s.target → row ∈ s.clean)
    (hsplit : let f := polynomial s.first
      (¬ (s.target : ℤ) ∣ f.leadingCoeff) ∧ ∃ (m : Nat) (rs : Fin m → ℤ),
        f.map (Int.castRingHom (ZMod s.target)) =
          (Polynomial.C f.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (rs j))).map
            (Int.castRingHom (ZMod s.target))) :
    let a (j : Fin rel.marks.length) := rel.marks.get j
    let t := orientedMarkCoefficients hw family.1 family.2.1
    (∃ (u₁ : (𝓞 K₁)ˣ) (u₂ : (𝓞 K₂)ˣ),
      (u₁ : K₁) = (s.target : K₁) ^ family.1.natAbs * ∏ j, ((a j : K₁) - θ₁) ^ (t j) ∧
      (u₂ : K₂) = ∏ j, ((a j : K₂) - θ₂) ^ (t j)) ∧
    ∀ v ∈ family.2.2, let w := orientedMarkCoefficients hw family.1 v
      ∃ (v₁ : (𝓞 K₁)ˣ) (v₂ : (𝓞 K₂)ˣ),
        (v₁ : K₁) = ∏ j, ((a j : K₁) - θ₁) ^ (w j) ∧
        (v₂ : K₂) = ∏ j, ((a j : K₂) - θ₂) ^ (w j) := by
  intro a t
  obtain ⟨_, htrow, hdirs⟩ := localAffineFamily_oriented_rows hm hf ht hr hpos hw hbase
  obtain ⟨u₁, hu₁⟩ := retainedAffineUnit_of_rows hmarked false θ₁ h₁ t family.1.natAbs htrow hclean
    (fun _ => hsplit)
  obtain ⟨u₂, hu₂⟩ := retainedAffineUnit_of_rows hmarked true θ₂ h₂ t family.1.natAbs htrow hclean
    (fun hz => (hz rfl).elim)
  constructor
  · refine ⟨u₁, u₂, hu₁, ?_⟩
    simpa [a] using hu₂
  · intro v hv w
    have hk := hdirs v hv
    have rows₁ := stageOne_affine_rows hmarked false
    have rows₂ := stageOne_affine_rows hmarked true
    have htop (j : Fin rel.marks.length) : rel.matrix 0 j = 1 := rfl
    obtain ⟨v₁, hv₁⟩ := rows₁.neutral_unit θ₁ h₁ 0 htop w hk
    obtain ⟨v₂, hv₂⟩ := rows₂.neutral_unit θ₂ h₂ 0 htop w hk
    exact ⟨v₁, v₂, by simpa only [Int.cast_natCast] using hv₁, by simpa only [Int.cast_natCast] using hv₂⟩

/-- The target power has zero Helmert projection. Thus both a target
word and a homogeneous word give the signed exact local observation. -/
theorem orientedUnitWord_observation {width degree dim : Nat} {rel : Marking.Relations}
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂]
    (p₁ : Fin degree → K₁ →+* ℝ) (p₂ : Fin degree → K₂ →+* ℝ)
    (code : Fin dim → Fin (degree - 1) ⊕ Fin (degree - 1)) (θ₁ : K₁) (θ₂ : K₂)
    (ha₁ : ∀ j : Fin rel.marks.length, (rel.marks.get j : K₁) - θ₁ ≠ 0)
    (ha₂ : ∀ j : Fin rel.marks.length, (rel.marks.get j : K₂) - θ₂ ≠ 0)
    (A : ℝ) (hA : 0 < A) (hw : width = rel.marks.length)
    (scale : Int) (v : List Int) (hlen : v.length = width) (target exponent : Nat) (hp : 0 < target)
    (hzero : ∑ j, orientedMarkCoefficients hw scale v j = 0)
    (u₁ : (𝓞 K₁)ˣ) (u₂ : (𝓞 K₂)ˣ)
    (hu₁ : (u₁ : K₁) = (target : K₁) ^ exponent * ∏ j,
      ((rel.marks.get j : K₁) - θ₁) ^ (orientedMarkCoefficients hw scale v j))
    (hu₂ : (u₂ : K₂) = ∏ j, ((rel.marks.get j : K₂) - θ₂) ^ (orientedMarkCoefficients hw scale v j)) :
    let M := pairedHelmertMatrix code * markLogs p₁ p₂ (fun j => (rel.marks.get j : K₁) - θ₁)
      (fun j => (rel.marks.get j : K₂) - θ₂) A
    ∀ i : Fin dim,
      observeUnitPair p₁ p₂ (pairedHelmertMatrix code) (unitClass u₁, unitClass u₂) i =
        (unitWordSign scale : ℝ) * realObservationDot v (List.ofFn (fun j : Fin width => M i (Fin.cast hw j))) := by
  intro M i
  have he := corrected_target_observation p₁ p₂ code (fun j => (rel.marks.get j : K₁) - θ₁)
    (fun j => (rel.marks.get j : K₂) - θ₂) ha₁ ha₂ A hA
    (orientedMarkCoefficients hw scale v) hzero target exponent hp u₁ u₂ hu₁ hu₂
  exact (congrFun he i).trans (orientedMarkCoefficients_observe hw scale v hlen M i)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
