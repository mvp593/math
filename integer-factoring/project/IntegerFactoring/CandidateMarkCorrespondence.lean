/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMarking
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup

namespace IntegerFactoring

theorem candidateFactorBase_nodup (n sieve : Nat) : (candidateFactorBase n sieve).Nodup := by
  unfold candidateFactorBase factoringPrimesThrough
  exact (List.nodup_range.filter _).filter _

theorem cleanIncidenceKeys_exists_residue {fields : List Int × List Int}
    {bases : List Nat} {key : IncidenceKey} (h : key ∈ cleanIncidenceKeys fields bases) :
    ∃ r : Nat, key.2 = Int.ofNat r := by
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  dsimp only at hr
  split at hr
  · exact ⟨r, congrArg Prod.snd (Option.some.inj hr).symm⟩
  · contradiction

theorem cleanIncidenceKeys_nodup (fields : List Int × List Int) {bases : List Nat}
    (hb : bases.Nodup) : (cleanIncidenceKeys fields bases).Nodup := by
  classical
  unfold cleanIncidenceKeys
  apply List.pairwise_flatMap.mpr
  constructor
  · intro q _
    apply List.Nodup.filterMap _ List.nodup_range
    intro a b key ha hb
    change _ = some key at ha
    change _ = some key at hb
    dsimp only at ha hb
    split at ha <;> split at hb
    · have he := congrArg Prod.snd ((Option.some.inj ha).trans (Option.some.inj hb).symm)
      exact Int.ofNat.inj he
    all_goals contradiction
  · apply hb.imp
    intro q r hqr a ha b hb h
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hb
    dsimp only at hi hj
    split at hi <;> split at hj
    · exact hqr (congrArg Prod.fst ((Option.some.inj hi).trans (h.trans (Option.some.inj hj).symm)))
    all_goals contradiction

/-- The executable target filter contains precisely one key for every
listed clean residue. -/
theorem cleanIncidenceKeys_target_perm {fields : List Int × List Int} {bases roots : List Nat}
    {target : Nat} (hbase : bases.Nodup) (hroots : roots.Nodup)
    (hspec : ∀ r : Nat, (target, Int.ofNat r) ∈ cleanIncidenceKeys fields bases ↔ r ∈ roots) :
    ((cleanIncidenceKeys fields bases).filter (fun key => key.1 == target)).Perm
      (roots.map fun r => (target, Int.ofNat r)) := by
  let label (r : Nat) : IncidenceKey := (target, Int.ofNat r)
  have hinj : Function.Injective label := fun _ _ h => Int.ofNat.inj (congrArg Prod.snd h)
  change List.Perm _ (roots.map label)
  apply (List.perm_ext_iff_of_nodup ((cleanIncidenceKeys_nodup fields hbase).filter _)
    (hroots.map hinj)).mpr
  intro key
  constructor
  · intro hm
    obtain ⟨hk, ht⟩ := List.mem_filter.mp hm
    obtain ⟨r, hr⟩ := cleanIncidenceKeys_exists_residue hk
    have he : key = label r := Prod.ext (beq_iff_eq.mp ht) hr
    rw [he] at hk
    exact List.mem_map.mpr ⟨r, (hspec r).mp hk, he.symm⟩
  · intro hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact List.mem_filter.mpr ⟨(hspec r).mpr hr, beq_self_eq_true _⟩

theorem cleanIncidenceKeys_target_length {fields : List Int × List Int} {bases roots : List Nat}
    {target : Nat} (hbase : bases.Nodup) (hroots : roots.Nodup)
    (hspec : ∀ r : Nat, (target, Int.ofNat r) ∈ cleanIncidenceKeys fields bases ↔ r ∈ roots) :
    ((cleanIncidenceKeys fields bases).filter (fun key => key.1 == target)).length = roots.length := by
  simpa only [List.length_map] using (cleanIncidenceKeys_target_perm hbase hroots hspec).length_eq

private theorem incidencePrimes_sublist (x : Int) (row : List (Nat × Nat)) :
    ((incidenceSupport x row).map Prod.fst).Sublist (row.map Prod.fst) := by
  induction row with
  | nil => simp [incidenceSupport]
  | cons e rest ih =>
    by_cases h : e.2 = 1
    · simpa [incidenceSupport, h] using List.Sublist.cons_cons e.1 ih
    · simpa [incidenceSupport, h] using List.Sublist.cons e.1 ih

private theorem simpleSmoothMark_primeFactors {v derivative : Nat} {bases : List Nat}
    {ticks : List Bool} {row : List (Nat × Nat)} (h : simpleSmoothMark v derivative bases ticks = some row)
    (hPrime : ∀ p ∈ bases, p.Prime) (x : Int) :
    let primes := (incidenceSupport x row).map Prod.fst
    primes.Sublist bases ∧ primes.Perm v.primeFactorsList := by
  obtain ⟨_, hb, hprod, hsq, _⟩ := simpleSmoothMark_sound h
  have hsub : ((incidenceSupport x row).map Prod.fst).Sublist bases := hb ▸ incidencePrimes_sublist x row
  have product_eq (keys : List IncidenceKey) :
      (keys.map Prod.fst).prod = keys.foldr (fun key acc => key.1 * acc) 1 := by
    induction keys with
    | nil => rfl
    | cons k keys ih => simp [ih]
  have hp : ((incidenceSupport x row).map Prod.fst).prod = v := by
    rw [product_eq, incidenceSupport_product _ _ hsq, hprod]
  exact ⟨hsub, Nat.primeFactorsList_unique hp (fun p hm => hPrime p (hsub.subset hm))⟩

theorem simpleSmoothMark_squarefree_supported {v derivative : Nat} {bases : List Nat}
    {ticks : List Bool} {row : List (Nat × Nat)} (h : simpleSmoothMark v derivative bases ticks = some row)
    (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime) :
    Squarefree v ∧ ∀ p, p.Prime → p ∣ v → p ∈ bases := by
  have hnz := (simpleSmoothMark_sound h).1
  obtain ⟨hsub, hperm⟩ := simpleSmoothMark_primeFactors h hPrime 0
  refine ⟨(Nat.squarefree_iff_nodup_primeFactorsList hnz).mpr
    (hperm.nodup_iff.mp (hsub.nodup hDistinct)), fun p hp hd => ?_⟩
  exact hsub.subset (hperm.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨hp, hd, hnz⟩))

/-- For an accepted mark, every nonzero valuation corresponds to exactly
one prime divisor of the norm and carries the mark's residue at that prime. -/
theorem simpleSmoothMark_support_spec {v derivative : Nat} {bases : List Nat} {ticks : List Bool}
    {row : List (Nat × Nat)} (h : simpleSmoothMark v derivative bases ticks = some row)
    (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime) (x : Int) :
    (incidenceSupport x row).length = v.primeFactors.card ∧
      ∀ p r, (p, r) ∈ incidenceSupport x row ↔ p.Prime ∧ p ∣ v ∧ x % Int.ofNat p = r := by
  have hnz := (simpleSmoothMark_sound h).1
  let primes := (incidenceSupport x row).map Prod.fst
  obtain ⟨hsub, hperm⟩ := simpleSmoothMark_primeFactors h hPrime x
  have hsingle : primes.Nodup := hsub.nodup hDistinct
  have hnd : v.primeFactorsList.Nodup := hperm.nodup_iff.mp hsingle
  refine ⟨?_, fun p r => ?_⟩
  · calc
      (incidenceSupport x row).length = primes.length := (List.length_map ..).symm
      _ = v.primeFactorsList.length := hperm.length_eq
      _ = v.primeFactors.card := by rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hnd]
  · constructor
    · intro hm
      have hmem : p ∈ primes := List.mem_map.mpr ⟨(p, r), hm, rfl⟩
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactorsList'.mp (hperm.mem_iff.mp hmem)
      exact ⟨hprime, hdvd, (mem_incidenceSupport.mp hm).2⟩
    · rintro ⟨hprime, hdvd, hres⟩
      have hmem := hperm.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨hprime, hdvd, hnz⟩)
      obtain ⟨⟨q, s⟩, hk, hq⟩ := List.mem_map.mp hmem
      change q = p at hq
      subst q
      exact mem_incidenceSupport.mpr ⟨(mem_incidenceSupport.mp hk).1, hres⟩

private theorem polynomialValue_modEq {q x y : Int} (h : x ≡ y [ZMOD q]) (cs : List Int) :
    polynomialValue x cs ≡ polynomialValue y cs [ZMOD q] := by
  induction cs with
  | nil => exact Int.ModEq.refl _
  | cons a cs ih =>
    change a + x * polynomialValue x cs ≡ a + y * polynomialValue y cs [ZMOD q]
    exact (Int.ModEq.refl a).add (h.mul ih)

/-- On a retained mark, the sparse incidence test for a clean root is the
same congruence test as the full finite matrix. -/
theorem cleanIncidenceEntry_iff_residue {fields : List Int × List Int} {bases : List Nat}
    {x : Int} {p r : Nat} {ticks : List Bool} {row : List (Nat × Nat)}
    (hDistinct : bases.Nodup) (hPrime : ∀ q ∈ bases, q.Prime)
    (hmark : simpleSmoothMark (polynomialValue x fields.1).natAbs
      (polynomialValue x (derivativeCoefficients fields.1)).natAbs bases ticks = some row)
    (hkey : (p, Int.ofNat r) ∈ cleanIncidenceKeys fields bases) :
    incidenceEntry (incidenceSupport x row) (p, Int.ofNat r) = true ↔ x % Int.ofNat p = Int.ofNat r := by
  obtain ⟨hBase, _, hRoot, _, _⟩ := mem_cleanIncidenceKeys.mp hkey
  rw [incidenceEntry_eq_true, (simpleSmoothMark_support_spec hmark hDistinct hPrime x).2]
  refine ⟨fun h => h.2.2, fun h => ⟨hPrime p hBase, ?_, h⟩⟩
  have he : x ≡ Int.ofNat r [ZMOD Int.ofNat p] := by
    simpa only [h] using (Int.mod_modEq x (Int.ofNat p)).symm
  have hv := polynomialValue_modEq he fields.1
  change polynomialValue x fields.1 % Int.ofNat p = _ at hv
  rw [hRoot] at hv
  exact Int.natCast_dvd.mp (Int.dvd_iff_emod_eq_zero.mpr hv)

/-- A mark hits a clean row exactly when the prime divides its norm
and divides neither the derivative nor the other norm. -/
theorem cleanIncidenceKeys_canonicalResidue_iff {fields : List Int × List Int} {bases : List Nat}
    {p : Nat} {x : Int} (hp : 0 < p) :
    (p, x % Int.ofNat p) ∈ cleanIncidenceKeys fields bases ↔
      p ∈ bases ∧ p ∣ (polynomialValue x fields.1).natAbs ∧
        ¬ p ∣ (polynomialValue x (derivativeCoefficients fields.1)).natAbs ∧
        ¬ p ∣ (polynomialValue x fields.2).natAbs := by
  let r := (x % Int.ofNat p).toNat
  have hcast : Int.ofNat r = x % Int.ofNat p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hp.ne'))
  have hr : r < p := by
    apply Int.ofNat_lt.mp
    change Int.ofNat r < Int.ofNat p
    rw [hcast]
    exact Int.emod_lt_of_pos _ (Int.ofNat_lt.mpr hp)
  have hmod : Int.ofNat r ≡ x [ZMOD Int.ofNat p] := by
    rw [hcast]
    exact Int.mod_modEq x (Int.ofNat p)
  have hnorm (cs : List Int) : polynomialValue (Int.ofNat r) cs % Int.ofNat p = 0 ↔
      p ∣ (polynomialValue x cs).natAbs := by
    have he := polynomialValue_modEq hmod cs
    change polynomialValue (Int.ofNat r) cs % Int.ofNat p = polynomialValue x cs % Int.ofNat p at he
    rw [he, ← Int.dvd_iff_emod_eq_zero]
    exact Int.natCast_dvd
  rw [← hcast, mem_cleanIncidenceKeys]
  simp only [ne_eq, hnorm, hr, true_and]

/-- Squarefree smooth norms that hit only clean roots produce an actual
retained column when they satisfy the support-size bound. -/
theorem candidateRelationColumns_of_clean_norms {n sieve a : Nat} {fields : List Int × List Int}
    {bases : List Nat} (ha : a ∈ candidateMarkPoints n sieve)
    (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime)
    (hl : Squarefree (polynomialValue (Int.ofNat a) fields.1).natAbs)
    (hr : Squarefree (polynomialValue (Int.ofNat a) fields.2).natAbs)
    (hBaseL : ∀ p, p.Prime → p ∣ (polynomialValue (Int.ofNat a) fields.1).natAbs → p ∈ bases)
    (hBaseR : ∀ p, p.Prime → p ∣ (polynomialValue (Int.ofNat a) fields.2).natAbs → p ∈ bases)
    (hCleanL : ∀ p ∈ bases, p ∣ (polynomialValue (Int.ofNat a) fields.1).natAbs →
      (p, Int.ofNat a % Int.ofNat p) ∈ cleanIncidenceKeys fields bases)
    (hCleanR : ∀ p ∈ bases, p ∣ (polynomialValue (Int.ofNat a) fields.2).natAbs →
      (p, Int.ofNat a % Int.ofNat p) ∈ cleanIncidenceKeys fields.swap bases)
    (hsize : 1 + (polynomialValue (Int.ofNat a) fields.1).natAbs.primeFactors.card +
      (polynomialValue (Int.ofNat a) fields.2).natAbs.primeFactors.card ≤ factoringLog n) :
    ∃ marks : PairedRows, evaluateBinaryMark (Int.ofNat a) fields.1 fields.2 bases bases = some marks ∧
      (Int.ofNat a, incidenceSupport (Int.ofNat a) marks.1, incidenceSupport (Int.ofNat a) marks.2) ∈
        candidateRelationColumns n sieve fields bases := by
  let x := Int.ofNat a
  let lv := (polynomialValue x fields.1).natAbs
  let rv := (polynomialValue x fields.2).natAbs
  let ld := (polynomialValue x (derivativeCoefficients fields.1)).natAbs
  let rd := (polynomialValue x (derivativeCoefficients fields.2)).natAbs
  have hlClean (p : Nat) (hp : p.Prime) (hd : p ∣ lv) : ¬ p ∣ ld ∧ ¬ p ∣ rv :=
    ((cleanIncidenceKeys_canonicalResidue_iff hp.pos).mp (hCleanL p (hBaseL p hp hd) hd)).2.2
  have hrClean (p : Nat) (hp : p.Prime) (hd : p ∣ rv) : ¬ p ∣ rd :=
    ((cleanIncidenceKeys_canonicalResidue_iff hp.pos).mp (hCleanR p (hBaseR p hp hd) hd)).2.2.1
  have hcop : lv.gcd rv = 1 := Nat.coprime_of_dvd (fun p hp hd => (hlClean p hp hd).2)
  have hld : lv.gcd ld = 1 := Nat.coprime_of_dvd (fun p hp hd => (hlClean p hp hd).1)
  have hrd : rv.gcd rd = 1 := Nat.coprime_of_dvd hrClean
  have hleft := simpleSmoothMark_of_squarefree hl hPrime hBaseL hld
  have hright := simpleSmoothMark_of_squarefree hr hPrime hBaseR hrd
  let marks : PairedRows := ((smoothDivision lv.bits bases lv).2, (smoothDivision rv.bits bases rv).2)
  have hmark : evaluateBinaryMark x fields.1 fields.2 bases bases = some marks := by
    unfold evaluateBinaryMark
    dsimp only
    apply pairedSmoothMark_spec.mpr
    simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative]
    exact ⟨hcop, hleft, hright⟩
  have hlSize := (simpleSmoothMark_support_spec hleft hDistinct hPrime x).1
  have hrSize := (simpleSmoothMark_support_spec hright hDistinct hPrime x).1
  refine ⟨marks, hmark, mem_candidateRelationColumns_of_accepted ha hmark ?_⟩
  change 1 + (incidenceSupport x (smoothDivision lv.bits bases lv).2).length +
    (incidenceSupport x (smoothDivision rv.bits bases rv).2).length ≤ factoringLog n
  rw [hlSize, hrSize]
  exact hsize

/-- The norm is squarefree and each prime in its support hits a clean row. -/
def candidateMarkNormSpec (fields : List Int × List Int) (bases : List Nat) (x : Int) : Prop :=
  let v := (polynomialValue x fields.1).natAbs
  Squarefree v ∧ ∀ p, p.Prime → p ∣ v → p ∈ bases ∧
    (p, x % Int.ofNat p) ∈ cleanIncidenceKeys fields bases

private theorem candidateMarkNormSpec_of_accepted {fields : List Int × List Int} {bases : List Nat}
    {x : Int} {ticks : List Bool} {row : List (Nat × Nat)}
    (h : simpleSmoothMark (polynomialValue x fields.1).natAbs
        (polynomialValue x (derivativeCoefficients fields.1)).natAbs bases ticks = some row)
    (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime)
    (hc : (polynomialValue x fields.1).natAbs.gcd (polynomialValue x fields.2).natAbs = 1) :
    candidateMarkNormSpec fields bases x := by
  obtain ⟨hsq, hbase⟩ := simpleSmoothMark_squarefree_supported h hDistinct hPrime
  have hd := (simpleSmoothMark_sound h).2.2.2.2
  refine ⟨hsq, fun p hp hv => ⟨hbase p hp hv, ?_⟩⟩
  apply (cleanIncidenceKeys_canonicalResidue_iff hp.pos).mpr
  refine ⟨hbase p hp hv, hv, fun he => hp.not_dvd_one ?_, fun he => hp.not_dvd_one ?_⟩
  · rw [← hd]
    exact Nat.dvd_gcd hv he
  · rw [← hc]
    exact Nat.dvd_gcd hv he

/-- A position is retained exactly when both norms satisfy the clean,
squarefree support test and the support fits the relation width cap. -/
theorem candidateRelationColumns_positions_iff {n sieve a : Nat} {fields : List Int × List Int}
    {bases : List Nat} (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime) :
    let x := Int.ofNat a
    x ∈ (candidateRelationColumns n sieve fields bases).map Prod.fst ↔
      a ∈ candidateMarkPoints n sieve ∧ candidateMarkNormSpec fields bases x ∧
      candidateMarkNormSpec fields.swap bases x ∧
      1 + (polynomialValue x fields.1).natAbs.primeFactors.card +
        (polynomialValue x fields.2).natAbs.primeFactors.card ≤ factoringLog n := by
  dsimp only
  constructor
  · rintro hm
    obtain ⟨⟨x, left, right⟩, hcol, hx⟩ := List.mem_map.mp hm
    change x = Int.ofNat a at hx
    subst x
    unfold candidateRelationColumns at hcol
    obtain ⟨hcol, hsize⟩ := List.mem_filter.mp hcol
    have hcap := of_decide_eq_true hsize
    change 1 + left.length + right.length ≤ factoringLog n at hcap
    unfold binaryRelationColumns at hcol
    obtain ⟨hpoints, ⟨rowL, rowR⟩, hmark, hleft, hright⟩ := mem_collectRelationColumns.mp hcol
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hpoints
    have hba : b = a := Int.ofNat.inj he
    subst b
    unfold evaluateBinaryMark at hmark
    dsimp only at hmark
    obtain ⟨hc, hl, hr⟩ := pairedSmoothMark_spec.mp hmark
    simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative] at hc hl hr
    refine ⟨hb, candidateMarkNormSpec_of_accepted hl hDistinct hPrime hc, ?_, ?_⟩
    · exact candidateMarkNormSpec_of_accepted (fields := fields.swap) hr hDistinct hPrime
        ((Nat.gcd_comm _ _).trans hc)
    · rw [← hleft, ← hright, (simpleSmoothMark_support_spec hl hDistinct hPrime _).1,
        (simpleSmoothMark_support_spec hr hDistinct hPrime _).1] at hcap
      exact hcap
  · rintro ⟨ha, ⟨hl, hsl⟩, ⟨hr, hsr⟩, hsize⟩
    obtain ⟨marks, _, hcol⟩ := candidateRelationColumns_of_clean_norms ha hDistinct hPrime hl hr
      (fun p hp hdiv => (hsl p hp hdiv).1) (fun p hp hdiv => (hsr p hp hdiv).1)
      (fun p hp hdiv => (hsl p (hPrime p hp) hdiv).2) (fun p hp hdiv => (hsr p (hPrime p hp) hdiv).2)
      hsize
    exact List.mem_map.mpr ⟨_, hcol, rfl⟩

private theorem collectRelationColumns_positions_sublist (points : List Int) (visit : Int → Option PairedRows) :
    ((collectRelationColumns points visit).map Prod.fst).Sublist points := by
  induction points with
  | nil => simp [collectRelationColumns]
  | cons x xs ih =>
    cases hv : visit x with
    | none => simpa [collectRelationColumns, relationColumn, hv] using List.Sublist.cons x ih
    | some rows => simpa [collectRelationColumns, relationColumn, hv] using List.Sublist.cons_cons x ih

/-- The executable solver receives the retained positions in increasing order. -/
theorem candidateRelationColumns_positions_sorted (n sieve : Nat) (fields : List Int × List Int) (bases : List Nat) :
    ((candidateRelationColumns n sieve fields bases).map Prod.fst).Pairwise (· < ·) := by
  unfold candidateRelationColumns binaryRelationColumns
  refine List.Pairwise.sublist
    (((List.filter_sublist ..).map Prod.fst).trans (collectRelationColumns_positions_sublist ..)) ?_
  apply List.pairwise_map.mpr
  exact ((List.pairwise_lt_range' (s := 1) 1 (by decide)).filter _).imp
    (fun h => Int.ofNat_lt.mpr h)

/-- Each retained column agrees with the full residue matrix on all clean rows. -/
theorem candidateRelationColumn_matches_clean_rows {n sieve : Nat} {fields : List Int × List Int}
    {bases : List Nat} {column : RelationColumn}
    (hDistinct : bases.Nodup) (hPrime : ∀ p ∈ bases, p.Prime)
    (hcolumn : column ∈ candidateRelationColumns n sieve fields bases) :
    (∀ p r : Nat, (p, Int.ofNat r) ∈ cleanIncidenceKeys fields bases →
      (incidenceEntry column.2.1 (p, Int.ofNat r) = true ↔ column.1 % Int.ofNat p = Int.ofNat r)) ∧
    (∀ p r : Nat, (p, Int.ofNat r) ∈ cleanIncidenceKeys fields.swap bases →
      (incidenceEntry column.2.2 (p, Int.ofNat r) = true ↔ column.1 % Int.ofNat p = Int.ofNat r)) := by
  obtain ⟨x, left, right⟩ := column
  unfold candidateRelationColumns at hcolumn
  have hm := (List.mem_filter.mp hcolumn).1
  unfold binaryRelationColumns at hm
  obtain ⟨_, ⟨rowL, rowR⟩, hmark, hleft, hright⟩ := mem_collectRelationColumns.mp hm
  unfold evaluateBinaryMark at hmark
  dsimp only at hmark
  obtain ⟨_, hl, hr⟩ := pairedSmoothMark_spec.mp hmark
  simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative] at hl hr
  constructor
  · intro p r hk
    rw [← hleft]
    exact cleanIncidenceEntry_iff_residue hDistinct hPrime hl hk
  · intro p r hk
    rw [← hright]
    exact cleanIncidenceEntry_iff_residue hDistinct hPrime hr hk

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
