/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.SaturationCoverage
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Units

namespace IntegerFactoring

private def involutionSubgroup {G : Type*} [Group G] (s : G) (hs : s * s = 1) :
    Subgroup G where
  carrier := {g | g = 1 ∨ g = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    change a = 1 ∨ a = s at ha
    change b = 1 ∨ b = s at hb
    change a * b = 1 ∨ a * b = s
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hs]
  inv_mem' := by
    intro a ha
    change a = 1 ∨ a = s at ha
    change a⁻¹ = 1 ∨ a⁻¹ = s
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left hs)

private theorem unit_sq_eq_one {p : ℕ} [Fact p.Prime] (v : (ZMod p)ˣ)
    (hv : v ^ 2 = 1) : v = 1 ∨ v = -1 := by
  have h := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hv
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
  rcases sq_eq_one_iff.mp h with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by simpa only [Units.val_neg, Units.val_one] using h))

private theorem unit_neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (-1 : (ZMod p)ˣ) ≠ 1 := by
  letI : Fact (2 < p) := ⟨hp⟩
  intro h
  exact ZMod.neg_one_ne_one (n := p) (by
    simpa only [Units.val_neg, Units.val_one] using
      congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h)

/-- A generating set of the product of the two local unit groups contains a
base whose square chain reaches one in exactly one coordinate at some index.
Use the least common annihilating square. At its predecessor the squares
are signs, and the matching sign pairs form a subgroup. -/
theorem generating_bases_separate {p q u t : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hu : Odd u) (S : Set ((ZMod p)ˣ × (ZMod q)ˣ))
    (hgen : Subgroup.closure S = ⊤)
    (hsat : ∀ z : (ZMod p)ˣ × (ZMod q)ˣ, z ^ (u * 2 ^ t) = 1) :
    ∃ z ∈ S, ∃ i < t,
      (z.1 ^ (u * 2 ^ i) = 1 ∧ z.2 ^ (u * 2 ^ i) ≠ 1) ∨
      (z.2 ^ (u * 2 ^ i) = 1 ∧ z.1 ^ (u * 2 ^ i) ≠ 1) := by
  classical
  let G := (ZMod p)ˣ × (ZMod q)ˣ
  let kills := fun j : ℕ => ∀ z : G, z ^ (u * 2 ^ j) = 1
  have hex : ∃ j, kills j := ⟨t, hsat⟩
  let k := Nat.find hex
  have hk : kills k := Nat.find_spec hex
  have hkt : k ≤ t := Nat.find_min' hex hsat
  have hkp : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    have hv := hk ((-1 : (ZMod p)ˣ), 1)
    have hvp : ((-1 : (ZMod p)ˣ) ^ (u * 2 ^ k)) = 1 :=
      congrArg (fun z : G => z.1) hv
    have hv' : ((-1 : (ZMod p)ˣ) ^ u) = 1 := by simpa only [hz, pow_zero, mul_one] using hvp
    letI : Fact (2 < p) := ⟨hp⟩
    exact ZMod.neg_one_ne_one (n := p) (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hu.neg_one_pow] using
        congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hv')
  let i := k - 1
  have hi : i < t := by dsimp [i]; omega
  have hik : i + 1 = k := by dsimp [i]; omega
  let E := u * 2 ^ i
  have hsq (z : G) : (z ^ E) ^ 2 = 1 := by
    rw [← pow_mul]
    change z ^ (u * 2 ^ i * 2) = 1
    rw [mul_assoc, ← pow_succ, hik]
    exact hk z
  let s : G := (-1, -1)
  have hss : s * s = 1 := by
    apply Prod.ext
    · change (-1 : (ZMod p)ˣ) * -1 = 1
      apply Units.ext
      simp [Units.val_mul, Units.val_neg]
    · change (-1 : (ZMod q)ˣ) * -1 = 1
      apply Units.ext
      simp [Units.val_mul, Units.val_neg]
  let diag := involutionSubgroup s hss
  by_contra hsep
  have hloc : ∀ z ∈ S, z ^ E ∈ diag := by
    intro z hz
    have hleft : (z.1 ^ E) ^ 2 = 1 := congrArg (fun x : G => x.1) (hsq z)
    have hright : (z.2 ^ E) ^ 2 = 1 := congrArg (fun x : G => x.2) (hsq z)
    change z ^ E = 1 ∨ z ^ E = s
    rcases unit_sq_eq_one _ hleft with ha | ha <;> rcases unit_sq_eq_one _ hright with hb | hb
    · exact Or.inl (Prod.ext ha hb)
    · exact (hsep ⟨z, hz, i, hi, Or.inl ⟨ha, fun h => unit_neg_one_ne_one hq (hb.symm.trans h)⟩⟩).elim
    · exact (hsep ⟨z, hz, i, hi, Or.inr ⟨hb, fun h => unit_neg_one_ne_one hp (ha.symm.trans h)⟩⟩).elim
    · exact Or.inr (Prod.ext ha hb)
  have hsub : Subgroup.closure S ≤ diag.comap (powMonoidHom E) :=
    (Subgroup.closure_le _).mpr (fun _ hz => hloc _ hz)
  have hall (z : G) : z ^ E = 1 ∨ z ^ E = s :=
    hsub (hgen.symm ▸ Subgroup.mem_top z)
  have hkill : kills i := by
    intro z
    apply Prod.ext
    · change z.1 ^ E = 1
      rcases hall (z.1, 1) with h | h
      · exact congrArg (fun x : G => x.1) h
      · have hv : (1 : (ZMod q)ˣ) ^ E = -1 := congrArg (fun x : G => x.2) h
        rw [one_pow] at hv
        exact (unit_neg_one_ne_one hq hv.symm).elim
    · change z.2 ^ E = 1
      rcases hall (1, z.2) with h | h
      · exact congrArg (fun x : G => x.2) h
      · have hv : (1 : (ZMod p)ˣ) ^ E = -1 := congrArg (fun x : G => x.1) h
        rw [one_pow] at hv
        exact (unit_neg_one_ne_one hp hv.symm).elim
  apply Nat.find_min hex (show i < k by dsimp [i]; omega) hkill

private theorem oddExponent_odd {m : ℕ} (hm : m ≠ 0) : Odd (oddExponent m) := by
  have hbits : littleEndianValue m.bits ≠ 0 := by
    simpa only [littleEndianValue_eq_bval, Groundwork.PolyT.bval_bits] using hm
  obtain ⟨k, hk⟩ := exponentWord_oddPart m.bits hbits
  exact ⟨k, by simpa [littleEndianValue_eq_bval, oddExponent, two_mul] using hk⟩

/-- A listed base represents a pair of units when both of its reductions
are invertible. -/
def basePairs (p q : ℕ) (bases : List ℕ) : Set ((ZMod p)ˣ × (ZMod q)ˣ) :=
  {z | ∃ a ∈ bases, (z.1 : ZMod p) = (a : ZMod p) ∧ (z.2 : ZMod q) = (a : ZMod q)}

private theorem dvd_test_iff_unit_power {p n a E : ℕ} [Fact p.Prime]
    (hpn : p ∣ n) {v : (ZMod p)ˣ} (hv : (v : ZMod p) = (a : ZMod p)) :
    p ∣ a ^ E % n - 1 ↔ v ^ E = 1 := by
  let r := a ^ E % n
  have hc : (r : ZMod p) = ((v ^ E : (ZMod p)ˣ) : ZMod p) := by
    calc
      (r : ZMod p) = ((r % p : ℕ) : ZMod p) := (ZMod.natCast_mod r p).symm
      _ = (((a ^ E % p : ℕ)) : ZMod p) := by
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ hpn]
      _ = ((v ^ E : (ZMod p)ˣ) : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, Units.val_pow_eq_pow_val, hv]
  have hr : 0 < r := by
    by_contra hz
    have hrz : r = 0 := by omega
    exact (Units.ne_zero (v ^ E)) (by simpa only [hrz, Nat.cast_zero] using hc.symm)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  change p ∣ r - 1 ↔ v ^ E = 1
  rw [dvd_predecessor_iff_mod_one hp hr]
  have hcast : r % p = 1 ↔ (r : ZMod p) = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hp] using
      (ZMod.natCast_eq_natCast_iff' r 1 p).symm
  rw [hcast, hc]
  constructor
  · intro h
    exact Units.ext (by simpa only [Units.val_one] using h)
  · intro h
    rw [h, Units.val_one]

/-- The deterministic splitter succeeds when the exponent covers both
local orders and the listed bases generate the product of local units. -/
theorem splitFromExponent_of_generation {p q n m : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (n_pos : 0 < n) (hm : m ≠ 0)
    (hpn : p ∣ n) (hqn : q ∣ n) (hpm : p - 1 ∣ m) (hqm : q - 1 ∣ m)
    (bases : List ℕ) (hgen : Subgroup.closure (basePairs p q bases) = ⊤) :
    splitFromExponent n m bases ≠ none := by
  let t := (exponentTicks m).length - 1
  have hd : m = oddExponent m * 2 ^ t := (exponent_decomposition m).trans (mul_comm _ _)
  have hsat : ∀ z : (ZMod p)ˣ × (ZMod q)ˣ, z ^ (oddExponent m * 2 ^ t) = 1 := by
    intro z
    rw [← hd]
    apply Prod.ext
    · change z.1 ^ m = 1
      obtain ⟨j, hj⟩ := hpm
      rw [hj, pow_mul, ZMod.units_pow_card_sub_one_eq_one, one_pow]
    · change z.2 ^ m = 1
      obtain ⟨j, hj⟩ := hqm
      rw [hj, pow_mul, ZMod.units_pow_card_sub_one_eq_one, one_pow]
  obtain ⟨z, hz, i, hi, hsep⟩ :=
    generating_bases_separate hp hq (oddExponent_odd hm) _ hgen hsat
  obtain ⟨a, ha, hvp, hvq⟩ := hz
  have hi' : i < (exponentTicks m).length := by dsimp [t] at hi; omega
  have hep := dvd_test_iff_unit_power (a := a) (E := oddExponent m * 2 ^ i) hpn hvp
  have heq := dvd_test_iff_unit_power (a := a) (E := oddExponent m * 2 ^ i) hqn hvq
  apply splitFromExponent_of_hit ha
  rcases hsep with ⟨hpone, hqne⟩ | ⟨hqone, hpne⟩
  · exact splitAtBase_of_separation n_pos hi' (by omega) hpn hqn
      (hep.mpr hpone) (fun h => hqne (heq.mp h))
  · exact splitAtBase_of_separation n_pos hi' (by omega) hqn hpn
      (heq.mpr hqone) (fun h => hpne (hep.mp h))

theorem splitFromVerifiedOrders_of_generation {p q n : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hn : 0 < n) (hpn : p ∣ n) (hqn : q ∣ n)
    (records : List (ℕ × ℕ)) (cap : List Unit) (bases : List ℕ)
    (hpm : p - 1 ∣ verifiedSaturatedExponent n records cap)
    (hqm : q - 1 ∣ verifiedSaturatedExponent n records cap)
    (hgen : Subgroup.closure (basePairs p q bases) = ⊤) :
    splitFromVerifiedOrders n records cap bases ≠ none :=
  splitFromExponent_of_generation hp hq hn (verifiedSaturatedExponent_ne_zero n records cap)
    hpn hqn hpm hqm bases hgen

/-- Unit residues actually represented by the listed integers. -/
def listedUnits (n : ℕ) (bases : List ℕ) : Set (ZMod n)ˣ :=
  {u | ∃ a ∈ bases, (u : ZMod n) = (a : ZMod n)}

private def reduceUnitPair {n p q : ℕ} (hp : p ∣ n) (hq : q ∣ n) :
    (ZMod n)ˣ →* ((ZMod p)ˣ × (ZMod q)ˣ) where
  toFun u := (ZMod.unitsMap hp u, ZMod.unitsMap hq u)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' x y := Prod.ext (map_mul _ x y) (map_mul _ x y)

private theorem reduceUnitPair_surjective {n p q : ℕ} [NeZero n]
    (hp : p ∣ n) (hq : q ∣ n) (hc : p.Coprime q) :
    Function.Surjective (reduceUnitPair hp hq) := by
  rintro ⟨x, y⟩
  let crt := ZMod.chineseRemainder hc
  let w : (ZMod p × ZMod q)ˣ :=
    ⟨(x.val, y.val), (x.inv, y.inv), Prod.ext x.val_inv y.val_inv, Prod.ext x.inv_val y.inv_val⟩
  let v := Units.map crt.symm.toMonoidHom w
  have hcrt : crt (v : ZMod (p * q)) = (x.val, y.val) := by
    change crt (crt.symm (x.val, y.val)) = (x.val, y.val)
    exact crt.apply_symm_apply _
  have hpq : p * q ∣ n := hc.mul_dvd_of_dvd_of_dvd hp hq
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpq v
  refine ⟨u, Prod.ext ?_ ?_⟩
  · have h := congrArg Prod.fst hcrt
    change (ZMod.cast (v : ZMod (p * q)) : ZMod p × ZMod q).1 = x.val at h
    have hv : ZMod.unitsMap (Nat.dvd_mul_right p q) v = x := by
      apply Units.ext
      rw [ZMod.unitsMap_val]
      simpa only [Prod.fst_zmod_cast] using h
    have he := DFunLike.congr_fun (ZMod.unitsMap_comp (Nat.dvd_mul_right p q) hpq) u
    change ZMod.unitsMap (Nat.dvd_mul_right p q) (ZMod.unitsMap hpq u) = ZMod.unitsMap hp u at he
    change ZMod.unitsMap hp u = x
    rw [hu, hv] at he
    exact he.symm
  · have h := congrArg Prod.snd hcrt
    change (ZMod.cast (v : ZMod (p * q)) : ZMod p × ZMod q).2 = y.val at h
    have hv : ZMod.unitsMap (Nat.dvd_mul_left q p) v = y := by
      apply Units.ext
      rw [ZMod.unitsMap_val]
      simpa only [Prod.snd_zmod_cast] using h
    have he := DFunLike.congr_fun (ZMod.unitsMap_comp (Nat.dvd_mul_left q p) hpq) u
    change ZMod.unitsMap (Nat.dvd_mul_left q p) (ZMod.unitsMap hpq u) = ZMod.unitsMap hq u at he
    change ZMod.unitsMap hq u = y
    rw [hu, hv] at he
    exact he.symm

theorem basePairs_generate_of_units_generate {n p q : ℕ} [NeZero n]
    (hp : p ∣ n) (hq : q ∣ n) (hc : p.Coprime q) (bases : List ℕ)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    Subgroup.closure (basePairs p q bases) = ⊤ := by
  let f := reduceUnitPair hp hq
  have hs : f '' listedUnits n bases ⊆ basePairs p q bases := by
    rintro _ ⟨u, ⟨a, ha, hu⟩, rfl⟩
    refine ⟨a, ha, ?_, ?_⟩
    · change (ZMod.unitsMap hp u : ZMod p) = (a : ZMod p)
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hp]
    · change (ZMod.unitsMap hq u : ZMod q) = (a : ZMod q)
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hq]
  apply top_unique
  rw [← Subgroup.map_top_of_surjective f (reduceUnitPair_surjective hp hq hc), ← hgen,
    MonoidHom.map_closure]
  exact Subgroup.closure_mono hs

/-- Complete the arithmetic backend once the analytical search supplies the
local-order coverage and small generating bases modulo the cofactor. -/
theorem splitFromVerifiedOrders_of_unit_generation {p q n : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hn : 0 < n) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (records : List (ℕ × ℕ)) (cap : List Unit) (bases : List ℕ)
    (hpm : p - 1 ∣ verifiedSaturatedExponent n records cap)
    (hqm : q - 1 ∣ verifiedSaturatedExponent n records cap)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    splitFromVerifiedOrders n records cap bases ≠ none := by
  letI : NeZero n := ⟨ne_of_gt hn⟩
  have hc : p.Coprime q := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hne
  exact splitFromVerifiedOrders_of_generation hp hq hn hpn hqn records cap bases hpm hqm
    (basePairs_generate_of_units_generate hpn hqn hc bases hgen)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
