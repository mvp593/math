/-
Adapted from Yao Xu's ArtinPrimitiveRoots/Reduction.lean, Apache-2.0.
Extracted finite arithmetic only; record bounds on the CRT representative.
See LICENSE-XU in the problem directory.
-/
import Mathlib

namespace ArtinPrimitiveRoots

private def progressionFactors (a : ℤ) : Finset ℕ :=
  insert 3 (a.natAbs.primeFactors.erase 2)

private def defaultResidue (l : ℕ) : ℕ := if l = 3 then 2 else 4

private theorem progressionFactors_prime (a : ℤ) :
    ∀ l ∈ progressionFactors a, l.Prime := by
  intro l hl
  rcases Finset.mem_insert.mp hl with h | h
  · simpa [h] using Nat.prime_three
  · exact Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2

private theorem progressionFactors_ne_two (a : ℤ) :
    ∀ l ∈ progressionFactors a, l ≠ 2 := by
  intro l hl
  rcases Finset.mem_insert.mp hl with h | h
  · simpa [h]
  · exact (Finset.mem_erase.mp h).1

private theorem prime_in_class_not_dvd {a : ℤ} (ha0 : a.natAbs ≠ 0)
    {u p : ℕ}
    (hg : Int.gcd (u : ℤ) (8 * (progressionFactors a).prod id : ℕ) = 1)
    (hclass : (p : ℤ) ≡ (u : ℤ) [ZMOD (8 * (progressionFactors a).prod id)])
    (hp : p.Prime) : ¬ (p : ℤ) ∣ a := by
  intro hpa
  have hpaNat : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
  have hpM : p ∣ 8 * (progressionFactors a).prod id := by
    by_cases hp2 : p = 2
    · subst p
      exact dvd_mul_of_dvd_left (by norm_num : 2 ∣ 8) _
    · have hpfac : p ∈ a.natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpaNat, ha0⟩
      have hpF : p ∈ progressionFactors a := by
        simp [progressionFactors, hp2, hpfac]
      have hpR : p ∣ (progressionFactors a).prod id :=
        Finset.dvd_prod_of_mem _ hpF
      exact dvd_mul_of_dvd_right hpR 8
  have hpMInt : (p : ℤ) ∣ (8 * (progressionFactors a).prod id : ℕ) :=
    Int.natCast_dvd_natCast.mpr hpM
  have hpDiff : (p : ℤ) ∣ (u : ℤ) - p := hpMInt.trans hclass.dvd
  have hpU : (p : ℤ) ∣ (u : ℤ) := by
    have h := Int.dvd_add hpDiff (dvd_rfl : (p : ℤ) ∣ (p : ℤ))
    simpa using h
  have hpUNat : p ∣ u := by simpa using (Int.natCast_dvd.mp hpU)
  have hcop : Nat.Coprime u (8 * (progressionFactors a).prod id) := by
    change Nat.gcd u (8 * (progressionFactors a).prod id) = 1
    have h := hg
    rw [Int.gcd_def] at h
    simpa only [Int.natAbs_natCast] using h
  have hcommon : p ∣ Nat.gcd u (8 * (progressionFactors a).prod id) :=
    Nat.dvd_gcd hpUNat hpM
  rw [hcop] at hcommon
  exact hp.ne_one (Nat.dvd_one.mp hcommon)

private theorem legendre_square_factor {a e : ℤ} {t d p : ℕ} [Fact p.Prime]
    (hpart : a = e * ((t : ℤ) ^ 2 * d))
    (hnot : ¬ (p : ℤ) ∣ a)
    (hsigned : legendreSym p (e * (d : ℤ)) = -1) :
    legendreSym p a = -1 := by
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hz
    exact hnot ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
  have ht0 : ((t : ℤ) : ZMod p) ≠ 0 := by
    intro ht
    have hazero : (a : ZMod p) = 0 := by
      rw [hpart]
      simp only [Int.cast_mul, Int.cast_pow]
      rw [ht]
      simp
    exact ha0 hazero
  have htsq : legendreSym p ((t : ℤ) ^ 2) = 1 := legendreSym.sq_one' p ht0
  calc
    legendreSym p a = legendreSym p (e * ((t : ℤ) ^ 2 * d)) := by rw [hpart]
    _ = legendreSym p e * legendreSym p ((t : ℤ) ^ 2 * d) := legendreSym.mul p e _
    _ = legendreSym p e * (legendreSym p ((t : ℤ) ^ 2) * legendreSym p d) := by
      rw [legendreSym.mul p ((t : ℤ) ^ 2) d]
    _ = legendreSym p e * legendreSym p d := by rw [htsq]; simp
    _ = legendreSym p (e * (d : ℤ)) := (legendreSym.mul p e d).symm
    _ = -1 := hsigned

private theorem defaultResidue_pos (a : ℤ) :
    ∀ l ∈ progressionFactors a, 0 < defaultResidue l := by
  intro l hl
  by_cases h : l = 3 <;> simp [defaultResidue, h]

private theorem defaultResidue_ne_one (a : ℤ) :
    ∀ l ∈ progressionFactors a, defaultResidue l ≠ 1 := by
  intro l hl
  by_cases h : l = 3 <;> simp [defaultResidue, h]

private theorem defaultResidue_lt (a : ℤ) :
    ∀ l ∈ progressionFactors a, defaultResidue l < l := by
  intro l hl
  have hp := progressionFactors_prime a l hl
  by_cases h3 : l = 3
  · simp [defaultResidue, h3]
  · have h2 : l ≠ 2 := progressionFactors_ne_two a l hl
    have h4 : l ≠ 4 := by
      intro h4
      subst l
      norm_num at hp
    have hge2 : 2 ≤ l := hp.two_le
    have h5 : 5 ≤ l := by omega
    have h4lt : 4 < l := by omega
    simpa [defaultResidue, h3] using h4lt

private theorem abs_gt_one_of_admissible (a : ℤ) (ha : a ≠ -1) (ha' : ¬ IsSquare a) :
    1 < |a| := by
  by_contra h
  have habs : |a| ≤ 1 := le_of_not_gt h
  have hv : a = -1 ∨ a = 0 ∨ a = 1 := by
    have h' := abs_le.mp habs
    omega
  rcases hv with hneg | hzero | hone
  · exact ha hneg
  · subst a
    exact ha' ⟨0, by norm_num⟩
  · subst a
    exact ha' ⟨1, by norm_num⟩

private theorem squarefree_part (a : ℤ) :
    ∃ t d : ℕ, a.natAbs = t ^ 2 * d ∧ Squarefree d := by
  obtain ⟨t, d, h, hd⟩ := exists_sq_mul_squarefree a.natAbs
  exact ⟨t, d, h.symm, hd⟩

private theorem int_eq_sign_mul_natAbs (a : ℤ) :
    a = Int.sign a * (a.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  exact (Int.sign_mul_abs a).symm

private theorem natAbs_ne_zero_of_admissible (a : ℤ) (ha : a ≠ -1) (ha' : ¬ IsSquare a) :
    a.natAbs ≠ 0 := by
  have habs := abs_gt_one_of_admissible a ha ha'
  intro hz
  have hz' : |a| = 0 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz
  rw [hz'] at habs
  norm_num at habs

private theorem signed_squarefree_part (a : ℤ) :
    ∃ t d : ℕ, a = Int.sign a * ((t : ℤ) ^ 2 * d) ∧
      a.natAbs = t ^ 2 * d ∧ Squarefree d := by
  obtain ⟨t, d, hnat, hd⟩ := squarefree_part a
  have hcast : (a.natAbs : ℤ) = (t : ℤ) ^ 2 * d := by exact_mod_cast hnat
  refine ⟨t, d, ?_, hnat, hd⟩
  calc
    a = Int.sign a * (a.natAbs : ℤ) := int_eq_sign_mul_natAbs a
    _ = Int.sign a * ((t : ℤ) ^ 2 * d) := by rw [hcast]

private theorem sign_eq_one_or_neg_one_of_not_square {a : ℤ} (ha' : ¬ IsSquare a) :
    Int.sign a = 1 ∨ Int.sign a = -1 := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact (ha' ⟨0, by norm_num⟩).elim
      | succ n => exact Or.inl (by simp [Int.sign])
  | negSucc n => exact Or.inr (by simp [Int.sign])

private theorem square_of_positive_sign_part_one {a : ℤ} {t d : ℕ}
    (hsign : Int.sign a = 1)
    (hpart : a = Int.sign a * ((t : ℤ) ^ 2 * d)) (hd : d = 1) : IsSquare a := by
  rw [isSquare_iff_exists_sq]
  refine ⟨(t : ℤ), ?_⟩
  rw [hpart, hsign, hd]
  ring

private theorem exists_low_choice {e : ℤ} {d : ℕ}
    (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6)
    (hnot : ¬ (e = 1 ∧ d = 1)) :
    ∃ r c : ℕ,
      ((c = 2 ∧ (r = 3 ∨ r = 7)) ∨ (c = 4 ∧ r = 5)) ∧
      ((e = -1 ∧ d = 1 ∧ r = 3) ∨
        (e = 1 ∧ d = 2 ∧ r = 3) ∨
        (e = -1 ∧ d = 2 ∧ r = 7) ∨
        (e = 1 ∧ d = 3 ∧ r = 5) ∨
        (e = -1 ∧ d = 3 ∧ r = 5) ∨
        (e = 1 ∧ d = 6 ∧ r = 3) ∨
        (e = -1 ∧ d = 6 ∧ r = 7)) := by
  rcases hd with hd1 | hd2 | hd3 | hd6
  · subst d
    rcases he with he | he
    · subst e
      exact (hnot ⟨rfl, rfl⟩).elim
    · subst e
      exact ⟨3, 2, by simp, by simp⟩
  · subst d
    rcases he with he | he
    · subst e
      exact ⟨3, 2, by simp, by simp⟩
    · subst e
      exact ⟨7, 2, by simp, by simp⟩

  · subst d
    rcases he with he | he
    · subst e
      exact ⟨5, 4, by simp, by simp⟩
    · subst e
      exact ⟨5, 4, by simp, by simp⟩
  · subst d
    rcases he with he | he
    · subst e
      exact ⟨3, 2, by simp, by simp⟩
    · subst e
      exact ⟨7, 2, by simp, by simp⟩

private theorem nat_predecessor_eq {u r c q : ℕ}
    (hcr : (c = 2 ∧ (r = 3 ∨ r = 7)) ∨ (c = 4 ∧ r = 5))
    (hu8 : u ≡ r [MOD 8]) (hq : q = (u - 1) / c) : u = c * q + 1 := by
  have hur : u % 8 = r := by
    have hrlt : r < 8 := by rcases hcr with ⟨_, hr | hr⟩ | ⟨_, hr⟩ <;> simp [hr]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hu8
  rcases hcr with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · rcases hr with hr3 | hr7
    · rw [hc] at hq ⊢
      rw [hr3] at hur
      have hdiv : 2 ∣ u - 1 := by omega
      have hmul := Nat.mul_div_cancel' hdiv
      omega
    · rw [hc] at hq ⊢
      rw [hr7] at hur
      have hdiv : 2 ∣ u - 1 := by omega
      have hmul := Nat.mul_div_cancel' hdiv
      omega
  · rw [hc] at hq ⊢
    rw [hr] at hur
    have hdiv : 4 ∣ u - 1 := by omega
    have hmul := Nat.mul_div_cancel' hdiv
    omega

private theorem squarefree_part_cases {d : ℕ} (hd : Squarefree d) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ ∃ j : ℕ, j.Prime ∧ 5 ≤ j ∧ j ∣ d := by
  by_cases hlarge : ∃ j : ℕ, j.Prime ∧ 5 ≤ j ∧ j ∣ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr hlarge)))
  · have hsub : d.primeFactors ⊆ {2, 3} := by
      intro q hq
      have hq' := (Nat.mem_primeFactors.mp hq)
      rcases hq' with ⟨hqPrime, hqd⟩
      have hqeq : q = 2 ∨ q = 3 := by
        by_contra hne
        have hqge2 : 2 ≤ q := hqPrime.two_le
        have hqne4 : q ≠ 4 := by
          intro hq4
          subst q
          norm_num at hqPrime
        have hqge5 : 5 ≤ q := by omega
        exact hlarge ⟨q, hqPrime, hqge5, hqd.1⟩
      simpa [hqeq]
    have hprod : (∏ q ∈ d.primeFactors, q) ∣ 6 := by
      calc
        (∏ q ∈ d.primeFactors, q) ∣ ∏ q ∈ ({2, 3} : Finset ℕ), q :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = 6 := by norm_num
    have hdvd : d ∣ 6 := by
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      exact hprod
    have hle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> simp_all

private theorem exists_nonsquare_residue {j : ℕ} [Fact j.Prime] (hj5 : 5 ≤ j) :
    ∃ v : ℕ, legendreSym j (v : ℤ) = -1 ∧ 0 < v ∧ v < j ∧ v ≠ 1 := by
  have hj : j.Prime := Fact.out
  letI : NeZero j := ⟨hj.ne_zero⟩
  have hj2 : j ≠ 2 := by omega
  have hchar : ringChar (ZMod j) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hj2
  obtain ⟨z, hz⟩ : ∃ z : ZMod j, quadraticChar (ZMod j) z = -1 :=
    quadraticChar_exists_neg_one hchar
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  refine ⟨z.val, ?_, ?_, z.val_lt, ?_⟩
  · simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hz
  · exact Nat.pos_of_ne_zero (z.val_ne_zero.mpr hz0)
  · exact (ZMod.val_eq_one hj.one_lt z).not.mpr hz1

private theorem legendreSym_four_eq_one {j : ℕ} [Fact j.Prime] (hj5 : 5 ≤ j) :
    legendreSym j (4 : ℤ) = 1 := by
  have hj : j.Prime := Fact.out
  have hnonzeroNat : (4 : ZMod j) ≠ 0 := by
    intro h
    have hdvd : j ∣ 4 := (ZMod.natCast_eq_zero_iff 4 j).mp h
    have hle : j ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hnonzero : ((4 : ℤ) : ZMod j) ≠ 0 := by exact_mod_cast hnonzeroNat
  rw [legendreSym.eq_one_iff j hnonzero]
  exact ⟨2, by norm_num⟩

private theorem legendreSym_three_two : legendreSym 3 (2 : ℤ) = -1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [legendreSym.eq_neg_one_iff 3]
  decide

private theorem exists_residue_for_symbol {j : ℕ} [Fact j.Prime] (hj5 : 5 ≤ j)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ v : ℕ, 0 < v ∧ v < j ∧ v ≠ 1 ∧ legendreSym j (v : ℤ) = s := by
  rcases hs with h1 | hneg
  · subst s
    refine ⟨4, by norm_num, by omega, by norm_num, ?_⟩
    exact legendreSym_four_eq_one hj5
  · subst s
    obtain ⟨v, hv, hpos, hlt, hne⟩ := exists_nonsquare_residue hj5
    exact ⟨v, hpos, hlt, hne, hv⟩

private theorem crt_mod8 {F : Finset ℕ} (hprime : ∀ l ∈ F, l.Prime)
    (hnot2 : ∀ l ∈ F, l ≠ 2) (r : ℕ) (hr : r < 8)
    (b : ℕ → ℕ) (hb : ∀ l ∈ F, b l < l) :
    ∃ u : ℕ, u < 8 * F.prod id ∧ u ≡ r [MOD 8] ∧
      ∀ l ∈ F, u ≡ b l [MOD l] := by
  classical
  let R : ℕ := F.prod id
  have hRpos : 0 < R := by
    dsimp [R]
    apply Finset.prod_pos
    intro l hl
    exact (hprime l hl).pos
  have hRodd : Odd R := by
    have haux : ∀ G : Finset ℕ, (∀ l ∈ G, l.Prime) → (∀ l ∈ G, l ≠ 2) →
        Odd (G.prod id) := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert l s hls ih =>
          intro hpr hne
          rw [Finset.prod_insert hls]
          apply ((hpr l (by simp)).odd_of_ne_two (hne l (by simp))).mul
          exact ih (by intro q hq; exact hpr q (by simp [hq]))
            (by intro q hq; exact hne q (by simp [hq]))
    exact haux F hprime hnot2
  have h2R : Nat.Coprime 2 R := Nat.coprime_two_left.mpr hRodd
  have h8R : Nat.Coprime 8 R := by
    have hpow : Nat.Coprime (2 ^ 3) R :=
      (Nat.coprime_pow_left_iff (by norm_num : 0 < 3) 2 R).mpr h2R
    simpa using hpow
  have hpair : Set.Pairwise (F : Set ℕ) (fun l m : ℕ => Nat.Coprime l m) := by
    intro l hl m hm hlm
    exact (Nat.coprime_primes (hprime l hl) (hprime m hm)).2 hlm
  have hmoduli : ∀ l ∈ F, l ≠ 0 := by
    intro l hl
    exact (hprime l hl).ne_zero
  let vSub := Nat.chineseRemainderOfFinset b id F hmoduli hpair
  let w := Nat.chineseRemainder h8R r (vSub : ℕ)
  have hwlt : (w : ℕ) < 8 * R :=
    Nat.chineseRemainder_lt_mul h8R r (vSub : ℕ) (by omega) (by omega)
  have hw8 : (w : ℕ) ≡ r [MOD 8] := w.property.1
  have hwR : (w : ℕ) ≡ (vSub : ℕ) [MOD R] := w.property.2
  refine ⟨w, ?_, hw8, ?_⟩
  · simpa [R] using hwlt
  · intro l hl
    have hlR : l ∣ R := by
      dsimp [R]
      exact Finset.dvd_prod_of_mem _ hl
    have hwmod : (w : ℕ) % R = (vSub : ℕ) % R := by
      simpa [Nat.ModEq] using hwR
    have hvmod : (vSub : ℕ) % l = b l % l := by
      simpa [Nat.ModEq] using vSub.property l hl
    have h := calc
      (w : ℕ) % l = ((w : ℕ) % R) % l := by
        rw [Nat.mod_mod_of_dvd _ hlR]
      _ = ((vSub : ℕ) % R) % l := by rw [hwmod]
      _ = (vSub : ℕ) % l := by rw [Nat.mod_mod_of_dvd _ hlR]
      _ = b l % l := hvmod
    change (w : ℕ) % l = b l % l
    exact h

private theorem crt_coprime {F : Finset ℕ} (hprime : ∀ l ∈ F, l.Prime)
    (b : ℕ → ℕ) (hb0 : ∀ l ∈ F, 0 < b l) (hblt : ∀ l ∈ F, b l < l)
    {u r : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (hu8 : u ≡ r [MOD 8]) (hul : ∀ l ∈ F, u ≡ b l [MOD l]) :
    Nat.Coprime u (8 * F.prod id) := by
  have hrlt : r < 8 := by rcases hr with hr | hr | hr <;> norm_num [hr]
  have hur : u % 8 = r := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hu8
  have huOdd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hdiv : 2 ∣ u := even_iff_two_dvd.mp he
    have hmod2 : u % 2 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hdiv
    have hmod2' : (u % 8) % 2 = u % 2 := Nat.mod_mod_of_dvd u (by norm_num : 2 ∣ 8)
    rw [← hmod2', hur] at hmod2
    rcases hr with hr | hr | hr <;> simp [hr] at hmod2
  have hcop2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr huOdd
  have hcop8 : Nat.Coprime 8 u := by
    have h := (Nat.coprime_pow_left_iff (by norm_num : 0 < 3) 2 u).mpr hcop2
    simpa using h
  have hcopR : Nat.Coprime u (F.prod id) := by
    apply Nat.Coprime.prod_right
    intro l hl
    have hrem : u % l = b l := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hblt l hl)] using hul l hl
    have hnotdiv : ¬ l ∣ u := by
      intro hd
      have hzero : u % l = 0 := (Nat.dvd_iff_mod_eq_zero).mp hd
      rw [hrem] at hzero
      exact (Nat.ne_of_gt (hb0 l hl)) hzero
    exact ((hprime l hl).coprime_iff_not_dvd.mpr hnotdiv).symm
  have hcopM : Nat.Coprime (8 * F.prod id) u := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hcop8, hcopR.symm⟩
  exact hcopM.symm

private theorem crt_quotient_coprime {F : Finset ℕ} (hprime : ∀ l ∈ F, l.Prime)
    (hnot2 : ∀ l ∈ F, l ≠ 2) (b : ℕ → ℕ)
    (hb0 : ∀ l ∈ F, 0 < b l) (hbne1 : ∀ l ∈ F, b l ≠ 1)
    (hblt : ∀ l ∈ F, b l < l)
    {u r c q : ℕ}
    (hcr : (c = 2 ∧ (r = 3 ∨ r = 7)) ∨ (c = 4 ∧ r = 5))
    (hu8 : u ≡ r [MOD 8]) (hul : ∀ l ∈ F, u ≡ b l [MOD l])
    (huEq : u = c * q + 1) : Nat.Coprime q ((8 / c) * F.prod id) := by
  have hrlt : r < 8 := by rcases hcr with ⟨_, hr | hr⟩ | ⟨_, hr⟩ <;> simp [hr]
  have hur : u % 8 = r := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hu8
  have hqOdd : Odd q := by
    by_contra h
    have he : Even q := Nat.not_odd_iff_even.mp h
    obtain ⟨k, hk⟩ := he
    rcases hcr with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · rcases hr with hr3 | hr7
      · rw [hc, hk] at huEq
        rw [hr3, huEq] at hur
        omega
      · rw [hc, hk] at huEq
        rw [hr7, huEq] at hur
        omega
    · rw [hc, hk] at huEq
      rw [hr, huEq] at hur
      omega
  have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqOdd
  have hcopFactor : Nat.Coprime q (8 / c) := by
    rcases hcr with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · have hcop4 : Nat.Coprime 4 q := by
        have h := (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) 2 q).mpr hcop2
        simpa using h
      simpa using hcop4.symm
    · simpa using hcop2.symm
  have hcopR : Nat.Coprime q (F.prod id) := by
    apply Nat.Coprime.prod_right
    intro l hl
    have hrem : u % l = b l := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hblt l hl)] using hul l hl
    have hnotdiv : ¬ l ∣ q := by
      intro hlq
      have hremOne : u % l = 1 := by
        rw [huEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hlq c),
          Nat.zero_add]
        simp [Nat.mod_eq_of_lt (hprime l hl).one_lt]
      rw [hremOne] at hrem
      exact hbne1 l hl hrem.symm
    exact ((hprime l hl).coprime_iff_not_dvd.mpr hnotdiv).symm
  have hcopM : Nat.Coprime ((8 / c) * F.prod id) q := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hcopFactor.symm, hcopR.symm⟩
  exact hcopM.symm

private theorem crt_progression_data {F : Finset ℕ} (hprime : ∀ l ∈ F, l.Prime)
    (hnot2 : ∀ l ∈ F, l ≠ 2) (b : ℕ → ℕ)
    (hb0 : ∀ l ∈ F, 0 < b l) (hbne1 : ∀ l ∈ F, b l ≠ 1)
    (hblt : ∀ l ∈ F, b l < l)
    {u r c q : ℕ}
    (hcr : (c = 2 ∧ (r = 3 ∨ r = 7)) ∨ (c = 4 ∧ r = 5))
    (hu8 : u ≡ r [MOD 8]) (hul : ∀ l ∈ F, u ≡ b l [MOD l])
    (huEq : u = c * q + 1) :
    Int.gcd (u : ℤ) (8 * F.prod id : ℕ) = 1 ∧
      (c : ℤ) ∣ (u : ℤ) - 1 ∧
      Int.gcd (((u : ℤ) - 1) / c) ((8 * F.prod id / c : ℕ) : ℤ) = 1 := by
  have hcop := crt_coprime hprime b hb0 hblt (by
    rcases hcr with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hr)) hu8 hul
  have hgcd : Int.gcd (u : ℤ) (8 * F.prod id : ℕ) = 1 := by
    rw [Int.gcd_def]
    simpa only [Int.natAbs_natCast] using hcop
  have hdiv : (c : ℤ) ∣ (u : ℤ) - 1 := by
    refine ⟨q, ?_⟩
    rw [huEq]
    push_cast
    ring
  have hcastEq : (u : ℤ) - 1 = (c : ℤ) * q := by
    rw [huEq]
    push_cast
    ring
  have hcne : (c : ℤ) ≠ 0 := by
    rcases hcr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [hc]
  have hquot : ((u : ℤ) - 1) / c = q := by
    rw [hcastEq, Int.mul_ediv_cancel_left _ hcne]
  have hMdiv : (8 * F.prod id) / c = (8 / c) * F.prod id := by
    rcases hcr with ⟨hc, _⟩ | ⟨hc, _⟩
    · subst c
      calc
        (8 * F.prod id) / 2 = (2 * (4 * F.prod id)) / 2 := by congr 1 <;> ring
        _ = 4 * F.prod id := Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)
    · subst c
      calc
        (8 * F.prod id) / 4 = (4 * (2 * F.prod id)) / 4 := by congr 1 <;> ring
        _ = 2 * F.prod id := Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)
  have hcopq := crt_quotient_coprime hprime hnot2 b hb0 hbne1 hblt hcr hu8 hul huEq
  have hgcdq : Nat.gcd q ((8 * F.prod id) / c) = 1 := by
    rw [hMdiv]
    exact hcopq
  refine ⟨hgcd, hdiv, ?_⟩
  rw [Int.gcd_def]
  change Nat.gcd ((((u : ℤ) - 1) / c).natAbs) ((8 * F.prod id) / c) = 1
  rw [hquot, Int.natAbs_natCast]
  exact hgcdq

private theorem legendre_two_mod8_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod : p % 8 = 3) : legendreSym p (2 : ℤ) = -1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hpOdd : p % 2 ≠ 0 := by omega
  simp [hmod, hpOdd]

private theorem legendre_two_mod8_five {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod : p % 8 = 5) : legendreSym p (2 : ℤ) = -1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hpOdd : p % 2 ≠ 0 := by omega
  simp [hmod, hpOdd]

private theorem legendre_two_mod8_seven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod : p % 8 = 7) : legendreSym p (2 : ℤ) = 1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hpOdd : p % 2 ≠ 0 := by omega
  simp [hmod, hpOdd]

private theorem legendre_negOne_mod4_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod : p % 4 = 1) : legendreSym p (-1 : ℤ) = 1 := by
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  have hpOdd : p % 2 = 1 := by omega
  simp [hpOdd, hmod]

private theorem legendre_negOne_mod4_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod : p % 4 = 3) : legendreSym p (-1 : ℤ) = -1 := by
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  have hpOdd : p % 2 = 1 := by omega
  simp [hpOdd, hmod]

private theorem legendre_three_mod3_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod3 : p % 3 = 2) (hmod4 : p % 4 = 1 ∨ p % 4 = 3) :
    legendreSym p (3 : ℤ) = if p % 4 = 1 then -1 else 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod3z : (p : ℤ) % (3 : ℤ) = 2 := by exact_mod_cast hmod3
  have h3sym : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    change legendreSym 3 ((p : ℤ) % (3 : ℤ)) = -1
    rw [hmod3z]
    norm_num [legendreSym]
  have hqr := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by norm_num) hp2
  have hpOdd : p % 2 = 1 := by
    have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    exact Nat.odd_iff.mp ho
  have hchi : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hpOdd
  have hstep : legendreSym p (3 : ℤ) = ZMod.χ₄ p * -1 := by
    calc
      legendreSym p (3 : ℤ) = (-1 : ℤ) ^ (3 / 2 * (p / 2)) * legendreSym 3 (p : ℤ) := hqr
      _ = (-1 : ℤ) ^ (p / 2) * -1 := by rw [h3sym]; norm_num
      _ = ZMod.χ₄ p * -1 := by rw [← hchi]
  rcases hmod4 with h1 | h3
  · rw [hstep, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hpOdd, h1]
  · rw [hstep, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hpOdd, h3]

private theorem mod4_of_mod8 {p r : ℕ} (h : p % 8 = r) : p % 4 = r % 4 := by
  have hm := Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8)
  rw [h] at hm
  exact hm.symm

private theorem legendre_mul_natCast {p : ℕ} [Fact p.Prime] (e : ℤ) (d : ℕ) :
    legendreSym p (e * (d : ℤ)) = legendreSym p e * legendreSym p (d : ℤ) :=
  legendreSym.mul p e (d : ℤ)

private theorem legendre_natCast_mul {p : ℕ} [Fact p.Prime] (m n : ℕ) :
    legendreSym p ((m * n : ℕ) : ℤ) = legendreSym p (m : ℤ) * legendreSym p (n : ℤ) := by
  rw [Nat.cast_mul]
  exact legendreSym.mul p (m : ℤ) (n : ℤ)

private theorem legendre_squarefree_prod {p d : ℕ} [Fact p.Prime] (hd : Squarefree d) :
    legendreSym p (d : ℤ) = ∏ l ∈ d.primeFactors, legendreSym p (l : ℤ) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [Nat.cast_prod]
  change (legendreSym.hom p) (∏ l ∈ d.primeFactors, (l : ℤ)) = _
  rw [map_prod]
  simp [legendreSym.hom]

private def legendreAtNatPrime (l : ℕ) (hl : l.Prime) (a : ℤ) : ℤ :=
  @legendreSym l ⟨hl⟩ a

private noncomputable def quadraticResidueFactor (d l : ℕ) : ℤ :=
  if hmem : l ∈ d.primeFactors then
    if l = 2 then -1 else
      (if l % 4 = 3 then -1 else 1) *
        legendreAtNatPrime l (Nat.prime_of_mem_primeFactors (n := d) hmem)
          (if l = 3 then 2 else 4)
  else 1

private theorem finset_prod_sign {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, f a = 1 ∨ f a = -1) : s.prod f = 1 ∨ s.prod f = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hfa := hf a (by simp)
      have hfs := ih (by intro x hx; exact hf x (by simp [hx]))
      rcases hfa with hfa | hfa <;> rcases hfs with hfs | hfs <;> simp [hfa, hfs]

private theorem choose_high_residue {d j : ℕ} [Fact j.Prime] (hd : Squarefree d)
    (hj5 : 5 ≤ j) (hjd : j ∣ d) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ v : ℕ, 0 < v ∧ v < j ∧ v ≠ 1 ∧
      (e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
          (if j % 4 = 3 then -1 else 1) = 1 ∨
        e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
          (if j % 4 = 3 then -1 else 1) = -1) ∧
      legendreSym j (v : ℤ) =
        -(e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
          (if j % 4 = 3 then -1 else 1)) := by
  have hj : j.Prime := Fact.out
  have hjD : j ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hj, hjd, hd.ne_zero⟩
  have hterm : ∀ l ∈ d.primeFactors.erase j,
      quadraticResidueFactor d l = 1 ∨ quadraticResidueFactor d l = -1 := by
    intro l hl
    have hlD : l ∈ d.primeFactors := (Finset.mem_erase.mp hl).2
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors (n := d) hlD
    by_cases hl2 : l = 2
    · subst l
      simp [quadraticResidueFactor, hlD]
    · by_cases hl3 : l = 3
      · subst l
        letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hfac : quadraticResidueFactor d 3 = 1 := by
          simp [quadraticResidueFactor, hlD, legendreAtNatPrime,
            legendreSym_three_two]
        exact Or.inl hfac
      · have hlge2 : 2 ≤ l := hlp.two_le
        have hlne4 : l ≠ 4 := by
          intro h
          subst l
          norm_num at hlp
        have hl5 : 5 ≤ l := by omega
        letI : Fact l.Prime := ⟨hlp⟩
        have hfour := legendreSym_four_eq_one hl5
        by_cases hl4 : l % 4 = 3
        · simp [quadraticResidueFactor, hlD, hl2, hl3, hl4,
            legendreAtNatPrime, hfour]
        · simp [quadraticResidueFactor, hlD, hl2, hl3, hl4,
            legendreAtNatPrime, hfour]
  have hprod : (d.primeFactors.erase j).prod (quadraticResidueFactor d) = 1 ∨
      (d.primeFactors.erase j).prod (quadraticResidueFactor d) = -1 :=
    finset_prod_sign _ _ hterm
  have hqrj : (if j % 4 = 3 then (-1 : ℤ) else 1) = 1 ∨
      (if j % 4 = 3 then (-1 : ℤ) else 1) = -1 := by
    by_cases h : j % 4 = 3 <;> simp [h]
  let A : ℤ := e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
    (if j % 4 = 3 then -1 else 1)
  have hA : A = 1 ∨ A = -1 := by
    unfold A
    rcases he with he | he
    · rw [he]
      rcases hprod with hp | hp <;> rcases hqrj with hq | hq
      all_goals rw [hp, hq] <;> norm_num
    · rw [he]
      rcases hprod with hp | hp <;> rcases hqrj with hq | hq
      all_goals rw [hp, hq] <;> norm_num
  have htarget : -A = 1 ∨ -A = -1 := by
    rcases hA with h | h <;> rw [h] <;> norm_num
  obtain ⟨v, hvpos, hvlt, hvne, hvchar⟩ :=
    exists_residue_for_symbol (j := j) hj5 (-A) htarget
  refine ⟨v, hvpos, hvlt, hvne, hA, ?_⟩
  simpa [A] using hvchar

private theorem legendre_modEq {q : ℕ} [Fact q.Prime] {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : legendreSym q a = legendreSym q b := by
  have hmod : a % q = b % q := by simpa [Int.ModEq] using h
  rw [legendreSym.mod q a, legendreSym.mod q b, hmod]

private theorem int_modEq_of_modulus_dvd {a b M m : ℤ}
    (h : a ≡ b [ZMOD M]) (hm : m ∣ M) : a ≡ b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (hm.trans h.dvd)

private theorem legendre_qr_mod4_three {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (hp2 : p ≠ 2) (hl2 : l ≠ 2) (hp4 : p % 4 = 3)
    {b : ℤ} (hmod : (p : ℤ) ≡ b [ZMOD l]) :
    legendreSym p (l : ℤ) =
      (if l % 4 = 3 then -1 else 1) * legendreSym l b := by
  have hl4 : l % 4 = 1 ∨ l % 4 = 3 := by
    have hlo : l % 2 = 1 := by
      have ho := (Fact.out : l.Prime).odd_of_ne_two hl2
      exact Nat.odd_iff.mp ho
    omega
  have hchar : legendreSym l (p : ℤ) = legendreSym l b := legendre_modEq hmod
  rcases hl4 with h1 | h3
  · have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := l) (q := p) h1 hp2
    rw [hchar] at hqr
    simpa [h1] using hqr
  · have hqr := legendreSym.quadratic_reciprocity_three_mod_four
      (p := l) (q := p) h3 hp4
    rw [hchar] at hqr
    simpa [h3] using hqr

private theorem high_part_legendre {p d j : ℕ} [Fact p.Prime] [Fact j.Prime]
    (hp2 : p ≠ 2) (hp8 : p % 8 = 3) (hd : Squarefree d) (hj5 : 5 ≤ j)
    (hjd : j ∣ d) {e : ℤ} (he : e = 1 ∨ e = -1) (b : ℕ → ℕ) (v : ℕ)
    (hbOther : ∀ l ∈ d.primeFactors.erase j, b l = if l = 3 then 2 else 4)
    (hmodOther : ∀ l ∈ d.primeFactors.erase j, l ≠ 2 →
      (p : ℤ) ≡ (b l : ℤ) [ZMOD l])
    (hmodj : (p : ℤ) ≡ (v : ℤ) [ZMOD j])
    (hA : e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
      (if j % 4 = 3 then -1 else 1) = 1 ∨
      e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
        (if j % 4 = 3 then -1 else 1) = -1)
    (hv : legendreSym j (v : ℤ) =
      -(e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
        (if j % 4 = 3 then -1 else 1))) :
    legendreSym p (e * (d : ℤ)) = -1 := by
  have hj : j.Prime := Fact.out
  have hjD : j ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hj, hjd, hd.ne_zero⟩
  have hp4 : p % 4 = 3 := by simpa [mod4_of_mod8 hp8]
  have hechar : legendreSym p e = e := by
    rcases he with he | he
    · rw [he]
      simp
    · rw [he, legendre_negOne_mod4_three hp2 hp4]
  have hprodChar :
      (d.primeFactors.erase j).prod (fun l => legendreSym p (l : ℤ)) =
        (d.primeFactors.erase j).prod (quadraticResidueFactor d) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hlD : l ∈ d.primeFactors := (Finset.mem_erase.mp hl).2
    have hlPrime : l.Prime := Nat.prime_of_mem_primeFactors (n := d) hlD
    by_cases hl2 : l = 2
    · subst l
      have htwo := legendre_two_mod8_three hp2 hp8
      have hfactor : quadraticResidueFactor d 2 = -1 := by
        simp [quadraticResidueFactor, hlD]
      change legendreSym p (2 : ℤ) = quadraticResidueFactor d 2
      rw [htwo, hfactor]
    · letI : Fact l.Prime := ⟨hlPrime⟩
      have hqr := legendre_qr_mod4_three hp2 hl2 hp4 (hmodOther l hl hl2)
      rw [hbOther l hl] at hqr
      have hfactor : quadraticResidueFactor d l =
          (if l % 4 = 3 then -1 else 1) *
            legendreSym l ((if l = 3 then 2 else 4 : ℕ) : ℤ) := by
        simp [quadraticResidueFactor, hlD, hl2, legendreAtNatPrime]
      rw [hfactor]
      exact hqr
  have hDprod := legendre_squarefree_prod (p := p) hd
  have hjNot : j ∉ d.primeFactors.erase j := by simp
  have hsplit :
      (∏ l ∈ d.primeFactors, legendreSym p (l : ℤ)) =
        legendreSym p (j : ℤ) *
          (d.primeFactors.erase j).prod (fun l => legendreSym p (l : ℤ)) := by
    calc
      (∏ l ∈ d.primeFactors, legendreSym p (l : ℤ)) =
          (∏ l ∈ insert j (d.primeFactors.erase j), legendreSym p (l : ℤ)) := by
        congr 1
        exact (Finset.insert_erase hjD).symm
      _ = legendreSym p (j : ℤ) *
          (d.primeFactors.erase j).prod (fun l => legendreSym p (l : ℤ)) := by
        rw [Finset.prod_insert hjNot]
  have hdchar : legendreSym p (d : ℤ) =
      legendreSym p (j : ℤ) *
        (d.primeFactors.erase j).prod (fun l => legendreSym p (l : ℤ)) := by
    rw [hDprod, hsplit]
  have hjqr := legendre_qr_mod4_three hp2 (by omega : j ≠ 2) hp4 hmodj
  let E : ℤ := e * ((d.primeFactors.erase j).prod (quadraticResidueFactor d)) *
    (if j % 4 = 3 then -1 else 1)
  calc
    legendreSym p (e * (d : ℤ)) = legendreSym p e * legendreSym p (d : ℤ) :=
      legendreSym.mul p e (d : ℤ)
    _ = e * (legendreSym p (j : ℤ) *
        (d.primeFactors.erase j).prod (fun l => legendreSym p (l : ℤ)) ) := by rw [hechar, hdchar]
    _ = e * ((if j % 4 = 3 then -1 else 1) * legendreSym j (v : ℤ) *
        (d.primeFactors.erase j).prod (quadraticResidueFactor d)) := by
      rw [hjqr, hprodChar]
    _ = -1 := by
      have halg : e * ((if j % 4 = 3 then -1 else 1) * (-E) *
          (d.primeFactors.erase j).prod (quadraticResidueFactor d)) = E * (-E) := by
        dsimp [E]
        ring
      rw [hv, halg]
      have hE : E = 1 ∨ E = -1 := by simpa [E] using hA
      rcases hE with h | h <;> rw [h] <;> norm_num

private theorem legendre_small_signed_part {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hmod3 : p % 3 = 2) {e : ℤ} {d : ℕ}
    (hcase :
      (e = -1 ∧ d = 1 ∧ p % 8 = 3) ∨
      (e = 1 ∧ d = 2 ∧ p % 8 = 3) ∨
      (e = -1 ∧ d = 2 ∧ p % 8 = 7) ∨
      (e = 1 ∧ d = 3 ∧ p % 8 = 5) ∨
      (e = -1 ∧ d = 3 ∧ p % 8 = 5) ∨
      (e = 1 ∧ d = 6 ∧ p % 8 = 3) ∨
      (e = -1 ∧ d = 6 ∧ p % 8 = 7)) :
    legendreSym p (e * (d : ℤ)) = -1 := by
  rcases hcase with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rcases h1 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 3 := by simpa [mod4_of_mod8 hr]
    simpa using legendre_negOne_mod4_three hp2 hp4
  · rcases h2 with ⟨rfl, rfl, hr⟩
    exact legendre_two_mod8_three hp2 hr
  · rcases h3 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 3 := by simpa [mod4_of_mod8 hr]
    rw [legendre_mul_natCast (-1 : ℤ) 2]
    change legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) = -1
    rw [legendre_negOne_mod4_three hp2 hp4, legendre_two_mod8_seven hp2 hr]
    norm_num
  · rcases h4 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 1 := by simpa [mod4_of_mod8 hr]
    rw [legendre_mul_natCast (1 : ℤ) 3]
    change legendreSym p (1 : ℤ) * legendreSym p (3 : ℤ) = -1
    simp only [legendreSym.at_one, one_mul]
    simpa [hp4] using legendre_three_mod3_two hp2 hmod3 (Or.inl hp4)
  · rcases h5 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 1 := by simpa [mod4_of_mod8 hr]
    rw [legendre_mul_natCast (-1 : ℤ) 3, legendre_negOne_mod4_one hp2 hp4]
    simp only [one_mul]
    simpa [hp4] using legendre_three_mod3_two hp2 hmod3 (Or.inl hp4)
  · rcases h6 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 3 := by simpa [mod4_of_mod8 hr]
    rw [legendre_mul_natCast (1 : ℤ) 6]
    change legendreSym p (1 : ℤ) * legendreSym p (6 : ℤ) = -1
    simp only [legendreSym.at_one]
    have h6 : legendreSym p (6 : ℤ) = legendreSym p (2 : ℤ) * legendreSym p (3 : ℤ) := by
      simpa using legendreSym.mul p (2 : ℤ) (3 : ℤ)
    rw [h6]
    rw [legendre_two_mod8_three hp2 hr]
    rw [legendre_three_mod3_two hp2 hmod3 (Or.inr hp4)]
    simp [hp4]
  · rcases h7 with ⟨rfl, rfl, hr⟩
    have hp4 : p % 4 = 3 := by simpa [mod4_of_mod8 hr]
    rw [legendre_mul_natCast (-1 : ℤ) 6]
    change legendreSym p (-1 : ℤ) * legendreSym p (6 : ℤ) = -1
    have h6 : legendreSym p (6 : ℤ) = legendreSym p (2 : ℤ) * legendreSym p (3 : ℤ) := by
      simpa using legendreSym.mul p (2 : ℤ) (3 : ℤ)
    rw [h6, legendre_negOne_mod4_three hp2 hp4]
    rw [legendre_two_mod8_seven hp2 hr]
    rw [legendre_three_mod3_two hp2 hmod3 (Or.inr hp4)]
    simp [hp4]


structure QuadraticProgression (a : ℤ) where
  M : ℕ
  c : ℕ
  u : ℤ
  u_pos : 0 < u
  u_lt_M : u < M
  hM0 : 0 < M
  hM8 : 8 ∣ M
  hc : c = 2 ∨ c = 4
  hu : Int.gcd u (M : ℤ) = 1
  hcu : (c : ℤ) ∣ u - 1
  hcu' : Int.gcd ((u - 1) / c) ((M / c : ℕ) : ℤ) = 1
  primes : ∀ p : ℕ, (hp : p.Prime) → (p : ℤ) ≡ u [ZMOD M] →
    ¬ (p : ℤ) ∣ a ∧ @legendreSym p ⟨hp⟩ a = -1


private noncomputable def low_progression {a : ℤ} {t d : ℕ}
    (hpart : a = Int.sign a * ((t : ℤ) ^ 2 * d)) (hd : Squarefree d)
    (e : ℤ) (he : e = Int.sign a ∧ (e = 1 ∨ e = -1))
    (hnot : ¬ (e = 1 ∧ d = 1)) (hdSmall : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6)
    (haNat0 : a.natAbs ≠ 0) : QuadraticProgression a := by
  classical
  let F := progressionFactors a
  let M : ℕ := 8 * F.prod id
  have hFprime : ∀ l ∈ F, l.Prime := progressionFactors_prime a
  have hFnot2 : ∀ l ∈ F, l ≠ 2 := progressionFactors_ne_two a
  have hRpos : 0 < F.prod id := by
    apply Finset.prod_pos
    intro l hl
    exact (hFprime l hl).pos
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hM8 : 8 ∣ M := by dsimp [M]; exact ⟨F.prod id, rfl⟩
  let choices := exists_low_choice he.2 hdSmall hnot
  let r := Classical.choose choices
  have cExists : ∃ c : ℕ,
      ((c = 2 ∧ (r = 3 ∨ r = 7)) ∨ (c = 4 ∧ r = 5)) ∧
        ((e = -1 ∧ d = 1 ∧ r = 3) ∨
          (e = 1 ∧ d = 2 ∧ r = 3) ∨
          (e = -1 ∧ d = 2 ∧ r = 7) ∨
          (e = 1 ∧ d = 3 ∧ r = 5) ∨
          (e = -1 ∧ d = 3 ∧ r = 5) ∨
          (e = 1 ∧ d = 6 ∧ r = 3) ∨
          (e = -1 ∧ d = 6 ∧ r = 7)) := Classical.choose_spec choices
  let c := Classical.choose cExists
  have hchoice := Classical.choose_spec cExists
  rcases hchoice with ⟨hcr, hsmall⟩
  let b := defaultResidue
  have hrlt : r < 8 := by
    rcases hcr with ⟨_, hr | hr⟩ | ⟨_, hr⟩ <;> omega
  let crt := crt_mod8 hFprime hFnot2 r hrlt b
    (by simpa [F, b] using defaultResidue_lt a)
  let u := Classical.choose crt
  have hcrt := Classical.choose_spec crt
  rcases hcrt with ⟨hult, hu8, hul⟩
  let q := (u - 1) / c
  have huEq : u = c * q + 1 := nat_predecessor_eq hcr hu8 rfl
  obtain ⟨hgcd, hcu, hcu'⟩ := crt_progression_data hFprime hFnot2 b
    (defaultResidue_pos a) (defaultResidue_ne_one a) (defaultResidue_lt a)
    hcr hu8 hul huEq
  have hc : c = 2 ∨ c = 4 := by
    rcases hcr with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact Or.inl hc
    · exact Or.inr hc
  refine {
    M := M
    c := c
    u := (u : ℤ)
    u_pos := by exact_mod_cast (show 0 < u by omega)
    u_lt_M := by exact_mod_cast hult
    hM0 := hMpos
    hM8 := hM8
    hc := hc
    hu := hgcd
    hcu := hcu
    hcu' := hcu'
    primes := ?_
  }
  intro p hp hclass
  letI : Fact p.Prime := ⟨hp⟩
  have hnotdiv : ¬ (p : ℤ) ∣ a := by
    exact prime_in_class_not_dvd haNat0 hgcd hclass hp
  have h8Int : (8 : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hM8
  have hp8I := int_modEq_of_modulus_dvd hclass h8Int
  have hu8I : (u : ℤ) ≡ (r : ℤ) [ZMOD 8] := by exact_mod_cast hu8
  have hp8I := hp8I.trans hu8I
  have hp8Eq : (p : ℤ) % 8 = (r : ℤ) % 8 := by simpa [Int.ModEq] using hp8I
  have hp8 : p % 8 = r := by
    have hp8mod : p % 8 = r % 8 := by exact_mod_cast hp8Eq
    simpa [Nat.mod_eq_of_lt hrlt] using hp8mod
  have h3F : 3 ∈ F := by simp [F, progressionFactors]
  have h3R : 3 ∣ F.prod id := Finset.dvd_prod_of_mem _ h3F
  have h3M : 3 ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_right h3R 8
  have h3Int : (3 : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr h3M
  have hp3I := int_modEq_of_modulus_dvd hclass h3Int
  have hu3Nat : u % 3 = 2 := by
    change (Classical.choose crt) % 3 = 2
    simpa [Nat.ModEq, b, defaultResidue] using hul 3 h3F
  have hu3Eq : (u : ℤ) % 3 = (2 : ℤ) % 3 := by exact_mod_cast hu3Nat
  have hu3I : (u : ℤ) ≡ (2 : ℤ) [ZMOD 3] := by simpa [Int.ModEq] using hu3Eq
  have hp3I := hp3I.trans hu3I
  have hp3Eq : (p : ℤ) % 3 = (2 : ℤ) % 3 := by simpa [Int.ModEq] using hp3I
  have hp3 : p % 3 = 2 := by exact_mod_cast hp3Eq
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    rcases hcr with ⟨_, hr | hr⟩ | ⟨_, hr⟩ <;> omega
  have hsmallP := hsmall
  rw [← hp8] at hsmallP
  have hsmallSym : legendreSym p (e * (d : ℤ)) = -1 :=
    legendre_small_signed_part (e := e) (d := d) hp2 hp3 hsmallP
  have hsym := legendre_square_factor hpart hnotdiv (by simpa [he.1] using hsmallSym)
  exact ⟨hnotdiv, hsym⟩

private noncomputable def high_progression {a : ℤ} {t d j : ℕ}
    (hpart : a = Int.sign a * ((t : ℤ) ^ 2 * d)) (hnat : a.natAbs = t ^ 2 * d)
    (hd : Squarefree d) (e : ℤ) (he : e = Int.sign a ∧ (e = 1 ∨ e = -1))
    (jPrime : j.Prime) (hj5 : 5 ≤ j) (hjd : j ∣ d)
    (haNat0 : a.natAbs ≠ 0) : QuadraticProgression a := by
  classical
  letI : Fact j.Prime := ⟨jPrime⟩
  have hdvdA : d ∣ a.natAbs := by
    refine ⟨t ^ 2, ?_⟩
    calc
      a.natAbs = t ^ 2 * d := hnat
      _ = d * t ^ 2 := Nat.mul_comm _ _
  have hjA : j ∣ a.natAbs := dvd_trans hjd hdvdA
  have hjFactor : j ∈ a.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨jPrime, hjA, haNat0⟩
  let F := progressionFactors a
  let M : ℕ := 8 * F.prod id
  have hFprime : ∀ l ∈ F, l.Prime := progressionFactors_prime a
  have hFnot2 : ∀ l ∈ F, l ≠ 2 := progressionFactors_ne_two a
  have hRpos : 0 < F.prod id := by
    apply Finset.prod_pos
    intro l hl
    exact (hFprime l hl).pos
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hM8 : 8 ∣ M := by dsimp [M]; exact ⟨F.prod id, rfl⟩
  have hjF : j ∈ F := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_erase.mpr ⟨by omega, hjFactor⟩
  let highChoice := choose_high_residue (d := d) (j := j) hd hj5 hjd he.2
  let v := Classical.choose highChoice
  have hvData := Classical.choose_spec highChoice
  rcases hvData with ⟨hvpos, hvlt, hvne, hA, hvchar⟩
  let b : ℕ → ℕ := fun l => if l = j then v else defaultResidue l
  have hbpos : ∀ l ∈ F, 0 < b l := by
    intro l hl
    by_cases hlj : l = j
    · simpa [b, v, hlj] using hvpos
    · simp [b, hlj, defaultResidue_pos a l hl]
  have hbne1 : ∀ l ∈ F, b l ≠ 1 := by
    intro l hl
    by_cases hlj : l = j
    · simpa [b, v, hlj] using hvne
    · simp [b, hlj, defaultResidue_ne_one a l hl]
  have hblt : ∀ l ∈ F, b l < l := by
    intro l hl
    by_cases hlj : l = j
    · simpa [b, v, hlj] using hvlt
    · simpa [b, hlj] using defaultResidue_lt a l hl
  have hcr : (2 = 2 ∧ (3 = 3 ∨ 3 = 7)) ∨ (2 = 4 ∧ 3 = 5) := by simp
  let crt := crt_mod8 hFprime hFnot2 3 (by norm_num) b hblt
  let u := Classical.choose crt
  have hcrt := Classical.choose_spec crt
  rcases hcrt with ⟨hult, hu8, hul⟩
  let c : ℕ := 2
  let r : ℕ := 3
  let q : ℕ := (u - 1) / c
  have huEq : u = c * q + 1 := nat_predecessor_eq hcr hu8 rfl
  obtain ⟨hgcd, hcu, hcu'⟩ := crt_progression_data hFprime hFnot2 b
    hbpos hbne1 hblt hcr hu8 hul huEq
  have hc : c = 2 ∨ c = 4 := Or.inl rfl
  refine {
    M := M
    c := c
    u := (u : ℤ)
    u_pos := by exact_mod_cast (show 0 < u by omega)
    u_lt_M := by exact_mod_cast hult
    hM0 := hMpos
    hM8 := hM8
    hc := hc
    hu := hgcd
    hcu := hcu
    hcu' := hcu'
    primes := ?_
  }
  intro p hp hclass
  letI : Fact p.Prime := ⟨hp⟩
  have hnotdiv : ¬ (p : ℤ) ∣ a := by
    exact prime_in_class_not_dvd haNat0 hgcd hclass hp
  have h8Int : (8 : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hM8
  have hp8I := int_modEq_of_modulus_dvd hclass h8Int
  have hu8I : (u : ℤ) ≡ (3 : ℤ) [ZMOD 8] := by exact_mod_cast hu8
  have hp8I := hp8I.trans hu8I
  have hp8Eq : (p : ℤ) % 8 = (3 : ℤ) % 8 := by simpa [Int.ModEq] using hp8I
  have hp8 : p % 8 = 3 := by exact_mod_cast hp8Eq
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num at hp8
  have hmodOther : ∀ l ∈ d.primeFactors.erase j, l ≠ 2 →
      (p : ℤ) ≡ (b l : ℤ) [ZMOD l] := by
    intro l hl hl2
    have hlD : l ∈ d.primeFactors := (Finset.mem_erase.mp hl).2
    have hlA : l ∈ a.natAbs.primeFactors :=
      Nat.primeFactors_mono (by
        refine ⟨t ^ 2, ?_⟩
        calc a.natAbs = t ^ 2 * d := hnat
        _ = d * t ^ 2 := Nat.mul_comm _ _) haNat0 hlD
    have hlF : l ∈ F := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨hl2, hlA⟩
    have hlR : l ∣ F.prod id := Finset.dvd_prod_of_mem _ hlF
    have hlM : l ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_right hlR 8
    have hlMInt : (l : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hlM
    have hpU := int_modEq_of_modulus_dvd hclass hlMInt
    have huLNat := hul l hlF
    have huLInt : (u : ℤ) ≡ (b l : ℤ) [ZMOD l] := by exact_mod_cast huLNat
    exact hpU.trans huLInt
  have hmodj : (p : ℤ) ≡ (v : ℤ) [ZMOD j] := by
    have hjR : j ∣ F.prod id := Finset.dvd_prod_of_mem _ hjF
    have hjM : j ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_right hjR 8
    have hjMInt : (j : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hjM
    have hpU := int_modEq_of_modulus_dvd hclass hjMInt
    have huJNat : u ≡ v [MOD j] := by
      simpa [b, hjF] using hul j hjF
    have huJInt : (u : ℤ) ≡ (v : ℤ) [ZMOD j] := by exact_mod_cast huJNat
    exact hpU.trans huJInt
  have hsymPart := high_part_legendre hp2 hp8 hd hj5 hjd he.2 b v
    (by intro l hl; simp [b, defaultResidue, (Finset.mem_erase.mp hl).1])
    hmodOther hmodj hA hvchar
  have hsym := legendre_square_factor hpart hnotdiv (by simpa [he.1] using hsymPart)
  exact ⟨hnotdiv, hsym⟩

noncomputable def quadratic_progression (a : ℤ) (ha : a ≠ -1)
    (ha' : ¬ IsSquare a) : QuadraticProgression a := by
  let squarefreeData := signed_squarefree_part a
  let t := Classical.choose squarefreeData
  have dExists : ∃ d : ℕ,
      a = Int.sign a * ((t : ℤ) ^ 2 * d) ∧ a.natAbs = t ^ 2 * d ∧ Squarefree d :=
    Classical.choose_spec squarefreeData
  let d := Classical.choose dExists
  have hdata := Classical.choose_spec dExists
  rcases hdata with ⟨hpart, hnat, hd⟩
  let e := Int.sign a
  have he : e = 1 ∨ e = -1 := by
    simpa [e] using sign_eq_one_or_neg_one_of_not_square ha'
  have heData : e = Int.sign a ∧ (e = 1 ∨ e = -1) := ⟨rfl, he⟩
  have hnot : ¬ (e = 1 ∧ d = 1) := by
    rintro ⟨heq, hd1⟩
    apply ha'
    exact square_of_positive_sign_part_one (by simpa [e] using heq) hpart hd1
  have haNat0 := natAbs_ne_zero_of_admissible a ha ha'
  have hcases := squarefree_part_cases hd
  by_cases hlarge : ∃ j : ℕ, j.Prime ∧ 5 ≤ j ∧ j ∣ d
  · let j := Classical.choose hlarge
    have hjData := Classical.choose_spec hlarge
    have hj : j.Prime := hjData.1
    have hj5 : 5 ≤ j := hjData.2.1
    have hjd : j ∣ d := hjData.2.2
    letI : Fact j.Prime := ⟨hj⟩
    exact high_progression hpart hnat hd e heData hj hj5 hjd haNat0
  · have hdSmall : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
      rcases hcases with h1 | h2 | h3 | h6 | hh
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h6))
      · exact (hlarge hh).elim
    exact low_progression hpart hd e heData hnot hdSmall haNat0


end ArtinPrimitiveRoots
