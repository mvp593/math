/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMarkCorrespondence
import IntegerFactoring.CandidateTargetRoots

namespace IntegerFactoring

open Polynomial

private theorem multiplyByDegrees_coeff (cs : List Int) (k j : Nat) :
    (multiplyByDegrees k cs)[j]?.getD 0 = Int.ofNat (k + j) * cs[j]?.getD 0 := by
  induction cs generalizing k j with
  | nil => simp [multiplyByDegrees]
  | cons a cs ih =>
    cases j with
    | zero => simp [multiplyByDegrees]
    | succ j =>
      simpa only [multiplyByDegrees, List.getElem?_cons_succ,
        show k + 1 + j = k + (j + 1) by omega] using ih (k + 1) j

private theorem polynomialOfCoefficients_derivative (cs : List Int) :
    polynomialOfCoefficients (derivativeCoefficients cs) = (polynomialOfCoefficients cs).derivative := by
  cases cs with
  | nil => simp [derivativeCoefficients, polynomialOfCoefficients]
  | cons a cs =>
    ext j
    simp only [coeff_derivative, polynomialOfCoefficients_coeff, derivativeCoefficients,
      List.getElem?_cons_succ, multiplyByDegrees_coeff]
    rw [Nat.add_comm 1 j, mul_comm]
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]

private theorem polynomialValue_cast_target (cs : List Int) (m q : Nat) :
    (polynomialValue (Int.ofNat m) cs : ZMod q) =
      ((polynomialOfCoefficients cs).map (Int.castRingHom (ZMod q))).eval (m : ZMod q) := by
  have hm : (Int.castRingHom (ZMod q)) (Int.ofNat m) = (m : ZMod q) := by simp
  rw [← hm, Polynomial.eval_map_apply, polynomialOfCoefficients_eval, Int.coe_castRingHom]

private theorem not_dvd_target_quotient {n m q : Nat} {cs : List Int}
    (hdiv : Int.ofNat n ∣ polynomialValue (Int.ofNat m) cs)
    (hne : ((polynomialOfCoefficients cs).map (Int.castRingHom (ZMod q))).eval (m : ZMod q) ≠ 0) :
    ¬ q ∣ (polynomialValue (Int.ofNat m) cs / Int.ofNat n).natAbs := by
  intro h
  have hquot : Int.ofNat q ∣ polynomialValue (Int.ofNat m) cs / Int.ofNat n :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
  apply hne
  rw [← polynomialValue_cast_target, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hquot.trans ⟨Int.ofNat n, (Int.ediv_mul_cancel hdiv).symm⟩

theorem factoringCandidateFields_target_roots {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hd : 3 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hfields : factoringCandidateFields n target p = some fields) :
    let roots := candidateLocalRoots (factoringDegree (factoringLog n)) target (factoringRootBase n)
    let f := (polynomialOfCoefficients fields.1).map (Int.castRingHom (ZMod target))
    let g := (polynomialOfCoefficients fields.2).map (Int.castRingHom (ZMod target))
    (∀ x : ZMod target, f.eval x = 0 ↔ ∃ r ∈ roots, x = (r : ZMod target)) ∧
      f.eval (factoringRootBase n : ZMod target) ≠ 0 ∧
      (∀ r ∈ roots, f.derivative.eval (r : ZMod target) ≠ 0) ∧
      ∀ x : ZMod target, g.eval x ≠ 0 := by
  have hb : 0 < factoringLog n := by simp [factoringLog]
  have htwo : 2 ≤ factoringDegree (factoringLog n) := by omega
  have hprime := (mem_factoringTargetPrimes.mp htarget).1
  have hlead := factoringLeadingCoefficient_target_coprime hd htarget
  have hunit : (factoringLeadingCoefficient n : ZMod target) ≠ 0 := fun hz =>
    (hprime.coprime_iff_not_dvd.mp hlead) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hcoq := (factoringTarget_coprime_primorial hb htarget).symm
  have hP := factoringPrimorial_even htwo
  have hhalf := factoringPrimorial_half_pos htwo
  have hodd := Nat.coprime_two_left.mpr (factoringPrimorial_half_odd htwo)
  obtain ⟨_, hsP, hsT⟩ := factoringCandidateSlots_bounds n target
  unfold factoringCandidateFields at hfields
  obtain ⟨hroots, hleft, hsimple⟩ := constructCandidatePolynomials_left_targetRoots hd
    (factoringTarget_degree_lt hb htarget) hhalf hprime hP hodd hcoq hsP hsT hunit hfields
  exact ⟨hroots, hleft, hsimple, constructCandidatePolynomials_right_noTargetRoot hd hhalf hprime
    hP hodd hcoq hsP hsT hunit hfields⟩

/-- Both common-base norms are nonzero modulo the selected target, so
removing the shared cofactor cannot introduce that prime into the sieve modulus. -/
theorem factoringCandidateFields_target_mem_factorBase {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    target ∈ candidateFactorBase n (candidateSieveModulus n fields) := by
  obtain ⟨hcrt, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn hlarge htarget hout
  obtain ⟨hprime, hlower, hupper⟩ := mem_factoringTargetPrimes.mp htarget
  have hd : 3 ≤ factoringDegree (factoringLog n) := by omega
  have hlead := factoringLeadingCoefficient_target_coprime hd htarget
  have hroot := factoringCandidateFields_root hn hcrt hfields
  obtain ⟨_, hleft, _, hright⟩ := factoringCandidateFields_target_roots hd htarget hfields
  have hsieve : ¬ target ∣ candidateSieveModulus n fields := fun h =>
    (hprime.dvd_mul.mp h).elim
      (not_dvd_target_quotient hroot.1 hleft) (not_dvd_target_quotient hroot.2 (hright _))
  have hnco : target.Coprime n := (Nat.coprime_mul_iff_left.mp hcrt).2
  have hbeta : 0 < factoringTargetBits (factoringLog n) := by
    unfold factoringTargetBits factoringHeight
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by simp [factoringLog]))
  have hpow : factoringTargetBound (factoringLog n) =
      2 ^ (factoringTargetBits (factoringLog n) - 1) * 2 := by
    simpa only [factoringTargetBound, Nat.pow_succ] using
      congrArg (fun k : Nat => (2 : Nat) ^ k)
        (show factoringTargetBits (factoringLog n) = factoringTargetBits (factoringLog n) - 1 + 1
          by omega)
  have hsquare : factoringTargetBound (factoringLog n) < target ^ 2 := by
    rw [hpow, pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hlower (by decide : 0 < 2)).trans_le
      (Nat.mul_le_mul_left _ hprime.two_le)
  exact mem_candidateFactorBase.mpr
    ⟨⟨hupper, hprime⟩, hsquare, hsieve, Nat.coprime_mul_iff_right.mpr ⟨hlead, hnco⟩⟩

/-- Every field pair returned by the guarded constructor passes both
target tests of the executable relation-marking stage. -/
theorem factoringCandidateFields_target_gate {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    let bases := candidateFactorBase n (candidateSieveModulus n fields)
    target ∈ bases ∧ ((cleanIncidenceKeys fields bases).filter (fun key => key.1 == target)).length =
      factoringDegree (factoringLog n) := by
  let bases := candidateFactorBase n (candidateSieveModulus n fields)
  have hb : 0 < factoringLog n := by simp [factoringLog]
  have hd : 3 ≤ factoringDegree (factoringLog n) := by omega
  let : Fact target.Prime := ⟨(mem_factoringTargetPrimes.mp htarget).1⟩
  obtain ⟨_, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn hlarge htarget hout
  obtain ⟨hroot, _, hsimple, hright⟩ := factoringCandidateFields_target_roots hd htarget hfields
  obtain ⟨hlen, hnodup, hrange⟩ :=
    candidateLocalRoots_spec (factoringTarget_degree_lt hb htarget) (factoringRootBase n)
  have hbase : target ∈ bases := factoringCandidateFields_target_mem_factorBase hn hlarge htarget hout
  refine ⟨hbase, ?_⟩
  rw [← hlen]
  apply cleanIncidenceKeys_target_length (candidateFactorBase_nodup ..) hnodup
  intro r
  have hmod (cs : List Int) :
      polynomialValue (Int.ofNat r) cs % Int.ofNat target = 0 ↔
        ((polynomialOfCoefficients cs).map (Int.castRingHom (ZMod target))).eval (r : ZMod target) = 0 := by
    rw [← polynomialValue_cast_target, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    simp only [Int.ofNat_eq_natCast]
  rw [mem_cleanIncidenceKeys]
  simp only [ne_eq, hmod]
  rw [polynomialOfCoefficients_derivative, ← derivative_map]
  constructor
  · rintro ⟨_, hr, heval, _, _⟩
    obtain ⟨s, hs, he⟩ := (hroot _).mp heval
    have heq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt (hrange s hs).1] at heq
    exact heq.symm ▸ hs
  · intro hr
    exact ⟨hbase, (hrange r hr).1, (hroot _).mpr ⟨r, hr, rfl⟩, hsimple r hr, hright _⟩

theorem candidateMarkedRows_exists_of_fields {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    ∃ marks rows, candidateMarkedRows n target fields = some (marks, rows) := by
  have hgate := factoringCandidateFields_target_gate hn hlarge htarget hout
  unfold candidateMarkedRows
  dsimp only
  rw [if_pos hgate]
  exact ⟨_, _, rfl⟩

/-- The target contributes no clean keys on the right side. -/
theorem factoringCandidateFields_right_target_filter_nil {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} {bases : List Nat} (hd : 3 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hfields : factoringCandidateFields n target p = some fields) (hb : bases.Nodup) :
    (cleanIncidenceKeys fields.swap bases).filter (fun key => key.1 == target) = [] := by
  obtain ⟨_, _, _, hright⟩ := factoringCandidateFields_target_roots hd htarget hfields
  apply List.length_eq_zero_iff.mp
  apply cleanIncidenceKeys_target_length (roots := []) hb List.nodup_nil
  intro r
  simp only [List.not_mem_nil, iff_false]
  intro hk
  have hzero := (mem_cleanIncidenceKeys.mp hk).2.2.1
  apply hright (r : ZMod target)
  rw [← polynomialValue_cast_target, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  exact hzero

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
