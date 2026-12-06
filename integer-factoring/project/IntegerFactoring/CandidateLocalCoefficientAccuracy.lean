/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateBinaryIrreducible
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic

namespace IntegerFactoring

theorem candidateLocalRoots_spec {degree ell : Nat} (hdegree : degree < ell) (base : Nat) :
    (candidateLocalRoots degree ell base).length = degree ∧
      (candidateLocalRoots degree ell base).Nodup ∧
      ∀ r ∈ candidateLocalRoots degree ell base, r < ell ∧ r ≠ base % ell := by
  let residues := (List.range ell).filter (fun r => r != base % ell)
  have hbase : base % ell ∈ List.range ell := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hlength : residues.length = ell - 1 := by
    rw [show residues = (List.range ell).erase (base % ell) from (List.nodup_range.erase_eq_filter _).symm,
      List.length_erase_of_mem hbase, List.length_range]
  refine ⟨?_, (List.nodup_range.filter _).take, ?_⟩
  · change (residues.take degree).length = degree
    rw [List.length_take, hlength, Nat.min_eq_left (by omega)]
  · intro r hr
    have hm := List.mem_filter.mp (List.mem_of_mem_take hr)
    exact ⟨List.mem_range.mp hm.1, by simpa using hm.2⟩

private theorem candidateShiftValue_eq {ell : Nat} [NeZero ell] (degree a : Nat) :
    ((Int.ofNat (a ^ degree % ell) - Int.ofNat a) % Int.ofNat ell).toNat =
      (((a : ZMod ell) ^ degree - a).val) := by
  have h := congrArg Int.toNat (ZMod.val_intCast (n := ell) (Int.ofNat (a ^ degree % ell) - Int.ofNat a))
  simpa only [Int.toNat_natCast, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast,
    ZMod.natCast_mod, Nat.cast_pow] using h.symm

private theorem candidateShiftImage_mem {ell degree c : Nat} [NeZero ell] (hc : c < ell) :
    c ∈ candidateShiftImage degree ell ↔ ∃ x : ZMod ell, x ^ degree - x = (c : ZMod ell) := by
  constructor
  · intro hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    rw [candidateShiftValue_eq] at ha
    exact ⟨a, by rw [← ha, ZMod.natCast_zmod_val]⟩
  · rintro ⟨x, hx⟩
    refine List.mem_map.mpr ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), ?_⟩
    rw [candidateShiftValue_eq, ZMod.natCast_zmod_val, hx, ZMod.val_natCast_of_lt hc]

/-- For a prime target, zero and one have the same image, so the finite search
returns a shift avoided by every field element. -/
theorem candidateMissingShift_exists_avoids {degree ell : Nat} (hp : ell.Prime) (hd : 0 < degree) :
    ∃ c, candidateMissingShift degree ell = some c ∧ c < ell ∧
      ∀ x : ZMod ell, x ^ degree - x ≠ (c : ZMod ell) := by
  letI : Fact ell.Prime := ⟨hp⟩
  let f := fun x : ZMod ell => x ^ degree - x
  have hn : ¬Function.Surjective f := by
    intro hs
    have hi := Finite.injective_iff_surjective.mpr hs
    exact zero_ne_one (hi (show f 0 = f 1 by simp [f, zero_pow hd.ne']))
  obtain ⟨t, ht⟩ : ∃ t, ∀ x, f x ≠ t := by simpa [Function.Surjective] using hn
  have hout : t.val ∉ candidateShiftImage degree ell := by
    intro hm
    obtain ⟨x, hx⟩ := (candidateShiftImage_mem (ZMod.val_lt t)).mp hm
    exact ht x (hx.trans (ZMod.natCast_zmod_val t))
  cases hm : candidateMissingShift degree ell with
  | none =>
    have hbad := List.find?_eq_none.mp hm t.val (List.mem_range.mpr (ZMod.val_lt t))
    exact (hbad (by simpa using hout)).elim
  | some c =>
    have hc := (candidateMissingShift_spec hm).1
    have hcOut : c ∉ candidateShiftImage degree ell := by simpa using List.find?_some hm
    exact ⟨c, rfl, hc, fun x hx => hcOut ((candidateShiftImage_mem hc).mpr ⟨x, hx⟩)⟩

theorem constructCandidatePolynomials_exists {degree target : Nat} (hd : 0 < degree) (ht : target.Prime)
    (n base gridScale primorial leading : Nat) (slots : List Bool) (p : Perturbation) :
    ∃ out, constructCandidatePolynomials n base degree gridScale primorial target leading slots p = some out := by
  obtain ⟨mask, hm, _, _⟩ := candidateBinaryMask_exists_irreducible hd
  obtain ⟨shift, hs, _, _⟩ := candidateMissingShift_exists_avoids ht hd
  simp [constructCandidatePolynomials, hm, candidateLocalPolynomials, hs, Bind.bind, Option.bind, Pure.pure]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
