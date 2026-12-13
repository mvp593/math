/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Monomial row `X^j` of length `n`, from `(tally n, tally j)`:
`j` zero tallies, one `tally 1`, then `n` zero tallies, truncated to
the first `n` entries.  The truncation makes the encoding exact for
every `j` (including `j ≥ n`, where the result is all zeros), so no
hypothesis `j < n` is needed. -/
def monoT (q : Tally × Tally) : Row :=
  (cutLists (q.1, fill ([] : Tally) q.2 ++ [tally 1] ++ fill ([] : Tally) q.1)).1

@[fun_prop]
theorem monoT_poly : Poly monoT := by
  have hzeros2 : Easy (fun q : Tally × Tally => fill ([] : Tally) q.2) :=
    easy_fill [] Easy.snd
  have hzeros1 : Easy (fun q : Tally × Tally => fill ([] : Tally) q.1) :=
    easy_fill [] Easy.fst
  have hsingle : Easy (fun _ : Tally × Tally => [tally 1]) := Easy.const _
  have hlist : Easy (fun q : Tally × Tally =>
      fill ([] : Tally) q.2 ++ [tally 1] ++ fill ([] : Tally) q.1) :=
    easy_append (easy_append hzeros2 hsingle) hzeros1
  have hpair : Easy (fun q : Tally × Tally =>
      (q.1, fill ([] : Tally) q.2 ++ [tally 1] ++ fill ([] : Tally) q.1)) :=
    Easy.fst.pair hlist
  have htake : Poly (fun q : Tally × Tally =>
      (cutLists (q.1, fill ([] : Tally) q.2 ++ [tally 1] ++ fill ([] : Tally) q.1)).1) :=
    (easy_cut hpair).fstCompose.poly
  exact htake

theorem monoT_tally_eq (n j : ℕ) :
    monoT (tally n, tally j) =
      (List.replicate j ([] : Tally) ++ [tally 1] ++
        List.replicate n ([] : Tally)).take n := by
  simp [monoT, cutLists, fill_eq]

theorem monoT_length_tally (n j : ℕ) :
    (monoT (tally n, tally j)).length = n := by
  rw [monoT_tally_eq, List.length_take, List.length_append, List.length_append,
    List.length_replicate, List.length_replicate, List.length_singleton]
  omega

theorem monoT_getElem?_eq (n j i : ℕ) :
    (monoT (tally n, tally j))[i]? =
      if i < n then (if i = j then some (tally 1) else some ([] : Tally))
      else none := by
  rw [monoT_tally_eq]
  by_cases hin : i < n
  · rw [if_pos hin]
    by_cases hij : i < j
    · rw [if_neg (by omega : ¬ i = j)]
      simp [List.getElem?_take, hin, List.getElem?_append_left, hij,
        List.getElem?_replicate]
    · by_cases hje : i = j
      · subst hje
        rw [if_pos rfl]
        simp [List.getElem?_take, hin, List.length_replicate]
      · rw [if_neg hje]
        have hji : j < i := by omega
        obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - j - 1, by omega⟩
        have h1 : ¬ j + 1 + k < j := by omega
        have h2 : j + 1 + k - j = k + 1 := by omega
        simp [List.getElem?_take, hin, List.getElem?_append, h1, h2,
          List.getElem?_replicate, show k < n by omega]
  · rw [if_neg hin]
    simp [List.getElem?_take, hin]

/-- **Exact encoding of a monomial**: for prime `p`, every `n j : ℕ`
(no hypothesis `j < n` needed),
`monoT (tally n, tally j) = enc n (X^j)`. -/
theorem monoT_enc (n j : ℕ) :
    monoT (tally n, tally j) = enc n (X ^ j : (ZMod p)[X]) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  apply List.ext_getElem
  · rw [monoT_length_tally]
    simp [enc]
  · intro i hi1 hi2
    have hin : i < n := by
      rwa [monoT_length_tally] at hi1
    have hmono := monoT_getElem?_eq n j i
    rw [List.getElem?_eq_getElem hi1, if_pos hin] at hmono
    have hmono' : (monoT (tally n, tally j))[i]'hi1 =
        if i = j then tally 1 else ([] : Tally) := by
      by_cases hje : i = j
      · rw [if_pos hje] at hmono ⊢
        exact Option.some.inj hmono
      · rw [if_neg hje] at hmono ⊢
        exact Option.some.inj hmono
    have henc : (enc n (X ^ j : (ZMod p)[X]))[i]'hi2 =
        tally ((X ^ j : (ZMod p)[X]).coeff i).val := by
      simp [enc]
    rw [hmono', henc]
    by_cases hje : i = j
    · subst hje
      rw [if_pos rfl]
      have hcoeff : (X ^ i : (ZMod p)[X]).coeff i = 1 := by simp [coeff_X_pow]
      rw [hcoeff]
      simp [tally, ZMod.val_one, Nat.mod_eq_of_lt hp]
    · rw [if_neg hje]
      have hcoeff : (X ^ j : (ZMod p)[X]).coeff i = 0 := by
        rw [coeff_X_pow]
        exact if_neg hje
      simp [hcoeff, tally]

/-- Length form: the monomial row has length `n`. -/
theorem monoT_length (n j : ℕ) :
    (monoT (tally n, tally j)).length = n :=
  monoT_length_tally n j

#print axioms monoT_poly
#print axioms monoT_tally_eq
#print axioms monoT_enc
#print axioms monoT_length

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
