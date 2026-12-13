/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLetterKeys
import AdaptiveNativeStrokeBitWords
import AdaptiveNativeStrokeAssignFuel

/-! # Polynomial key alphabet: all letter-rectangle keys and all letters

Chapters 03 (§1 finite-loop traces, §3 deterministic generation from
tally data) and 04 (§1 trace-by-construction lists, §2 charge by
construction) of `intmult-handoff/completion-proof`.

For every `k` (no parameter specialised), this file combines

* `StrokeLetterKeys.exists_keyList_perm_and_eq`: the `Poly` generator
  `keysGen (tally k, tally (2^k)) = l.map Incidence.bits` for a list `l`
  of all `LetterRectangles.Key k` permuting `Finset.univ.toList`;
* `StrokeAssignFuel.table_eq` (`FunctionOrder.table_eq`): turning that
  permutation list order into the exact `List.ofFn` form along
  `FunctionOrder.posEquiv`, transported along
  `FunctionOrder.length_eq_card` to an equivalence
  `ekey : LetterRectangles.Key k ≃ Fin (Fintype.card (LetterRectangles.Key k))`;
* `StrokeBitWords.lettersT`: the `Poly` list of all letters in exact
  `List.ofFn` order of `letterEquivInv k : Letter k ≃ Fin (2^k)`.

The combined map

`alphabet (tally k, tally (2^k)) : List Incidence.BitKey × List (List Bool)`

is `Poly`, and on tally input it is exactly the pair of `List.ofFn`
lists of all encoded keys (`Incidence.bits ∘ ekey.symm`) and all
letters (`List.ofFn ∘ eLetter.symm`).  Both `List.ofFn e.symm` lists
permute `Finset.univ.toList`.  No assignments, support masks, or
downstream imports are used.

Namespace `AdaptiveTape.StrokeMinor.KeyAlphabet37`. -/

namespace AdaptiveTape.StrokeMinor.KeyAlphabet37

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.StrokeLetterKeys
open AdaptiveTape.StrokeMinor.BitWords34
open AdaptiveTape.StrokeMinor.FunctionOrder

noncomputable section

variable {k : ℕ}

/-! ## The combined polynomial alphabet map -/

/-- The pair of all encoded letter-rectangle keys and all letters,
generated from the tally pair `(tally k, tally (2 ^ k))`: the keys by
`StrokeLetterKeys.keysGen`, the letters by `StrokeBitWords.lettersT`
at `(tally 2, tally k, tally (2^k))`. -/
def alphabet (q : Tally × Tally) : List BitKey × List (List Bool) :=
  (keysGen q, lettersT (tally 2, q.1, q.2))

/-- **`alphabet` is `Poly`**: a pair of the `Poly` key generator and
the `Poly` letter generator precomposed with the easy preparation
`q ↦ (tally 2, q.1, q.2)`. -/
theorem alphabet_poly : Poly alphabet := by
  have hprep : Poly (fun q : Tally × Tally => (tally 2, q.1, q.2)) := by
    fun_prop
  exact keysGen_poly.pair (hprep.compose lettersT_poly)

/-! ## `List.ofFn` of an equivalence inverse permutes the universe -/

/-- For any equivalence `e : α ≃ Fin n`, the list `List.ofFn e.symm`
enumerates every element of `α` exactly once, hence permutes
`Finset.univ.toList`. -/
theorem ofFn_symm_perm_univ_toList {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} (e : α ≃ Fin n) :
    (List.ofFn e.symm).Perm (@Finset.univ α _).toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn_ofInjective e.symm.injective
  · exact Finset.nodup_toList _
  · ext x
    simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_univ, iff_true]
    exact List.mem_ofFn.mpr ⟨e x, by simp⟩

/-! ## The letter equivalence, with permutation -/

/-- There is an equivalence `Letter k ≃ Fin (2^k)` whose inverse
enumerates all letters exactly once, and `lettersT` on tally input is
exactly that `List.ofFn` list. -/
theorem letter_exists_equiv_perm (k : ℕ) :
    ∃ eLetter : LetterRectangles.Letter k ≃ Fin (2 ^ k),
      lettersT (tally 2, tally k, tally (2 ^ k)) =
        List.ofFn (fun i : Fin (2 ^ k) => List.ofFn (eLetter.symm i)) ∧
      (List.ofFn eLetter.symm).Perm
        (@Finset.univ (LetterRectangles.Letter k) _).toList := by
  refine ⟨letterEquivInv k, ?_, ofFn_symm_perm_univ_toList (letterEquivInv k)⟩
  rw [lettersT_tally]
  rfl

/-! ## Main theorem: the exact polynomial key alphabet -/

/-- **Main theorem**: for every `k`, the `Poly` map `alphabet` on
`(tally k, tally (2^k))` yields exactly the pair of `List.ofFn` lists:

* all encoded keys, `List.ofFn (fun i => Incidence.bits (ekey.symm i))`
  for `ekey : LetterRectangles.Key k ≃ Fin (Fintype.card (Key k))`,
  obtained from `exists_keyList_perm_and_eq` via `table_eq` and
  `posEquiv`/`length_eq_card`; its first component is `keysGen`;
* all letters, `List.ofFn (fun i => List.ofFn (eLetter.symm i))` for
  `eLetter : Letter k ≃ Fin (2^k)`; its second component is `lettersT`.

Both inverse enumerations permute `Finset.univ.toList`, and the list
lengths are `Fintype.card (Key k)` and `2^k` respectively. -/
theorem alphabet_main (k : ℕ) :
    Poly alphabet ∧
    (∃ ekey : LetterRectangles.Key k ≃
        Fin (Fintype.card (LetterRectangles.Key k)),
      ∃ eLetter : LetterRectangles.Letter k ≃ Fin (2 ^ k),
        alphabet (tally k, tally (2 ^ k)) =
          (List.ofFn (fun i => Incidence.bits (ekey.symm i)),
            List.ofFn (fun i => List.ofFn (eLetter.symm i))) ∧
        (List.ofFn ekey.symm).Perm
          (@Finset.univ (LetterRectangles.Key k) _).toList ∧
        (List.ofFn eLetter.symm).Perm
          (@Finset.univ (LetterRectangles.Letter k) _).toList ∧
        (alphabet (tally k, tally (2 ^ k))).1.length =
          Fintype.card (LetterRectangles.Key k) ∧
        (alphabet (tally k, tally (2 ^ k))).2.length = 2 ^ k) ∧
    (alphabet (tally k, tally (2 ^ k))).1 = keysGen (tally k, tally (2 ^ k)) ∧
    (alphabet (tally k, tally (2 ^ k))).2 =
      lettersT (tally 2, tally k, tally (2 ^ k)) := by
  obtain ⟨-, l, hlperm, hleq⟩ := exists_keyList_perm_and_eq k
  have hlen : l.length = Fintype.card (LetterRectangles.Key k) :=
    length_eq_card hlperm
  -- The key equivalence: position in `l`, as a `Fin` of the cardinality.
  let ekey : LetterRectangles.Key k ≃
      Fin (Fintype.card (LetterRectangles.Key k)) :=
    (posEquiv hlperm).symm.trans (finCongr hlen)
  have hofFn :
      (List.ofFn fun i : Fin l.length =>
          Incidence.bits ((posEquiv hlperm).symm.symm i)) =
        List.ofFn (fun i : Fin (Fintype.card (LetterRectangles.Key k)) =>
          Incidence.bits (ekey.symm i)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp only [List.length_ofFn] at hi hi'
      have hival : ((finCongr hlen).symm ⟨i, hi'⟩).val = i := rfl
      have heq : (posEquiv hlperm).symm.symm ⟨i, hi⟩ = ekey.symm ⟨i, hi'⟩ := by
        simp only [ekey, Equiv.symm_symm]
        show (posEquiv hlperm) ((finCongr hlen).symm ⟨i, hi'⟩) =
          (posEquiv hlperm) ⟨i, hi⟩
        exact congrArg (posEquiv hlperm) (Fin.ext hival)
      rw [List.getElem_ofFn, List.getElem_ofFn, heq]
  -- The exact pair equation on tally input.
  have hpair : alphabet (tally k, tally (2 ^ k)) =
      (List.ofFn (fun i => Incidence.bits (ekey.symm i)),
        List.ofFn (fun i : Fin (2 ^ k) =>
          List.ofFn ((letterEquivInv k).symm i))) := by
    unfold alphabet
    congr 1
    · -- Keys: `keysGen = l.map bits`, then `table_eq`, then `hofFn`.
      rw [hleq, table_eq hlperm Incidence.bits, hofFn]
    · -- Letters: `lettersT_tally` (definitionally `letterEquivInv.symm`).
      rw [lettersT_tally]
      rfl
  refine ⟨alphabet_poly, ⟨ekey, letterEquivInv k, hpair, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact ofFn_symm_perm_univ_toList ekey
  · exact ofFn_symm_perm_univ_toList (letterEquivInv k)
  · rw [congrArg Prod.fst hpair]
    simp
  · rw [congrArg Prod.snd hpair]
    simp

#print axioms alphabet_poly
#print axioms ofFn_symm_perm_univ_toList
#print axioms letter_exists_equiv_perm
#print axioms alphabet_main

end

end AdaptiveTape.StrokeMinor.KeyAlphabet37
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
