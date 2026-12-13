/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotDigits

/-! # Effective order of all functions `U → V` by packed digits

Chapters 03 (§3, §5: deterministic big-endian mixed-radix packing) and
04 (§1: trace/list order by construction) of
`intmult-handoff/completion-proof`.

Given a finite type `U` with `[Fintype U]`, a list `l : List U` that is a
permutation of `Finset.univ.toList`, and a finite type `V` equipped with
an effective equivalence `e : V ≃ Fin M`, build **all** functions
`U → V` as `List.ofFn` over the packed index `i : Fin (M ^ l.length)`,
where the digit of `i` at the position of `u ∈ U` in `l` (read off by
`l.get`, inverted) is extracted by
`(Digits.packEquiv M l.length).symm`, and evaluation is ordered by
`l.get`.  The headline exact equation: for arbitrary tag/encoding maps
`tag : U → Tag` and `enc : V → Enc`,

`functions.map (fun f => l.map fun j => (tag j, enc (f j)))`
  `= List.ofFn fun i => List.ofFn fun j =>`
  `    (tag (l.get j), enc (e.symm ((Digits.packEquiv M l.length).symm i j)))`,

together with the permutation `l ~ Finset.univ.toList` and the length
`l.length = Fintype.card U`.  All of `U`, `V`, `M`, `l`, `e`, `tag`,
`enc` vary universally; nothing is specialised.

Namespace `AdaptiveTape.StrokeMinor.FunctionOrder`.  No downstream
imports, no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.FunctionOrder

open AdaptiveTape.AstraPivot

noncomputable section

variable {U V Tag Enc : Type*} [Fintype U] {M : ℕ} {l : List U}

/-- The ordering list contains every element exactly once. -/
theorem nodup (hl : l.Perm Finset.univ.toList) : l.Nodup :=
  (List.Perm.nodup_iff hl).mpr (Finset.nodup_toList Finset.univ)

/-- Every element of `U` occurs in `l` (from the permutation). -/
theorem mem (hl : l.Perm Finset.univ.toList) (u : U) : u ∈ l :=
  hl.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ u))

/-- `l.length` is the cardinality of `U`. -/
theorem length_eq_card (hl : l.Perm Finset.univ.toList) :
    l.length = Fintype.card U := by
  have h := hl.length_eq
  simp only [Finset.length_toList, Finset.card_univ] at h
  exact h

/-- Reading `l` by `get` is surjective: every `u` sits at some position. -/
theorem get_surjective (hl : l.Perm Finset.univ.toList) :
    Function.Surjective l.get := by
  intro u
  obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem hl u)
  exact ⟨⟨i, hi⟩, hiu⟩

/-- Position equivalence: `Fin l.length ≃ U` given by `l.get`. -/
def posEquiv (hl : l.Perm Finset.univ.toList) : Fin l.length ≃ U :=
  Equiv.ofBijective l.get ⟨(nodup hl).injective_get, get_surjective hl⟩

@[simp]
theorem posEquiv_apply (hl : l.Perm Finset.univ.toList) (j : Fin l.length) :
    posEquiv hl j = l.get j := rfl

/-- The position of `l.get j` in `l` is `j` itself. -/
@[simp]
theorem posEquiv_symm_get (hl : l.Perm Finset.univ.toList) (j : Fin l.length) :
    (posEquiv hl).symm (l.get j) = j :=
  Equiv.symm_apply_apply _ _

/-- The function `U → V` packed at index `i`: at `u` it takes the digit
of `i` at the position of `u` in `l`, transported back along `e`. -/
def digitFun (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M)
    (i : Fin (M ^ l.length)) : U → V :=
  fun u => e.symm ((Digits.packEquiv M l.length).symm i ((posEquiv hl).symm u))

/-- **All** functions `U → V`, listed by packed index `i`. -/
def functionsList (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) :
    List (U → V) :=
  List.ofFn (digitFun hl e)

/-- There are exactly `M ^ l.length = M ^ (Fintype.card U)` functions. -/
theorem functionsList_length (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) :
    (functionsList hl e).length = M ^ l.length := by
  simp [functionsList]

theorem functionsList_length_card (hl : l.Perm Finset.univ.toList)
    (e : V ≃ Fin M) :
    (functionsList hl e).length = M ^ Fintype.card U := by
  rw [functionsList_length, length_eq_card hl]

/-- **Headline exact equation**: evaluating the packed functions along
`l`, tagged and encoded, is exactly the nested `List.ofFn` of the
`packEquiv`-inverse digits read in `l.get` order. -/
theorem functions_map_eq (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M)
    (tag : U → Tag) (enc : V → Enc) :
    (functionsList hl e).map (fun f => l.map fun j => (tag j, enc (f j))) =
      List.ofFn fun i => List.ofFn fun j =>
        (tag (l.get j),
          enc (e.symm ((Digits.packEquiv M l.length).symm i j))) := by
  unfold functionsList digitFun
  rw [List.map_ofFn]
  congr 1
  funext i
  apply List.ext_getElem
  · simp
  · intro idx hidx _
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
    have hlen : idx < l.length := by simpa using hidx
    have hpos : (posEquiv hl).symm (l[idx]'hlen) = ⟨idx, hlen⟩ :=
      posEquiv_symm_get hl ⟨idx, hlen⟩
    rw [hpos]
    congr 1

/-- Combined form: the permutation hypothesis **and** the exact nested
equation, proved for universally varying `U, V, M, l, e, tag, enc`. -/
theorem perm_and_functions_map_eq (hl : l.Perm Finset.univ.toList)
    (e : V ≃ Fin M) (tag : U → Tag) (enc : V → Enc) :
    l.Perm Finset.univ.toList ∧
      (functionsList hl e).map (fun f => l.map fun j => (tag j, enc (f j))) =
        List.ofFn fun i => List.ofFn fun j =>
          (tag (l.get j),
            enc (e.symm ((Digits.packEquiv M l.length).symm i j))) :=
  ⟨hl, functions_map_eq hl e tag enc⟩

#print axioms functions_map_eq
#print axioms perm_and_functions_map_eq
#print axioms functionsList_length_card

end

end AdaptiveTape.StrokeMinor.FunctionOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
