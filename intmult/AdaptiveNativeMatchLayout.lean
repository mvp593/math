/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

/-!
# Layout specialization at an actual tile split

For a `Layout p f l` (chapter 03 §2 / chapter 04 §3: one clock pair of
radix `b` and `φ h` phase coordinates per sum occurrence), this file
specializes `Layout.atId` and the resulting `Layout.compiler` at an
actual decomposition `tiles f = u ++ (id, b) :: v` of the preorder tile
list, under `f.sumIds.Nodup`.  The dimensions of both clock sites and of
the phase block are exactly those built in `Layout.buildAt`:

* left site:  prefix `P = D.pre * span p u`, digit `b`,
  suffix `phaseRadixAt p b * b * (span p v * D.post)`;
* right site: prefix `P * b * phaseRadixAt p b`, digit `b`,
  suffix `span p v * D.post`;
* phase block: prefix `P`, clocks `c = b`, phase count
  `d = phaseRadixAt p b`, suffix `b * (span p v * D.post)`;

and the block's word matrix reads back under `wordValZ p` as the phase
matrix `phaseMatrix (strippedRadix_pos …) i.val`, entrywise.  This is
the layout input needed downstream (03 §2, N1 gate: the local tile has
clocks `b`, `d = φ h` with `h` the `p`-stripped radix, and the phase
action is the matrix read back from `block.aw`).
-/

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {f : Formula} {l : Limits} (D : Layout p f l)

/-- Under `f.sumIds.Nodup`, `atId` at an actual split
`tiles f = u ++ (id, b) :: v` is exactly `buildAt` at that split:
`splitAtId_eq_some_iff_of_nodup` (via `tiles_fst`) identifies the
successful split returned by `splitAtId`, and the dependent match in
`atId` then reduces. -/
theorem atId_eq_buildAt_of_split {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) (hnd : f.sumIds.Nodup) :
    D.atId id = D.buildAt h := by
  have hnd' : ((tiles f).map Prod.fst).Nodup := by
    rw [tiles_fst]; exact hnd
  have hsplit : splitAtId (tiles f) id = some (u, b, v) :=
    (splitAtId_eq_some_iff_of_nodup hnd').mpr h
  unfold Layout.atId
  split
  · rename_i hh
    rw [hsplit] at hh
    cases hh
  · rename_i a b' c' hh
    have heq : (a, b', c') = (u, b, v) := by
      have h1 : some (a, b', c') = some (u, b, v) := hh.symm.trans hsplit
      cases h1
      rfl
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    congr 2

/-- The compiler's site and block at an actual split are those of
`buildAt`, by `Layout.compiler` and `atId_eq_buildAt_of_split`. -/
theorem compiler_eq_buildAt_of_split {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) (hnd : f.sumIds.Nodup) :
    D.compiler.site id = (D.buildAt h).1 ∧ D.compiler.block id = (D.buildAt h).2 := by
  have hat := atId_eq_buildAt_of_split D h hnd
  constructor
  · have e1 : D.compiler.site id = (D.atId id).1 := rfl
    rw [e1, hat]
  · have e2 : D.compiler.block id = (D.atId id).2 := rfl
    rw [e2, hat]

/-- Dimensions of the left clock site built by `buildAt`:
prefix `D.pre * span p u`, digit `b`,
suffix `phaseRadixAt p b * b * (span p v * D.post)`. -/
theorem buildAt_left_dims {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) :
    ((D.buildAt h).1 false).P = D.pre * span p u ∧
    ((D.buildAt h).1 false).b = b ∧
    ((D.buildAt h).1 false).S = phaseRadixAt p b * b * (span p v * D.post) :=
  ⟨rfl, rfl, rfl⟩

/-- Dimensions of the right clock site built by `buildAt`:
prefix `(D.pre * span p u) * b * phaseRadixAt p b`, digit `b`,
suffix `span p v * D.post`. -/
theorem buildAt_right_dims {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) :
    ((D.buildAt h).1 true).P = (D.pre * span p u) * b * phaseRadixAt p b ∧
    ((D.buildAt h).1 true).b = b ∧
    ((D.buildAt h).1 true).S = span p v * D.post :=
  ⟨rfl, rfl, rfl⟩

/-- Dimensions of the phase block built by `buildAt`:
prefix `D.pre * span p u`, clock count `c = b`, phase count
`d = phaseRadixAt p b`, suffix `b * (span p v * D.post)`. -/
theorem buildAt_block_dims {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) :
    (D.buildAt h).2.P = D.pre * span p u ∧
    (D.buildAt h).2.c = b ∧
    (D.buildAt h).2.d = phaseRadixAt p b ∧
    (D.buildAt h).2.S = b * (span p v * D.post) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Readback of the `buildAt` block's word matrix: `wordValZ p` of every
`aw` entry is the corresponding entry of the phase matrix
`phaseMatrix (strippedRadix_pos … hb) i.val`, where
`hb : 0 < b` comes from `(id, b) ∈ tiles f` and `D.valid`.  The block
words are `phaseWords` of that matrix family, so this is
`wordValZ_phaseWords`. -/
theorem buildAt_block_aw {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v)
    (hb : 0 < b)
    (i : Fin b) (j k : Fin (phaseRadixAt p b)) :
    AdaptiveTape.NativeFieldZmod.wordValZ p ((D.buildAt h).2.aw i j k) =
      phaseMatrix (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k := by
  have hnz : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hA : (D.buildAt h).2.aw =
      phaseWords (fun i => phaseMatrix (strippedRadix_pos (Fact.out : p.Prime) hb) i.val) := rfl
  rw [hA]
  exact @wordValZ_phaseWords p b (phaseRadixAt p b) _ _ _ i j k

/-- Dimensions of both sites and the block of `D.compiler` at an actual
tile split `tiles f = u ++ (id, b) :: v` under `f.sumIds.Nodup`,
exactly as in `buildAt` (via `compiler_eq_buildAt_of_split`). -/
theorem compiler_dims_at_split {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) (hnd : f.sumIds.Nodup) :
    (D.compiler.site id false).P = D.pre * span p u ∧
    (D.compiler.site id false).b = b ∧
    (D.compiler.site id false).S = phaseRadixAt p b * b * (span p v * D.post) ∧
    (D.compiler.site id true).P = (D.pre * span p u) * b * phaseRadixAt p b ∧
    (D.compiler.site id true).b = b ∧
    (D.compiler.site id true).S = span p v * D.post ∧
    (D.compiler.block id).P = D.pre * span p u ∧
    (D.compiler.block id).c = b ∧
    (D.compiler.block id).d = phaseRadixAt p b ∧
    (D.compiler.block id).S = b * (span p v * D.post) := by
  obtain ⟨hsite, hblock⟩ := compiler_eq_buildAt_of_split D h hnd
  obtain ⟨hl1, hl2, hl3⟩ := buildAt_left_dims D h
  obtain ⟨hr1, hr2, hr3⟩ := buildAt_right_dims D h
  obtain ⟨hb1, hb2, hb3, hb4⟩ := buildAt_block_dims D h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hsite, hblock]
  · exact hl1
  · exact hl2
  · exact hl3
  · exact hr1
  · exact hr2
  · exact hr3
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4

/-- Readback of the compiler block's word matrix at an actual split:
for indices at the block's own dimensions, `wordValZ p` of the `aw`
entry is the phase-matrix entry at the cast indices
(`Fin.cast` along the dimension equalities `block.c = b` and
`block.d = phaseRadixAt p b` from `compiler_dims_at_split`; the cast
preserves values, so this is `buildAt_block_aw`). -/
theorem compiler_block_aw_at_split {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id, b) :: v) (hnd : f.sumIds.Nodup)
    (hb : 0 < b)
    (hc : (D.compiler.block id).c = b)
    (hd : (D.compiler.block id).d = phaseRadixAt p b)
    (i : Fin b) (j k : Fin (phaseRadixAt p b)) :
    AdaptiveTape.NativeFieldZmod.wordValZ p
        ((D.compiler.block id).aw
          (Fin.cast hc.symm i) (Fin.cast hd.symm j) (Fin.cast hd.symm k)) =
      phaseMatrix (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k := by
  obtain ⟨-, hblock⟩ := compiler_eq_buildAt_of_split D h hnd
  have hnz : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hmain := buildAt_block_aw D h hb i j k
  have aux : ∀ {B : Block l} (e : B = (D.buildAt h).2) (hcB : B.c = b)
      (hdB : B.d = phaseRadixAt p b) (i : Fin b) (j k : Fin (phaseRadixAt p b)),
      B.aw (Fin.cast hcB.symm i) (Fin.cast hdB.symm j) (Fin.cast hdB.symm k) =
        (D.buildAt h).2.aw i j k := by
    intro B e hcB hdB i j k
    subst e
    congr 1
  rw [aux hblock hc hd i j k]
  exact hmain

#print axioms atId_eq_buildAt_of_split
#print axioms compiler_eq_buildAt_of_split
#print axioms buildAt_left_dims
#print axioms buildAt_right_dims
#print axioms buildAt_block_dims
#print axioms buildAt_block_aw
#print axioms compiler_dims_at_split
#print axioms compiler_block_aw_at_split

end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
