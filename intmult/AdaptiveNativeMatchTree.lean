/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchCycle
import AdaptiveNativeMatchLayout

namespace AdaptiveTape.NativeMatch
open NativeCycle NativePairLoop.Path NativeSite NativeLarge NativeFieldZmod
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Local two-branch step, at a single occurrence, with explicit digit layout. -/
def SumLaw (p : ℕ) [Fact p.Prime] (l : Limits) : Prop :=
  ∀ (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (id b : ℕ) (u v : Formula) (hf : (Formula.sum id b u v).valid)
    {P S : ℕ} (hn : P * largeRadixProd (phaseRadixAt p) (.sum id b u v) * S = l.n)
    (hcoeff : ∀ q z, wordValZ p (a.coeff q z) = (z : ZMod p))
    (hdims :
      (a.site id false).P = P ∧
      (a.site id false).b = b ∧
      (a.site id false).S = phaseRadixAt p b * b *
        (largeRadixProd (phaseRadixAt p) u * largeRadixProd (phaseRadixAt p) v * S) ∧
      (a.site id true).P = P * b * phaseRadixAt p b ∧
      (a.site id true).b = b ∧
      (a.site id true).S = largeRadixProd (phaseRadixAt p) u * largeRadixProd (phaseRadixAt p) v * S ∧
      (a.block id).P = P ∧
      (a.block id).c = b ∧
      (a.block id).d = phaseRadixAt p b ∧
      (a.block id).S = b *
        (largeRadixProd (phaseRadixAt p) u * largeRadixProd (phaseRadixAt p) v * S))
    (haw : ∀ (hb : 0 < b) (hc : (a.block id).c = b) (hd : (a.block id).d = phaseRadixAt p b)
      (i : Fin b) (j k : Fin (phaseRadixAt p b)),
      wordValZ p ((a.block id).aw (Fin.cast hc.symm i) (Fin.cast hd.symm j) (Fin.cast hd.symm k)) =
        phaseMatrix (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k)
    (hu : ∀ hnL, Matches a w m x u hf.1 (P := P * (b*b*phaseRadixAt p b))
      (S := largeRadixProd (phaseRadixAt p) v * S) hnL)
    (hv : ∀ hnR, Matches a w m x v hf.2.1
      (P := P * (b*b*phaseRadixAt p b) * largeRadixProd (phaseRadixAt p) u) (S := S) hnR),
    Matches a w m x (.sum id b u v) hf (P := P) (S := S) hn

theorem span_append (p : ℕ) (A B : List (ℕ × ℕ)) :
    span p (A ++ B) = span p A * span p B := by simp [span]

theorem span_tiles (p : ℕ) (f : Formula) : span p (tiles f) = axes p f :=
  tiles_prod_eq_largeRadixProd _ _

/-- A subtree lives in the contiguous interval between A and B in the
preorder layout of the full formula. No search through the data bank. -/
theorem matches_subtree (step : SumLaw p l) {root : Formula} (D : Layout p root l)
    (nd : root.sumIds.Nodup) (w m : ℕ) (x : ℕ → ZMod p)
    (f : Formula) (hf : f.valid) (hq : ∀ q ∈ queryIndices f, q ≤ m)
    (A B : List (ℕ × ℕ)) (he : tiles root = A ++ tiles f ++ B)
    {P S : ℕ} (hP : P = D.pre * span p A) (hS : S = span p B * D.post)
    (hn : P * axes p f * S = l.n) :
    Matches D.compiler w m x f hf (P := P) (S := S) hn := by
  have coeff : ∀ q z, wordValZ p (D.compiler.coeff q z) = (z : ZMod p) :=
    fun _ z => wordValZ_zmodWord (z : ZMod p)
  induction f generalizing A B P S with
  | leaf cs => exact matches_leaf D.compiler w m x cs hq coeff hn
  | prod u v ihu ihv =>
    change P * (axes p u * axes p v) * S = l.n at hn
    change tiles root = A ++ (tiles u ++ tiles v) ++ B at he
    have hl : P * axes p u * (axes p v * S) = l.n := by simpa only [Nat.mul_assoc] using hn
    have hr : P * axes p u * axes p v * S = l.n := by simpa only [Nat.mul_assoc] using hn
    refine matches_prod D.compiler w m x hn (hf := hf.1) (hg := hf.2) (hl := hl) (hr := hr) ?_ ?_
    · exact ihu hf.1 (fun q h => hq q (List.mem_append_left _ h)) A (tiles v ++ B)
        (by simpa only [List.append_assoc] using he) hP
        (by rw [span_append,span_tiles,hS,Nat.mul_assoc]) hl
    · exact ihv hf.2 (fun q h => hq q (List.mem_append_right _ h)) (A ++ tiles u) B
        (by simpa only [List.append_assoc] using he)
        (by rw [span_append,span_tiles,hP,Nat.mul_assoc]) hS hr
  | sum id b u v ihu ihv =>
    let C := A ++ [(id,b)]
    have hc : D.pre * span p C = P * (b*b*phaseRadixAt p b) := by
      unfold C
      rw [span_append,hP]
      simp only [span,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
      ac_rfl
    have hh : tiles root = A ++ (id,b) :: (tiles u ++ tiles v ++ B) := by
      simpa only [tiles,List.append_assoc,List.cons_append] using he
    have hc' : tiles root = C ++ tiles u ++ tiles v ++ B := by
      simpa only [C,List.append_assoc,List.cons_append,List.nil_append] using hh
    apply step D.compiler w m x id b u v hf hn coeff
    · have d := compiler_dims_at_split D hh nd
      rw [span_append,span_append,span_tiles,span_tiles,← hP,Nat.mul_assoc (axes p u * axes p v),← hS] at d
      exact d
    · exact compiler_block_aw_at_split D hh nd
    · intro hl
      exact ihu hf.1 (fun q h => hq q (List.mem_append_left _ h)) C (tiles v ++ B)
        (by simpa only [List.append_assoc] using hc') hc.symm
        (by rw [span_append,span_tiles,hS,Nat.mul_assoc]) hl
    · intro hr
      exact ihv hf.2.1 (fun q h => hq q (List.mem_append_right _ h)) (C ++ tiles u) B hc'
        (by rw [span_append,span_tiles,← Nat.mul_assoc D.pre,hc]) hS hr

theorem matches_tree (a : Slice) (step : SumLaw a.p a.limits) (w : ℕ) (x : ℕ → ZMod a.p) :
    Matches a.layout.compiler w a.m x a.tree a.layout.valid a.layout.count := by
  apply matches_subtree step a.layout _ w a.m x a.tree a.layout.valid _ [] []
    (by simp) (by simp [span]) (by simp [span]) a.layout.count
  · exact Formula.touchedIds_nodup 0 _
  · intro q hq
    rcases mem_queryIndices_predictor (β := a.β) (start := a.start) (g := largeG a.m) hq with h | ⟨i,h⟩
    · exact h.le.trans (Nat.zero_le _)
    · exact h.le.trans i.isLt

theorem physical_cycle (a : Slice) (step : SumLaw a.p a.limits) (w : ℕ)
    (sign : Fin a.m → ZMod 2) (h2 : (2 : ZMod a.p) ≠ 0) :
    Cycles (physical a w sign)
      (binaryPredictorValue ((a.start : ZMod 2) - ∑ j, a.β j)
        (shiftedCount sign a.β) a.start (largeG a.m) : ZMod a.p) :=
  slice_cycle a w sign h2 (matches_tree a step w _)

#print axioms matches_subtree
#print axioms physical_cycle
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
