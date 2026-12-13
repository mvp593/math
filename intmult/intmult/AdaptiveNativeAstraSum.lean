/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSumPencil
import AdaptiveNativeAstraSumAction

/-! Sum step for the native clock-to-pencil correspondence. -/
namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge NativeFieldZmod SumNode
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {p : ℕ} [Fact p.Prime] {l : Limits}

private theorem realize_sum_ops (x : ℕ → ZMod p)
    (id b : ℕ) (u v : Formula) (hf : (Formula.sum id b u v).valid)
    (hb : 0 < b) (hs : u.stageLen ≤ b) (ht : v.stageLen ≤ b) :
    (realize x (.sum id b u v) hf).ops =
      (Pencil.sum hb hs ht (realize x u hf.1) (realize x v hf.2.1)).ops := by
  obtain ⟨hu,hv,he⟩ := hf
  rfl

/-- At a sum occurrence the two child matches determine the entire stage.
The only external data used are the site's dimensions and coefficient readbacks. -/
theorem matches_sum (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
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
      (P := P * (b*b*phaseRadixAt p b) * largeRadixProd (phaseRadixAt p) u) (S := S) hnR) :
    Matches a w m x (.sum id b u v) hf (P := P) (S := S) hn := by
  have hb := (sum_radix_pos_le_grade (id := id) hf.1 hf.2.1 hf.2.2).1
  have hs : u.stageLen ≤ b := (le_max_left _ _).trans hf.2.2.ge
  have ht : v.stageLen ≤ b := (le_max_right _ _).trans hf.2.2.ge
  have : NeZero b := ⟨hb.ne'⟩
  let U := largeRadixProd (phaseRadixAt p) u
  let V := largeRadixProd (phaseRadixAt p) v
  let d := phaseRadixAt p b
  let A : Fin b → Fin d → Fin d → ZMod p :=
    fun i => phaseMatrix (strippedRadix_pos (Fact.out : p.Prime) hb) i.val
  change P * (b*b*d*U*V) * S = l.n at hn
  intro s hstage pre post y
  change s < b at hstage
  rw [realize_sum_ops x id b u v hf hb hs ht]
  change action a w m x (.sum id b u v) s (embed hn pre post y) =
    embed hn pre post (((Pencil.sum hb hs ht (realize x u hf.1) (realize x v hf.2.1)).ops[s]?.getD 1) y)
  apply linearMap_embed_apply
  intro t
  obtain ⟨i,j,k,r,q,rfl⟩ := pack_surj (b := b) (d := d) (m := U) (n := V) t
  rw [pencil_column hb hs ht (realize x u hf.1) (realize x v hf.2.1) hstage i j k r q]
  simp only [embed_add, embed_sum, embed_smul, embed_single]
  exact action_column a w m x u v hf.1 hf.2.1 id hstage hn hcoeff hdims A (haw hb)
    hu hv pre post i j k r q

#print axioms matches_sum
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
