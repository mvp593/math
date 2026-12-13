/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFlat
import OAI.Computability.NearSquareRoot.PhysicalWalshXorDusk
import OAI.Computability.NearSquareRoot.PhysicalWalshSwapOrdinal

/-! Physical row-major address transport for the aligned gate, with
arbitrary positive prefix and suffix counts (not necessarily dyadic). -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Adic Loom Packed
open PhysicalWalsh.XorSweep PhysicalWalshSwapCodec PhysicalWalshNode.SwapOrdinal
noncomputable section

private theorem bits {w : ℕ} {A : Type} (s : Series A) (f : A → Dusk.Grain w) :
    strip (s.cart (Series.natural (2*(w+1)))) (fun z => beads (f z.1) z.2) =
      send ((s.tab (word ∘ f)).flatten) := by
  let u := Series.natural (2*(w+1))
  let b (x : Dusk.Grain w) (i : Fin (2*(w+1))) := (word x)[i.val]'((word_length x).symm ▸ i.isLt)
  have row (x : Dusk.Grain w) : u.tab (b x) = word x := by
    apply List.ext_getElem (by simp only [Series.card,u,Series.count_natural,word_length])
    intro i hi hj
    simp [u,Series.natural,Series.fixed,Series.tab,b]
  have eq (z : A × Fin (2*(w+1))) : send (beads (f z.1) z.2) = send (b (f z.1) z.2) := by
    change Tree.atom (notify (notify.symm _)) = Tree.atom _
    rw [Equiv.apply_symm_apply]
  unfold strip
  simp_rw [eq]
  rw [stripe_eq',Series.grouped]
  change send ((s.tab (fun a => u.tab (b (f a)))).flatten) = _
  simp_rw [row]; rfl

def tail (S w : ℕ) := (Series.natural S).cart (Series.natural (2*(w+1)))

def field {w : ℕ} (N L S : ℕ) (x : ℕ → Dusk.Grain w) :
    Field (Fin N) (Fin S × Fin (2*(w+1))) (3*L) :=
  fun a z t => beads (x (wordAddress L S a.val t.1 z)) t.2

theorem deck_eq {w : ℕ} (N L S : ℕ) (x : ℕ → Dusk.Grain w) :
    deck (Series.natural N) (3*L) (tail S w) (field N L S x) =
      send (payload (N*2^(3*L)*S) x 0) := by
  let top := (Series.natural N).cart (line 2 (3*L))
  let all := top.cart (Series.natural S)
  have coord (a : Fin N) (b : Block 2 (3*L)) (t : Fin S) :
      wordAddress L S a.val t (prefixBit b) = (all.index ((a,b),t)).val := by
    have e : (BoxFin.addressDigits (3*L)).symm (prefixBit b) = flatAddress 2 (3*L) b := by
      apply (BoxFin.addressDigits (3*L)).injective
      rw [Equiv.apply_symm_apply]
      funext i
      change prefixBit b i = (flatAddress 2 (3*L) b).val.testBit i.val
      rw [prefixBit_number,flatAddress_val]
    simp only [wordAddress,e,flatAddress_val,all,top,Wave.cart_rank,Wave.natural_rank,
      Series.count_natural,lineSize,lineIndex_number]
  let f (a : (Fin N × Block 2 (3*L)) × Fin S) := x (all.index a).val
  unfold deck tail strip
  rw [(Adopt.rotate top (Series.natural S) (Series.natural (2*(w+1)))).packet]
  trans strip (all.cart (Series.natural (2*(w+1)))) (fun z => beads (f z.1) z.2)
  · apply congrArg (stripe _)
    funext z
    obtain ⟨⟨⟨a,b⟩,t⟩,j⟩ := z
    change send (beads (x (wordAddress L S a.val t (prefixBit b))) j) = _
    rw [coord]
  rw [bits]
  change send ((all.tab (fun a => (word ∘ x) (all.index a).val)).flatten) = _
  rw [tab_range]
  simp only [payload,all,top,Series.count_cart,Series.count_natural,lineSize,zero_mul,zero_add,Function.comp_def]

theorem deck_out {w : ℕ} (N L S : ℕ) (x : ℕ → Dusk.Grain w) :
    deck (Series.natural N) (3*L) (tail S w) (toggle (field N L S x)) =
      send (payload (N*2^(3*L)*S) (x ∘ directedRead L S) 0) := by
  rw [← deck_eq]
  apply congrArg (deck _ _ _)
  funext a z t
  simp only [toggle,field,Function.comp_apply,show 3*L/3 = L by omega,wordAddress_directed]

#print axioms deck_eq
#print axioms deck_out
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
