/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketSlice
import OAI.Computability.IntegerMultiplication.Wave.Ordinal

/-! A child swap on a *prefix* of its serialized stock.  The prefix need not
be a tape dimension (the non-binary clock order is allowed).  The two active
slots stay separated by the entire physical gap, including the right fragment.
No chart-major permutation of the child is implicit. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open OAI.Computability.IntegerMultiplication.Wave (cart_rank)
noncomputable section
set_option maxHeartbeats 1200000

abbrev Box (P L G S : ℕ) := Fin P × Fin L × Fin G × Fin L × Fin S
abbrev count (P L G S : ℕ) := P * (L * (G * (L * S)))
variable {P L G S M : ℕ}

def rank : Box P L G S ≃ Fin (count P L G S) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finProdFinEquiv

theorem rank_val (x : Fin P) (l : Fin L) (g : Fin G) (r : Fin L) (s : Fin S) :
    (rank (x,l,g,r,s)).val = (((x.val * L + l.val) * G + g.val) * L + r.val) * S + s.val := by
  simp [rank,finProdFinEquiv]; ring

def flip : Equiv.Perm (Box P L G S) where
  toFun x := (x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2)
  invFun x := (x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ordinal pullback on a possibly non-dyadic live bank. -/
def exchange (h : count P L G S = M) : Equiv.Perm (Fin M) :=
  let u := rank.trans (finCongr h)
  (u.symm.trans flip).trans u

theorem exchange_rank (h : count P L G S = M) (x : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) :
    exchange h (Fin.cast h (rank (x,l,g,r,s))) = Fin.cast h (rank (x,r,g,l,s)) := by
  let u := rank.trans (finCongr h)
  change u (flip (u.symm (u (x,l,g,r,s)))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem exchange_involutive (h : count P L G S = M) : Function.Involutive (exchange h) := by
  intro i
  obtain ⟨⟨x,l,g,r,s⟩,rfl⟩ := (rank.trans (finCongr h)).surjective i
  exact (congrArg (exchange h) (exchange_rank h x l g r s)).trans (exchange_rank h x r g l s)

-- Keep the small ordinal leaf upstream of the stage header imports.
theorem room_field (p j : ℕ) : room (field p j) = p ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [field,room_cons,ih,pow_succ,Nat.mul_comm]

private def pin (t : Tape) (i : Fin (room t)) : Pin t :=
  (layout t).index.symm (Fin.cast (space t).symm i)
private def wing (f : ℕ) (i : Fin (2^f)) : Block 2 f :=
  (line 2 f).index.symm (Fin.cast (by simp only [line, space, room_field]) i)

def point (s : Slice) (hp : P ≤ room s.before) (x : Fin P) (l : Fin (2^s.width))
    (g : Fin (room s.gap)) (r : Fin (2^s.width)) (z : Fin (room s.suffix)) :
    PacketAddress s.child :=
  (pin s.before (Fin.castLE hp x), wing _ l, pin s.gap g, wing _ r, pin s.suffix z)

theorem point_rank (s : Slice) (hp : P ≤ room s.before) (x : Fin P) (l : Fin (2^s.width))
    (g : Fin (room s.gap)) (r : Fin (2^s.width)) (z : Fin (room s.suffix)) :
    (s.child.rows.index (point s hp x l g r z)).val = (rank (x,l,g,r,z)).val := by
  change (((layout s.before).cart ((line 2 s.width).cart
    ((layout s.gap).cart ((line 2 s.width).cart (layout s.suffix))))).index
    (pin s.before (Fin.castLE hp x), wing _ l, pin s.gap g, wing _ r, pin s.suffix z)).val = _
  rw [rank_val]
  simp only [cart_rank,Series.count_cart,pin,wing,Equiv.apply_symm_apply,Fin.val_cast,
    Fin.val_castLE,space,room_field]
  ring

private theorem tab_at {X Y : Type} (t : Series X) (f : X → Y) (i : X) :
    (t.tab f)[(t.index i).val]? = some (f i) := by
  have hi : (t.index i).val < (t.tab f).length := by rw [Series.card]; exact (t.index i).isLt
  rw [List.getElem?_eq_getElem hi,t.get f (t.index i) hi,Equiv.symm_apply_apply]

/-- Direct read equation for the *actual* reply table, valid at the same
ordinal as in its parent. It includes the complete suffix. -/
theorem reply_rank (s : Slice) (hp : P ≤ room s.before) (x : Fin P) (l : Fin (2^s.width))
    (g : Fin (room s.gap)) (r : Fin (2^s.width)) (z : Fin (room s.suffix)) :
    (s.child.rows.tab (s.child.bits ∘ swapper _ _ _))[(rank (x,l,g,r,z)).val]? =
      (s.parent.rows.tab s.parent.bits)[(rank (x,r,g,l,z)).val]? := by
  rw [← point_rank s hp x l g r z,← point_rank s hp x r g l z,← s.childTab,
    tab_at,tab_at]; rfl

/-- Restrict the callback to any packed initial section containing whole
paired-slot blocks. The unused padding rows cannot enter the answer. -/
theorem reply_take (s : Slice) (hp : P ≤ room s.before)
    (h : count P (2^s.width) (room s.gap) (room s.suffix) = M) (data : Fin M → List Bool)
    (hdata : ∀ i : Fin M, (s.parent.rows.tab s.parent.bits)[i.val]? = some (data i)) :
    (s.child.rows.tab (s.child.bits ∘ swapper _ _ _)).take M =
      List.ofFn (data ∘ exchange h) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < M
  · rw [List.getElem?_take_of_lt hk, List.getElem?_ofFn, dite_eq_left hk]
    let u := rank.trans (finCongr h)
    obtain ⟨⟨x,l,g,r,z⟩,he⟩ := u.surjective ⟨k,hk⟩
    change Fin.cast h (rank (x,l,g,r,z)) = _ at he
    have hk' : (rank (x,l,g,r,z)).val = k := congrArg Fin.val he
    rw [Function.comp_apply,← he,exchange_rank,← hk',reply_rank s hp x l g r z]
    exact hdata (Fin.cast h (rank (x,r,g,l,z)))
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]

#print axioms exchange_involutive
#print axioms reply_rank
#print axioms reply_take
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
