/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFeedBank

namespace AdaptiveTape.NativeSite.AstraMint.StrokeTap
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open AstraTri NativeFourier.Triangle
noncomputable section
set_option maxHeartbeats 400000
variable {A I : Type} [Codec A] {p n s N R : I → ℕ} [∀ i, NeZero (n i)]

def readAt {n p : ℕ} (stride : ℕ) (c : ZMod n) (u : Fin p) :=
  c * (((u.val / stride) % n : ℕ) : ZMod n)

def control (p n s stride coeff : ℕ) : StrokeFeed.Fields :=
  ((tally stride,tally coeff),tally p,tally n,tally s)

private def pack (z : (Tally × Tally) × Raw A) : StrokeFeed.Fields × List A :=
  ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),z.2.2.2.2)
private def unpack (z : StrokeFeed.Fields × List A) : (Tally × Tally) × Raw A :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2)

/-- The same scanner handles either main digit. Its controls are just five
unary scalars: no prefix-indexed offset table or pre-permuted data. -/
theorem scan (dim : ∀ i, p i*n i*s i=N i) (live : ∀ i, 0 < N i)
    (stride : I → ℕ) (c : ∀ i, ZMod (n i)) (pos : ∀ i, 0 < stride i)
    (split : ∀ i, ∃ a, 0 < a ∧ a * n i * stride i = p i)
    (small : ∀ i, n i ^ 4 ≤ N i)
    (x : ∀ i, Fin (N i) → A) (hx : ∀ i j, size (x i j) ≤ R i) :
    Fast R N (fun i => (control (p i) (n i) (s i) (stride i) (c i).val,List.ofFn (x i)))
      (fun i => applyShift (dim i) (x i) (readAt (stride i) (c i))) := by
  have hn (i : I) := Nat.pos_of_ne_zero (NeZero.ne (n i))
  have hp (i : I) := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ((live i).trans_eq (dim i).symm))
  have hs (i : I) := Nat.pos_of_mul_pos_left ((live i).trans_eq (dim i).symm)
  have cap (i : I) := (Nat.le_mul_of_pos_right (p i*n i) (hs i)).trans (dim i).le
  let q := fun i => p i / (n i * stride i)
  have eq (i : I) : 0 < q i ∧ q i * n i * stride i = p i := by
    obtain ⟨a,ha,e⟩ := split i
    have he : q i = a := by
      unfold q; rw [← e, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos (hn i) (pos i))]
    rw [he]; exact ⟨ha,e⟩
  have f := paidShift dim hp hs x hx (fun i => readAt (stride i) (c i))
  have b : Fits R N (fun i => tally (stride i)) := by
    apply Cost.unary; refine (Cost.vol R N).mono fun i => ?_
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (eq i).1 (hn i))).trans
      ((eq i).2.le.trans ((Nat.le_mul_of_pos_right _ (hn i)).trans (cap i)))
  have a : Fits R N (fun i => tally (c i).val) :=
    ((Cost.vol R N).mono fun i => (c i).val_lt.le.trans ((Nat.le_mul_of_pos_left _ (hp i)).trans (cap i))).unary
  have w := (b.pair a).pair (f.start.easy Easy.fst)
  have P : Makes R N _ p := Fast.easy w Easy.snd.fstCompose
  have D : Makes R N _ n := Fast.easy w Easy.snd.sndCompose.fstCompose
  have B : Makes R N _ stride := Fast.easy w Easy.fst.fstCompose
  have Q : Makes R N _ q := ((P.div D).div B).eq fun i => congrArg tally (Nat.div_div_eq_div_mul _ _ _)
  have table := StrokeGrid.grid (fun i => (eq i).1) pos hn (fun i => (c i).val_lt)
    (fun i => (eq i).2) cap ((Cost.vol R N).mono small) Q B (D.pair (Fast.easy w Easy.fst.sndCompose))
  have built := table.eq (y' := fun i => offsets (p := p i) (readAt (stride i) (c i))) (fun i => by
    unfold offsets; apply congrArg List.ofFn; funext u
    simp only [readAt,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mod])
  have pre := Fast.easy (w.easy (show Easy (pack (A := A)) by unfold pack; fun_prop))
    (show Easy (unpack (A := A)) by unfold unpack; fun_prop)
  exact pre.thenDo (((Fast.easy w Easy.snd).pair built).thenDo f)

#print axioms scan
end
end AdaptiveTape.NativeSite.AstraMint.StrokeTap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
