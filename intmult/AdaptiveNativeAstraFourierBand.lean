/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierCross

/-! A concrete straight band, cut into m crossed pairs of equal digit
radix.  All ordinals use the same mixed-radix exchange as the chart. -/
namespace AdaptiveTape.NativeFourier.Axis
open NativeAstraChart
noncomputable section
set_option maxHeartbeats 1000000
variable {P L G S N m : ℕ}

def atSlot (h : count P (L^m) G S = N) (i : Fin m) :
    count (P*L^i.val) L (L^(m-i.val-1)*G*L^i.val) (L^(m-i.val-1)*S) = N := by
  have he : L^m = L^i.val*L*L^(m-i.val-1) := by
    rw [← pow_succ,← pow_add]; congr 1; omega
  rw [← h,he]; unfold count; ac_rfl

def digit (h : count P (L^m) G S = N) (i : Fin m) := exchange (atSlot h i)

private theorem ordered (h : count P (L^m) G S = N) (i j : Fin m) (hij : i < j) :
    SwapSpectator (digit h i) (digit h j) ∧ SwapSpectator (digit h j) (digit h i) := by
  have il : i.val < j.val := hij
  let E := L^(j.val-i.val-1)
  let A := P*L^i.val
  let B := L^(m-j.val-1)*G*L^i.val
  let C := L^(m-j.val-1)*S
  have left : L^j.val = L^i.val * L * E := by
    rw [← pow_succ,show E = L^(j.val-i.val-1) from rfl,← pow_add]; congr 1; omega
  have right : L^(m-i.val-1) = E * L * L^(m-j.val-1) := by
    unfold E; rw [← pow_succ,← pow_add]; congr 1; omega
  have eg : L^(m-i.val-1)*G*L^i.val = E*L*B := by unfold B; rw [right]; ac_rfl
  have es : L^(m-i.val-1)*S = E*L*C := by unfold C; rw [right]; ac_rfl
  have ep : P*L^j.val = A*L*E := by unfold A; rw [left]; ac_rfl
  have eb : L^(m-j.val-1)*G*L^j.val = B*L*E := by unfold B; rw [left]; ac_rfl
  have h₁ : count A L (E*L*B) (E*L*C) = N := by rw [← eg,← es]; exact atSlot h i
  have h₂ : count (A*L*E) L (B*L*E) C = N := by rw [← ep,← eb]; exact atSlot h j
  unfold digit
  rw [Axis.congr (atSlot h i) h₁ rfl rfl eg es,Axis.congr (atSlot h j) h₂ ep rfl eb rfl]
  exact crossed h₁ h₂

/-- Every pair of slots is a comparison-preserving spectator, not just
an abstract pair of commuting involutions. -/
def band (h : count P (L^m) G S = N) : Swaps m N where
  Q i := digit h i
  invol i := exchange_involutive _
  disjoint i j hne := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact (ordered h i j hlt).1
    · exact (ordered h j i hgt).2

private theorem succ_tail (h : count P (L^(m+1)) G S = N) :
    count (P*L) (L^m) (G*L) S = N := by
  rw [← h,pow_succ]; unfold count; ac_rfl

private theorem digit_succ (h : count P (L^(m+1)) G S = N) (i : Fin m) :
    digit h i.succ = digit (succ_tail h) i := by
  apply Axis.congr
  · rw [Fin.val_succ,pow_succ]; ac_rfl
  · rfl
  · rw [Fin.val_succ,Nat.succ_sub_succ,pow_succ]; ac_rfl
  · rw [Fin.val_succ,Nat.succ_sub_succ]

private theorem first (h : count P (L^(m+1)) G S = N) :
    count P L (L^m*G) (L^m*S) = N := by
  rw [← h,pow_succ]; unfold count; ac_rfl

/-- The complete physical slot product is the single exchange of the
whole main block. No live-bank or zero-padding hypotheses are needed. -/
private theorem two_steps (h : count P (L^(m+1)) G S = N) (z : Fin N) :
    exchange (succ_tail h) (digit h 0 z) = exchange h z := by
  have e0 : digit h 0 = exchange (first h) := by apply Axis.congr <;> simp
  rw [e0]
  obtain ⟨p,a,x,c,y,rfl⟩ := atRow_surj (first h) z
  obtain ⟨b,g,rfl⟩ := cat_surj x
  obtain ⟨d,s,rfl⟩ := cat_surj y
  let join (t : Fin L) (v : Fin (L^m)) := Fin.cast (pow_succ' L m).symm (cat t v)
  have joinval (t v) : (join t v).val = t.val * L^m + v.val := cat_val _ _
  have merge (a b c d) : atRow (first h) p a (cat b g) c (cat d s) =
      atRow h p (join a b) g (join c d) s := by
    apply Fin.ext; simp only [val,cat_val,joinval,pow_succ]; ring
  have inner (a b c d) : atRow (first h) p a (cat b g) c (cat d s) =
      atRow (succ_tail h) (cat p a) b (cat g c) d s := by
    apply Fin.ext; simp only [val,cat_val]; ring
  rw [swap,inner,swap,← inner,merge,merge,swap]

private theorem ops_succ (h : count P (L^(m+1)) G S = N) :
    (band h).ops = (digit h 0 : Fin N → Fin N) :: (band (succ_tail h)).ops := by
  unfold Swaps.ops
  rw [List.finRange_succ,List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact congrArg DFunLike.coe (digit_succ h i)

theorem band_target {K : Type} [Field K] (h : count P (L^m) G S = N) (x : Fin N → K) :
    (band h).target x = x ∘ exchange h := by
  induction m generalizing P G with
  | zero =>
    funext z
    obtain ⟨p,l,g,r,s,rfl⟩ := atRow_surj h z
    have he : l = r := Fin.ext (by have hl := l.isLt; have hr := r.isLt; simp at hl hr; omega)
    rw [Function.comp_apply,swap,he]
    rfl
  | succ m ih =>
    funext z
    unfold Swaps.target
    rw [ops_succ,applySwapList,Function.comp_apply]
    change (band (succ_tail h)).target x (digit h 0 z) = x (exchange h z)
    rw [ih (succ_tail h),Function.comp_apply,two_steps]

#print axioms band
#print axioms band_target
end
end AdaptiveTape.NativeFourier.Axis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
