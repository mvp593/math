/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBand

/-! # Physical mixed-radix reading of a single selected pair

This is big-endian concatenation, not an arbitrary equivalence obtained
from the cardinality of the band. Both spectators are untouched. -/
namespace AdaptiveTape.AstraPivot.Digits
open NativeFourier.Axis NativeAstraChart
open private succ_tail digit_succ first from AdaptiveNativeAstraFourierBand
noncomputable section
set_option maxHeartbeats 1100000
variable {P L G S N m : ℕ}

def pack (L : ℕ) : (m : ℕ) → (Fin m → Fin L) → Fin (L^m)
  | 0, _ => ⟨0,by simp⟩
  | m+1, v => Fin.cast (pow_succ' L m).symm (cat (v 0) (pack L m (v ∘ Fin.succ)))

theorem pack_val (v : Fin (m+1) → Fin L) :
    (pack L _ v).val = (v 0).val * L^m + (pack L m (v ∘ Fin.succ)).val := by
  rw [pack,Fin.val_cast,cat_val]

theorem pack_surj (L m : ℕ) : Function.Surjective (pack L m) := by
  induction m with
  | zero =>
    intro z; refine ⟨Fin.elim0,Fin.ext ?_⟩
    have h := z.isLt; change z.val < 1 at h; change 0 = z.val; omega
  | succ m ih =>
    intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv.trans (finCongr (pow_succ' L m).symm)).surjective z
    obtain ⟨v,rfl⟩ := ih b
    refine ⟨Fin.cons a v,?_⟩
    rw [pack,Fin.cons_zero,show Fin.cons a v ∘ Fin.succ = v by funext; simp]
    rfl

def packEquiv (L m : ℕ) : (Fin m → Fin L) ≃ Fin (L^m) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨pack_surj L m,by simp⟩)

def pos (h : count P (L^m) G S = N) (p : Fin P) (g : Fin G) (s : Fin S)
    (x y : Fin m → Fin L) := atRow h p (pack L m x) g (pack L m y) s

theorem split_first (h : count P (L^(m+1)) G S = N) (p : Fin P) (g : Fin G) (s : Fin S)
    (x y : Fin (m+1) → Fin L) :
    pos h p g s x y = atRow (first h) p (x 0) (cat (pack L m (x ∘ Fin.succ)) g)
      (y 0) (cat (pack L m (y ∘ Fin.succ)) s) := by
  apply Fin.ext; simp only [pos,val,cat_val,pack_val,pow_succ]; ring

theorem split_rest (h : count P (L^(m+1)) G S = N) (p : Fin P) (g : Fin G) (s : Fin S)
    (x y : Fin (m+1) → Fin L) :
    pos h p g s x y = pos (succ_tail h) (cat p (x 0)) (cat g (y 0)) s
      (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  apply Fin.ext; simp only [pos,val,cat_val,pack_val,pow_succ]; ring

theorem update_tail (v : Fin (m+1) → Fin L) (i : Fin m) (x : Fin L) :
    Function.update v i.succ x ∘ Fin.succ = Function.update (v ∘ Fin.succ) i x := by
  funext j; by_cases e : j = i <;> simp [e]

theorem update_head (v : Fin (m+1) → Fin L) (x : Fin L) :
    Function.update v 0 x ∘ Fin.succ = v ∘ Fin.succ := by funext; simp

theorem swap_digit (h : count P (L^m) G S = N) (p : Fin P) (g : Fin G) (s : Fin S)
    (x y : Fin m → Fin L) (i : Fin m) :
    (band h).Q i (pos h p g s x y) = pos h p g s
      (Function.update x i (y i)) (Function.update y i (x i)) := by
  induction m generalizing P G with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change digit h i _ = _
    cases i using Fin.cases with
    | zero =>
      have e0 : digit h 0 = exchange (first h) := by apply NativeFourier.Axis.congr <;> simp
      rw [e0,split_first,swap,split_first]
      simp only [Function.update_self,update_head]
    | succ i =>
      rw [digit_succ,split_rest,split_rest h p g s (Function.update x i.succ _),
        update_tail,update_tail,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm]
      exact ih (succ_tail h) _ _ (x ∘ Fin.succ) (y ∘ Fin.succ) i
end
#print axioms packEquiv
#print axioms swap_digit
end AdaptiveTape.AstraPivot.Digits
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
