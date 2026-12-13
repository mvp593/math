/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintJoin
import AdaptiveNativeAstraMintSize
import AdaptiveNativeAstraMintGrid

/-! Signed coefficients reduced by Pascal additions and ordinary modular
multiplication. No division by factorials in characteristic p. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open OAI.LinearAlgebra.FiniteFourier
set_option maxHeartbeats 950000
variable {I : Type} {r : Regime I} {p n k : I → ℕ} {x y : I → ℤ}

theorem resMul (hp : Realizes r p) (hx : Realizes r (fun i => res (p i) (x i)))
    (hy : Realizes r (fun i => res (p i) (y i))) :
    Realizes r (fun i => res (p i) (x i * y i)) := by
  simp only [res,Int.cast_mul,ZMod.val_mul]; exact (hx.times hy).rem hp

theorem resNeg (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hx : Realizes r (fun i => res (p i) (x i))) :
    Realizes r (fun i => res (p i) (-x i)) := by
  convert (hp.minused hx).rem hp using 1
  funext i; let _ : NeZero (p i) := ⟨(hp' i).ne'⟩
  simp only [res,Int.cast_neg,ZMod.neg_val']

theorem resAdd (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hx : Realizes r (fun i => res (p i) (x i))) (hy : Realizes r (fun i => res (p i) (y i))) :
    Realizes r (fun i => res (p i) (x i + y i)) := by
  convert (hx.plus hy).rem hp using 1
  funext i; let _ : NeZero (p i) := ⟨(hp' i).ne'⟩
  simp only [res,Int.cast_add,ZMod.val_add]

theorem resSigned (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hx : Realizes r (fun i => (x i).toNat)) (hy : Realizes r (fun i => (-x i).toNat)) :
    Realizes r (fun i => res (p i) (x i)) := by
  convert resAdd hp hp' (resNat hp hx) (resNeg hp hp' (resNat hp hy)) using 1
  funext i; congr 1; omega

theorem resCost {p : ℕ} (hp : 0 < p) (x : ℤ) : size (tally (res p x)) ≤ 2*p+1 := by
  rw [size_tally,tally_length]; have := resLe hp x; omega

theorem resPow (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hx : Realizes r (fun i => res (p i) (x i))) (hn : Realizes r n) :
    Realizes r (fun i => res (p i) (x i ^ n i)) := by
  refine toNum (run hn (fun i j => tally (res (p i) (x i ^ j))) ?_ ?_ ?_)
  · simpa only [pow_zero] using cash (one hp)
  · exact ((((Dom.const _ 2).mul (diameter p hp)).add (Dom.const _ 1)).map (at_ n)).mono
      (fun k => resCost (hp' _) _)
  intro J s u a j _ _ h
  simp only [pow_succ]; exact cash (resMul (a.num hp) (toNum h) (a.num hx))

def pascal (p n : ℕ) (j : ℕ) := tally (res p ((n.choose j : ℕ) : ℤ))

private theorem startPascal (hp : Realizes r p) (hk : Realizes r k) :
    r.Has (fun i => pascal (p i) 0 (k i)) := by
  convert branch (eqNum hk (Realizes.fix 0)) (cash (one hp)) (Regime.fixed (tally 0)) using 1
  funext i; cases k i <;> simp [pascal,res,Nat.choose_zero_succ]

private theorem nextPascal (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hk : Realizes r k) (h : r.Has (fun i => pascal (p i) (n i) (k i)))
    (h' : r.Has (fun i => pascal (p i) (n i) (k i-1))) :
    r.Has (fun i => pascal (p i) (n i+1) (k i)) := by
  convert branch (eqNum hk (Realizes.fix 0)) (cash (one hp))
    (cash (resAdd hp hp' (toNum h') (toNum h))) using 1
  funext i; cases k i <;> simp [pascal,Nat.choose_succ_succ']

theorem resChoose (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hn : Realizes r n) (hk : Realizes r k) :
    Realizes r (fun i => res (p i) (((n i).choose (k i) : ℕ) : ℤ)) := by
  let row i t := List.ofFn (fun j : Fin (k i+1) => pascal (p i) t j.val)
  have hl := hk.plus (Realizes.fix 1)
  have h : r.Has (fun i => row i (n i)) := by
    refine run hn row ?_ ?_ ?_
    · exact tab hl _ (fun a _ hj => startPascal (a.num hp) hj)
    · have b := domTab (diameter _ hl) (((Dom.const _ 2).mul (diameter _ hp)).add (Dom.const _ 1))
      exact (b.map (at_ n)).mono (fun i => sizeTab _ (fun _ => resCost (hp' _) _))
    intro J s u a t _ _ ht
    refine tab (a.num hl) _ ?_
    intro K v w b j hj
    have H := b.has ht
    have h₁ := fetch H j hj
    have h₂ := fetch H (fun i => ⟨(j i).val-1, by have := (j i).isLt; omega⟩)
      (hj.minused (Realizes.fix 1))
    exact nextPascal ((a.comp b).num hp) (fun _ => hp' _) hj h₁ h₂
  exact toNum (fetch h (fun i => ⟨k i,Nat.lt_succ_self _⟩) hk)

theorem resBinomial (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hx : Realizes r (fun i => (x i).toNat)) (hy : Realizes r (fun i => (-x i).toNat))
    (hk : Realizes r k) : Realizes r (fun i => res (p i) (signedBinomial (x i) (k i))) := by
  have pos := resChoose hp hp' hx hk
  have neg := resMul hp (resPow hp hp' (resNeg hp hp' (one hp)) hk)
    (resChoose hp hp' ((hy.minused (Realizes.fix 1)).plus hk) hk)
  convert pos.select neg (eqNum hy (Realizes.fix 0)) using 1
  funext i; cases x i <;> simp [signedBinomial,← Nat.choose_eq_fast_choose]

#print axioms resBinomial
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
