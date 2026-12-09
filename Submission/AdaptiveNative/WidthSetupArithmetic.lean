/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.WidthRectangleOrdinary

set_option autoImplicit true
set_option maxHeartbeats 2000000
/-! # Positive polynomial and linear-volume bounds for width preparation costs -/
namespace AdaptiveDFT.WidthSetupArithmetic
open Finset
def Small (N x e : ℕ) := x ≤ N^e
def Linear (N V x e : ℕ) := x ≤ N^e*V
theorem small_var {N x : ℕ} (h : x ≤ N) : Small N x 1 := by simpa [Small] using h
theorem small_add {N x y p q : ℕ} (hN : 2 ≤ N) (a : Small N x p) (b : Small N y q) :
    Small N (x+y) (p+q+1) := by
  have h1 := a.trans (Nat.pow_le_pow_right (show 0<N by omega) (show p ≤ p+q by omega))
  have h2 := b.trans (Nat.pow_le_pow_right (show 0<N by omega) (show q ≤ p+q by omega))
  unfold Small
  rw [pow_succ]
  nlinarith only [h1,h2,Nat.mul_le_mul_left (N^(p+q)) hN]
theorem small_mul {N x y p q : ℕ} (a : Small N x p) (b : Small N y q) :
    Small N (x*y) (p+q) := by simpa only [Small,pow_add] using Nat.mul_le_mul a b
theorem small_pow {N x p : ℕ} (d : ℕ) (a : Small N x p) : Small N (x^d) (p*d) := by
  simpa only [Small,pow_mul] using Nat.pow_le_pow_left a d
theorem small_div {N x d p : ℕ} (a : Small N x p) : Small N (x/d) p := (Nat.div_le_self ..).trans a
theorem small_sub {N x d p : ℕ} (a : Small N x p) : Small N (x-d) p := (Nat.sub_le ..).trans a
theorem small_max {N x y p q : ℕ} (hN : 2 ≤ N) (a : Small N x p) (b : Small N y q) :
    Small N (max x y) (p+q+1) := (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (small_add hN a b)
theorem small_le {N x p q : ℕ} (a : Small N x p) (hN : 2 ≤ N) (h : p ≤ q) : Small N x q :=
  a.trans (Nat.pow_le_pow_right (by omega) h)
theorem linearVar (N V : ℕ) : Linear N V V 0 := by simp [Linear]
theorem linearSmall {N V x p : ℕ} (hv : 0<V) (a : Small N x p) : Linear N V x p :=
  a.trans (Nat.le_mul_of_pos_right _ hv)
theorem linear_add {N V x y p q : ℕ} (hN : 2 ≤ N) (a : Linear N V x p) (b : Linear N V y q) :
    Linear N V (x+y) (p+q+1) := by
  have h1 : x≤N^(p+q)*V := a.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : y≤N^(p+q)*V := b.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold Linear
  rw [pow_succ]
  nlinarith only [h1,h2,Nat.mul_le_mul_left (N^(p+q)*V) hN]
theorem linear_mul {N V x y p q : ℕ} (a : Small N x p) (b : Linear N V y q) :
    Linear N V (x*y) (p+q) := (Nat.mul_le_mul a b).trans_eq (by rw [pow_add]; ring)
theorem linear_mul' {N V x y p q : ℕ} (a : Linear N V x p) (b : Small N y q) :
    Linear N V (x*y) (p+q) := (Nat.mul_le_mul a b).trans_eq (by rw [pow_add]; ring)
theorem linear_max {N V x y p q : ℕ} (hN : 2 ≤ N) (a : Linear N V x p) (b : Linear N V y q) :
    Linear N V (max x y) (p+q+1) := (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (linear_add hN a b)
theorem linear_le {N V x p q : ℕ} (a : Linear N V x p) (hN : 2 ≤ N) (h : p ≤ q) : Linear N V x q :=
  a.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) h))

theorem small_sum {N t p q : ℕ} {v : ℕ → ℕ} (a : Small N t p) (b : ∀ i<t, Small N (v i) q) :
    Small N (∑ i ∈ range t,v i) (p+q) := by
  have h := sum_le_sum (s:=range t) fun i hi => b i (mem_range.mp hi)
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at h
  exact h.trans ((Nat.mul_le_mul_right _ a).trans_eq (pow_add ..).symm)
theorem linear_sum {N V t p q : ℕ} {v : ℕ → ℕ} (a : Small N t p) (b : ∀ i<t, Linear N V (v i) q) :
    Linear N V (∑ i ∈ range t,v i) (p+q) := by
  have h := sum_le_sum (s:=range t) fun i hi => b i (mem_range.mp hi)
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at h
  exact h.trans (linear_mul a (le_refl (N^q*V) : Linear N V (N^q*V) q))

open Lean Meta Elab Tactic
private def getHyp (t : Expr) : MetaM Expr := do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      if ← withReducible (isDefEq h.type t) then return h.toExpr
  throwError "Missing setup bound {t}"

private partial def priceExpr (N V hN hV hLarge x : Expr) : MetaM (Bool × Expr) := do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      let ty := (← instantiateMVars h.type).consumeMData
      let args := ty.getAppArgs
      if ty.isAppOfArity ``Small 3 then
        if ← withReducible (isDefEq args[0]! N <&&> isDefEq args[1]! x) then return (false,h.toExpr)
      if ty.isAppOfArity ``Linear 4 then
        if ← withReducible (isDefEq args[0]! N <&&> isDefEq args[1]! V <&&> isDefEq args[2]! x) then return (true,h.toExpr)
  if let some h ← observing? (getHyp (← mkLE x N)) then
    return (false,← mkAppM ``small_var #[h])
  if let some n ← getNatValue? x then
    unless n≤10000 do throwError "Constant {n} exceeds the fixed setup base"
    if let some h ← observing? (mkDecideProof (← mkLE x (mkNatLit 10000))) then
      return (false,← mkAppM ``small_var #[← mkAppM ``Nat.le_trans #[h,hLarge]])
  if ← withReducible (isDefEq x V) then return (true,← mkAppM ``linearVar #[N,V])
  let name := x.getAppFn.constName?.getD .anonymous
  let args := x.getAppArgs
  unless args.size≥2 do throwError "Unexpected scalar {x}"
  let l := args[args.size-2]!
  let r := args[args.size-1]!
  let (big,a) ← priceExpr N V hN hV hLarge l
  if name == ``HPow.hPow || name == ``Nat.pow then
    if big then throwError "Nonlinear setup power {x}"
    return (false,← mkAppM ``small_pow #[r,a])
  if name == ``HDiv.hDiv || name == ``HSub.hSub then
    if big then throwError "Unexpected lifted division {x}"
    let op := if name == ``HDiv.hDiv then ``small_div else ``small_sub
    return (false,← mkAppOptM op #[some N,some l,some r,none,some a])
  let (other,b) ← priceExpr N V hN hV hLarge r
  if name == ``HMul.hMul || name == ``Nat.mul then
    if big && other then throwError "Nonlinear table product {x}"
    return (big || other,← mkAppM (if big then ``linear_mul' else if other then ``linear_mul else ``small_mul) #[a,b])
  let plus := name == ``HAdd.hAdd || name == ``Nat.add
  let maximum := name == ``Max.max || name == ``Nat.max
  unless plus || maximum do throwError "No setup accounting rule for {x}"
  if big || other then
    let a ← if big then pure a else mkAppM ``linearSmall #[hV,a]
    let b ← if other then pure b else mkAppM ``linearSmall #[hV,b]
    return (true,← mkAppM (if plus then ``linear_add else ``linear_max) #[hN,a,b])
  return (false,← mkAppM (if plus then ``small_add else ``small_max) #[hN,a,b])

/-- Check a fixed-degree bound by composing positive sum and product inequalities.
A product may contain one factor linear in the physical volume. -/
elab "setup_poly" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let args := target.getAppArgs
  let big := target.isAppOfArity ``Linear 4
  unless big || target.isAppOfArity ``Small 3 do throwError "Expected Small or Linear at {target}"
  let N := args[0]!
  let V := if big then args[1]! else mkNatLit 1
  let x := args[args.size-2]!
  let degree := args.back!
  let hN ← getHyp (← mkLE (mkNatLit 2) N)
  let hV ← if big then getHyp (← mkLT (mkNatLit 0) V) else mkDecideProof (← mkLT (mkNatLit 0) V)
  let hLarge ← getHyp (← mkLE (mkNatLit 10000) N)
  let (used,p) ← priceExpr N V hN hV hLarge x
  if used && !big then throwError "Lifted table in polynomial bound"
  let p ← if big && !used then mkAppM ``linearSmall #[hV,p] else pure p
  let d := (← inferType p).getAppArgs.back!
  let le ← mkLE d degree
  unless ← withTransparency .all (isDefEq (← mkDecide le) (mkConst ``Bool.true)) do
    throwError "Computed setup degree {← whnf d} exceeds {degree}"
  let h ← mkDecideProof le
  let pf ← mkAppM (if big then ``linear_le else ``small_le) #[p,hN,h]
  closeMainGoalUsing `setup_poly fun _ _ => pure pf

end AdaptiveDFT.WidthSetupArithmetic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
