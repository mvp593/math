/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriLoc

/-! Interpret a feed's prefix control at the true earlier digit, using
inverses of the actual big-endian pack, never an assumed byte labeling. -/
namespace AdaptiveTape.NativeSite.AstraTri
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

def inject (t : Slot p k m) (a : AstraPivot.Axis p k) (c : ZMod (2^f)) : Gate p k (2^f) m :=
  match t with
  | .inl b => .feed b a c
  | .inr j => .feedPair j a c

def tap (t : Slot p k m) (x : Addr p k (2^f) m) : ZMod (2^f) :=
  match t with
  | .inl b => x.1 b
  | .inr j => (x.2.1 j).1

def pins (g : Fin G) (x : Addr p k (2^f) m) : Fin (radix p k f * middle f m G) :=
  let l := pack (2^f) m fun j => (ZMod.finEquiv _).symm (x.2.1 j).1
  let r := pack (2^f) m fun j => (ZMod.finEquiv _).symm (x.2.1 j).2
  cat (bankIndex p k f x.1) (cat (cat l g) r)

def amount (G : ℕ) (t : Slot p k m) (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (u : Fin (pre true a f m G)) : ZMod (2^f) :=
  let h := (finProdFinEquiv (m := radix p k f * middle f m G) (n := front a f)).symm u
  let q := (finProdFinEquiv (m := radix p k f) (n := middle f m G)).symm h.1
  let w := (finProdFinEquiv (m := (2^f)^m*G) (n := (2^f)^m)).symm q.2
  let z := (finProdFinEquiv (m := (2^f)^m) (n := G)).symm w.1
  c * match t with
  | .inl b => (bankIndex p k f).symm q.1 b
  | .inr j => ZMod.finEquiv _ ((packEquiv (2^f) m).symm z.1 j)

theorem amount_eq (t : Slot p k m) (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (g : Fin G) (x : Addr p k (2^f) m) (u : Fin (front a f)) :
    amount G t a c (cat (pins g x) u) = c * tap t x := by
  cases t <;> simp only [amount,pins,cat,Equiv.symm_apply_apply,tap]
  change c * ZMod.finEquiv _ ((packEquiv _ _).symm ((packEquiv _ _) _) _) = _
  rw [Equiv.symm_apply_apply,RingEquiv.apply_symm_apply]

theorem inject_eq (t : Slot p k m) (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (x : Addr p k (2^f) m) : (inject t a c).step x =
      (x.1,x.2.1,Function.update x.2.2 a (x.2.2 a + c*tap t x)) := by
  cases t <;> simp only [inject,Gate.step,tap,Prod.mk.injEq,true_and] <;>
    funext b <;> by_cases e : b = a <;> simp [spike,e]

theorem feedPieces (h : Capacity p k f m G S = N) (t : Slot p k m) (a : AstraPivot.Axis p k)
    (c : ZMod (2^f)) (g : Fin G) (s : Fin S) (x : Addr p k (2^f) m) :
    ∃ u : Fin (pre true a f m G), ∃ z : ZMod (2^f), ∃ v : Fin (post true a f m G S),
      (loc h g s x).val = (u.val*2^f+z.val)*post true a f m G S+v.val ∧
      (loc h g s ((inject t a c).step x)).val =
        (u.val*2^f+(z+amount G t a c u).val)*post true a f m G S+v.val := by
  obtain ⟨u,v,H⟩ := splitBank a x.2.2
  have e := H (x.2.2 a); rw [Function.update_eq_self] at e
  refine ⟨cat (pins g x) u,x.2.2 a,cat v s,?_⟩
  rw [amount_eq,inject_eq]
  simp only [loc,pos,val,pins,cat_val,e,H,post,ite_true,middle,radix,← width a f]
  constructor <;> ring

#print axioms amount_eq
#print axioms feedPieces
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
