/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriDigit

/-! Exact same prefix and suffix on the two sides of each native sign,
at actual `AstraPivot.loc` ordinals. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.NearSquareRoot.Interchange
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

abbrev middle (f m G : ℕ) := (2^f)^m * G * (2^f)^m
abbrev radix (p k f : ℕ) := (2^f)^hammingReserve p k

def pre (b : Bool) (a : AstraPivot.Axis p k) (f m G : ℕ) :=
  if b then radix p k f * middle f m G * front a f else front a f

def post (b : Bool) (a : AstraPivot.Axis p k) (f m G S : ℕ) :=
  if b then rest a f*S else rest a f * middle f m G * (radix p k f*S)

def signGate (b : Bool) (a : AstraPivot.Axis p k) : Gate p k (2^f) m :=
  if b then .signR a else .signL a

theorem shape (b : Bool) (a : AstraPivot.Axis p k) (f m G S : ℕ) :
    pre b a f m G * 2^f * post b a f m G S = Capacity p k f m G S := by
  have h := width a f
  cases b <;> simp only [pre,post,Bool.false_eq_true,ite_false,ite_true,Capacity,count,middle,radix]
  · calc _ = (front a f*2^f*rest a f) * ((2^f)^m * (G * ((2^f)^m * ((2^f)^hammingReserve p k*S)))) := by ring
         _ = _ := by rw [h]
  · calc _ = (2^f)^hammingReserve p k * ((2^f)^m * (G * ((2^f)^m * ((front a f*2^f*rest a f)*S)))) := by ring
         _ = _ := by rw [h]

theorem pieces (h : Capacity p k f m G S = N) (b : Bool) (a : AstraPivot.Axis p k)
    (g : Fin G) (s : Fin S) (x : Addr p k (2^f) m) :
    ∃ u : Fin (pre b a f m G), ∃ z : ZMod (2^f), ∃ v : Fin (post b a f m G S),
      (loc h g s x).val = (u.val*2^f+z.val)*post b a f m G S+v.val ∧
      (loc h g s ((signGate b a).step x)).val = (u.val*2^f+(-z).val)*post b a f m G S+v.val := by
  let l := pack (2^f) m fun j => (ZMod.finEquiv _).symm (x.2.1 j).1
  let r := pack (2^f) m fun j => (ZMod.finEquiv _).symm (x.2.1 j).2
  let w := cat (cat l g) r
  cases b
  · obtain ⟨u,v,H⟩ := splitBank a x.1
    have e := H (x.1 a); rw [Function.update_eq_self] at e
    refine ⟨u,x.1 a,cat (cat v w) (cat (bankIndex p k f x.2.2) s),?_⟩
    simp only [signGate,Bool.false_eq_true,ite_false,Gate.step,neg_eq,loc,pos,val,cat_val,
      w,l,r,e,H,post,middle,radix]
    constructor <;> ring
  · obtain ⟨u,v,H⟩ := splitBank a x.2.2
    have e := H (x.2.2 a); rw [Function.update_eq_self] at e
    refine ⟨cat (cat (bankIndex p k f x.1) w) u,x.2.2 a,cat v s,?_⟩
    simp only [signGate,ite_true,Gate.step,neg_eq,loc,pos,val,cat_val,w,l,r,e,H,post,middle,radix,← width a f]
    constructor <;> ring

#print axioms shape
#print axioms pieces
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
