/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierRun

/-! # Clock columns of the actual compiled positive-query stages

Work with the *extended* prefix (including this shift's private clock
padding).  The constant coefficient is extracted by setting the entire
query vector to zero; it is not replaced by the identity. -/

namespace AdaptiveTape.AstraPivot.Clock
open NativeMatch NativeCycle NativeSite NativeLarge NativePairLoop.Path NativeFourier
open AdaptiveNativeDigitOrdinal
open private constant coordinate from AdaptiveNativeAstraFourierPaths
noncomputable section
set_option maxHeartbeats 1400000
variable {p P b S n : ℕ} [Fact p.Prime]

def part (hn : P*b*S = n) (u : Fin P) (v : Fin S) : Vec p n →ₗ[ZMod p] Vec p b where
  toFun x i := x (Fin.cast hn (idx u i v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem part_on (hn : P*b*S = n) (u : Fin P) (v : Fin S) (x : Vec p b)
    (a : Fin P) (d : Fin S) :
    part hn a d (embed hn u v x) = if u = a ∧ v = d then x else 0 := by
  funext i
  change embed hn u v x (Fin.cast hn (idx a i d)) = _
  rw [embed_cast_idx]; split <;> rfl

theorem part_sum (hn : P*b*S = n) (x : Vec p n) :
    ∑ a, ∑ d, embed hn a d (part hn a d x) = x := by
  funext z
  obtain ⟨⟨⟨u,i⟩,v⟩,rfl⟩ := (idxEquiv.trans (finCongr hn)).surjective z
  change (∑ a, ∑ d, embed hn a d (part hn a d x)) (Fin.cast hn (idx u i v)) = x (Fin.cast hn (idx u i v))
  simp [Finset.sum_apply,embed_cast_idx,ite_and,part]

theorem part_transfer (hn : P*b*S = n) (F : Module.End (ZMod p) (Vec p n))
    (f : Module.End (ZMod p) (Vec p b))
    (hh : ∀ a d y, F (embed hn a d y) = embed hn a d (f y))
    (u : Fin P) (v : Fin S) (x : Vec p n) :
    part hn u v (F x) = f (part hn u v x) := by
  conv_lhs => rw [← part_sum hn x]
  simp only [map_sum,hh,part_on]
  simp [ite_and]

variable (a : Slice) (D : Swaps a.m a.S)

abbrev B := largeRadixProd (phaseRadixAt a.p) a.tree
abbrev C := Vec a.p (B a)

/-- Operator on the unpadded clock. -/
def scalar (s : ℕ) (x : ℕ → ZMod a.p) : Module.End (ZMod a.p) (C a) :=
  (realize x a.tree a.layout.valid).ops[s]?.getD 1

def coeff (s : ℕ) : ℕ → Module.End (ZMod a.p) (C a)
  | 0 => scalar a s 0
  | j+1 => scalar a s (Pi.single (j+1) 1) - scalar a s 0

variable (s : ℕ) (hs : s < a.tree.stageLen) (u : Fin a.layout.pre) (v : Fin a.S)

def row (u : Fin a.layout.pre) (v : Fin a.S) : Pencil.Data a →ₗ[ZMod a.p] C a :=
  part a.layout.count u v

include hs in
theorem action_eq (x : ℕ → ZMod a.p) (y : Pencil.Data a) :
    row a u v (action a.layout.compiler 0 a.m x a.tree s y) = scalar a s x (row a u v y) :=
  part_transfer a.layout.count _ _ (matches_tree a (sum_law _ _) 0 x s hs) u v y

include hs in
theorem coeff_eq (q : ℕ) (hq : q < a.m+1) (y : Pencil.Data a) :
    row a u v (Pencil.coeff a 0 s q y) = coeff a s q (row a u v y) := by
  unfold Pencil.coeff
  cases q with
  | zero => rw [← constant a.layout.compiler 0 a.m,action_eq a s hs]; rfl
  | succ j =>
    rw [← coordinate a.layout.compiler 0 a.m _ _ _ (Nat.succ_ne_zero j) hq,
      LinearMap.sub_apply,map_sub,action_eq a s hs,action_eq a s hs]; rfl

theorem row_query (j : Fin a.m) (y : Pencil.Data a) :
    row a u v (Pencil.query a D (j.val+1) y) =
      (2 : ZMod a.p)⁻¹ • (row a u v y - row a u (D.Q j v) y) := by
  have he : a.layout.pre * B a = Pencil.outer a := Nat.eq_of_mul_eq_mul_right a.post a.layout.count
  funext t
  let r := Fin.cast he (finProdFinEquiv (u,t))
  have hr (v : Fin a.S) : Fin.cast a.layout.count (idx u t v) = finProdFinEquiv (r,v) := by
    apply Fin.ext
    simp [r,idx,idxEquiv,finProdFinEquiv]; rfl
  change Pencil.query a D (j.val+1) y (Fin.cast a.layout.count (idx u t v)) =
    (2 : ZMod a.p)⁻¹ * (y (Fin.cast a.layout.count (idx u t v)) -
      y (Fin.cast a.layout.count (idx u t (D.Q j v))))
  rw [hr,hr,Pencil.query_at,div_eq_mul_inv,mul_comm]

/-- The unshifted term includes the positive affine halves. -/
def bias : C a →+ C a :=
  ((coeff a s 0) + ∑ j : Fin a.m, (2 : ZMod a.p)⁻¹ • coeff a s (j.val+1)).toAddMonoidHom

def moved (j : Fin a.m) : C a →+ C a :=
  (-((2 : ZMod a.p)⁻¹ • coeff a s (j.val+1))).toAddMonoidHom

include hs in
theorem stage_eq (y : Pencil.Data a) :
    row a u v (Pencil.stage a D 0 s y) = bias a s (row a u v y) +
      ∑ j, moved a s j (row a u (D.Q j v) y) := by
  rw [Pencil.stage,LinearMap.sum_apply,map_sum,Finset.sum_range_succ',add_comm,Finset.sum_range]
  change row a u v (Pencil.coeff a 0 s 0 y) +
    (∑ j : Fin a.m, row a u v (Pencil.coeff a 0 s (j.val+1) (Pencil.query a D (j.val+1) y))) = _
  have he (j : Fin a.m) := coeff_eq a s hs u v (j.val+1) (Nat.succ_lt_succ j.isLt)
  rw [coeff_eq a s hs u v _ (Nat.succ_pos _)]
  simp only [bias,moved,LinearMap.toAddMonoidHom_coe,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.neg_apply,he,row_query,map_smul,map_sub,smul_sub,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  abel
end
#print axioms part_transfer
#print axioms coeff_eq
#print axioms stage_eq
end AdaptiveTape.AstraPivot.Clock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
