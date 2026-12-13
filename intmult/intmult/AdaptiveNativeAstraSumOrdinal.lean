/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSumBasis
import AdaptiveNativeMatchEmbed

/-! A packed column at one sum node, viewed at each clock site, at the
phase block, and at the two child spectator embeddings. -/
namespace AdaptiveTape.NativeMatch.SumNode
open NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal AdaptiveNativeTilePhase
noncomputable section

variable {p b d m n P S N : ℕ} [Fact p.Prime] [NeZero b]

def digit (i : ZMod b) : Fin b := ⟨i.val, i.val_lt⟩

theorem digit_succ (i : ZMod b) :
    (digit (i+1)).val = (i.val + 1) % b := by
  change (i+1).val = _
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

def childPrefix (pre : Fin P) (i j : ZMod b) (k : Fin d) : Fin (P * (b*b*d)) :=
  Fin.cast (by ring : P*b*d*b = P*(b*b*d)) (jointIdx (idx pre (digit i) k) (digit j))

variable (hn : P * (b*b*d*m*n) * S = N) (pre : Fin P) (post : Fin S)
  (i j : ZMod b) (k : Fin d) (u : Fin m) (v : Fin n)

def slot (z : ZMod p) : Vec p N := column hn pre (pack i j k u v) post z

theorem slot_smul (z : ZMod p) :
    slot hn pre post i j k u v z = z • slot hn pre post i j k u v 1 :=
  column_eq_smul_one _ _

private theorem joint_val {A B : ℕ} (x : Fin A) (y : Fin B) :
    (jointIdx x y).val = x.val * B + y.val := by
  letI : NeZero A := ⟨(Nat.zero_lt_of_lt x.isLt).ne'⟩
  exact jointIdx_val _ _

theorem slot_leftSite (z : ZMod p) (hL : P * b * (d*b*(m*n*S)) = N) :
    slot hn pre post i j k u v z =
      column hL pre (digit i) (jointIdx (jointIdx k (digit j)) (idx u v post)) z := by
  unfold slot column
  apply congrArg (fun q => (Pi.single q z : Vec p N))
  apply Fin.ext
  simp only [Fin.val_cast, idx_val, pack_val, joint_val, digit]
  ring

theorem slot_rightSite (z : ZMod p) (hR : P*b*d * b * (m*n*S) = N) :
    slot hn pre post i j k u v z =
      column hR (idx pre (digit i) k) (digit j) (idx u v post) z := by
  unfold slot column
  apply congrArg (fun q => (Pi.single q z : Vec p N))
  apply Fin.ext
  simp only [Fin.val_cast, idx_val, pack_val, digit]
  ring

theorem slot_block (z : ZMod p) (hB : P * (b*d) * (b*(m*n*S)) = N) :
    slot hn pre post i j k u v z =
      column hB pre (jointIdx (digit i) k) (jointIdx (digit j) (idx u v post)) z := by
  unfold slot column
  apply congrArg (fun q => (Pi.single q z : Vec p N))
  apply Fin.ext
  simp only [Fin.val_cast, idx_val, pack_val, joint_val, digit]
  ring

theorem slot_childL (z : ZMod p) (hL : P*(b*b*d) * m * (n*S) = N) :
    slot hn pre post i j k u v z =
      column hL (childPrefix pre i j k) u (jointIdx v post) z := by
  unfold slot column
  apply congrArg (fun q => (Pi.single q z : Vec p N))
  apply Fin.ext
  simp only [childPrefix, Fin.val_cast, idx_val, pack_val, joint_val, digit]
  ring

theorem slot_childR (z : ZMod p) (hR : P*(b*b*d)*m * n * S = N) :
    slot hn pre post i j k u v z =
      column hR (jointIdx (childPrefix pre i j k) u) v post z := by
  unfold slot column
  apply congrArg (fun q => (Pi.single q z : Vec p N))
  apply Fin.ext
  simp only [childPrefix, Fin.val_cast, idx_val, pack_val, joint_val, digit]
  ring

theorem embed_childL (hL : P*(b*b*d) * m * (n*S) = N) (y : Vec p m) :
    embed hL (childPrefix pre i j k) (jointIdx v post) y =
      ∑ u, y u • slot hn pre post i j k u v 1 := by
  rw [embed_eq_sum_smul_column]
  exact Finset.sum_congr rfl fun u _ => congrArg (y u • ·)
    (slot_childL hn pre post i j k u v 1 hL).symm

theorem embed_childR (hR : P*(b*b*d)*m * n * S = N) (y : Vec p n) :
    embed hR (jointIdx (childPrefix pre i j k) u) post y =
      ∑ v, y v • slot hn pre post i j k u v 1 := by
  rw [embed_eq_sum_smul_column]
  exact Finset.sum_congr rfl fun v _ => congrArg (y v • ·)
    (slot_childR hn pre post i j k u v 1 hR).symm

omit [NeZero b] in
theorem column_support {hN : P * b * S = N} {a : Fin P} {c : Fin b} {e : Fin S}
    {z : ZMod p} {t : Fin N} (ht : column hN a c e z t ≠ 0) :
    t.val / S % b = c.val := by
  have ht' : t = Fin.cast hN (idx a c e) := by
    by_contra he
    apply ht
    rw [column, Pi.single_eq_of_ne he]
  rw [ht', Fin.val_cast, idx_val, Nat.add_comm, Nat.mul_comm _ S,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt e.isLt), Nat.div_eq_of_lt e.isLt, Nat.zero_add]
  exact Nat.mul_add_mod_of_lt c.isLt

#print axioms slot_leftSite
#print axioms slot_rightSite
#print axioms slot_block
#print axioms embed_childL
#print axioms embed_childR
#print axioms column_support
end
end AdaptiveTape.NativeMatch.SumNode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
