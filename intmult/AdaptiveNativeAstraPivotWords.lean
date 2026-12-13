/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFieldFlip

/-! # Canonical odd-field banks and fused subtraction

The exact byte identity below permits the result of one pass to feed the
next without a normalization promise. Every coefficient, including a
negative entry, is an ordinary resident residue word. -/
namespace AdaptiveTape.AstraPivot.Rows
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeFieldZmod NativeLiveFieldStep NativeFieldScan
noncomputable section
set_option maxHeartbeats 1400000
variable {p n : ℕ} [Fact p.Prime]

def width (p : ℕ) := Nat.clog 2 p + 1

def bitsOf (p z : ℕ) : Word := sized (width p) (Carry.born z)

@[simp] theorem bits_len (p z : ℕ) : (bitsOf p z).length = width p := sized_length _ _

theorem bits_val {z : ℕ} (hz : z ≤ p) : value (bitsOf p z) = z := by
  rw [bitsOf,sized_low,Carry.birthValue,Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (hz.trans (Nat.le_pow_clog (by decide : 1 < 2) p))
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _))

def repr (x : ZMod p) := bitsOf p x.val

@[simp] theorem repr_len (x : ZMod p) : (repr x).length = width p := bits_len _ _
@[simp] theorem repr_val (x : ZMod p) : value (repr x) = x.val := bits_val (ZMod.val_lt x).le
@[simp] theorem repr_read (x : ZMod p) : wordValZ p (repr x) = x := by simp [wordValZ]

abbrev Data (p n : ℕ) := Fin n → ZMod p
abbrev Stream := List (List Word)

def encode (x : Data p n) : Stream := List.ofFn fun i => [repr (x i)]
@[simp] theorem len (x : Data p n) : (encode x).length = n := List.length_ofFn

theorem single (x : Data p n) : ∀ r ∈ encode x, r.length = 1 := by
  simp [encode]

theorem short (x : Data p n) : ∀ r ∈ encode x, ∀ w ∈ r, w.length ≤ width p := by
  simp [encode]

def combine (a : ZMod p) (x y z : Data p n) : LiveFieldStreamInput :=
  (bitsOf p p,repr a,encode x,encode y,encode z)

theorem sized_input (a : ZMod p) (x y z : Data p n) :
    ∃ i : ThreeFieldInput (width p), i.1 = combine a x y z :=
  ⟨⟨combine a x y z,by simp only [combine,len],by simp only [combine,len],
   single x,single y,single z,short x,short y,short z,(bits_len _ _).le,(repr_len a).le⟩,rfl⟩

theorem combine_cell (a x y z : ZMod p) :
    liveFieldCombine (bitsOf p p,repr a,[repr x],[repr y],[repr z]) = [repr (x + a*y - z)] := by
  let q : LiveFieldCombineInput := (bitsOf p p,repr a,[repr x],[repr y],[repr z])
  have h := liveFieldCombine_length q
  have h0 : 0 < (liveFieldCombine q).length := by rw [h.1]; exact Nat.zero_lt_one
  have hp : value q.1 = p := bits_val le_rfl
  have hv : value ((liveFieldCombine q)[0]'h0) < p := by
    rw [liveFieldCombine_value q (by rw [hp]; exact (Fact.out : p.Prime).pos),hp]
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  have he : wordValZ p ((liveFieldCombine q)[0]'h0) = x + a*y - z := by
    rw [liveFieldCombine_zmod_pad (Fact.out : p.Prime).pos (bits_val (p := p) le_rfl)]
    simp
  apply List.ext_getElem
  · exact h.1
  intro i hi ht
  have hzero : i = 0 := by simp at ht; exact ht
  subst i
  apply word_inject
  · exact (h.2 0 h0).trans ((bits_len p p).trans (repr_len _).symm)
  · change value ((liveFieldCombine q)[0]'h0) = value (repr _)
    rw [repr_val,← he,wordValZ,ZMod.val_natCast,Nat.mod_eq_of_lt hv]

theorem combine_eq (a : ZMod p) (x y z : Data p n) :
    liveFieldStream (combine a x y z) = encode (x + a • y - z) := by
  apply List.ext_getElem
  · rw [combine,liveFieldStream_length,len,len]
  intro i hi ht
  have h : i < n := by simpa only [len] using ht
  unfold combine at hi ⊢
  rw [stream_get_combine_three _ _ _ _ _ _ (by rw [len]; exact h) hi,
      List.getElem?_eq_getElem (show i < (encode y).length by simpa only [len]),
      List.getElem?_eq_getElem (show i < (encode z).length by simpa only [len])]
  simp only [encode,List.getElem_ofFn,Option.getD_some,combine_cell,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
end
#print axioms combine_cell
#print axioms combine_eq
end AdaptiveTape.AstraPivot.Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
