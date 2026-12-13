/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSix

/-! Manufacture Projected, including the actual physical correction and
return banks, using only the original and permuted physical bit records. -/
namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication.Bits NativeLabelWire NativeLiveFrame
open NativeLiveFrame.Radices InterchangeFrameExec AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 350000
variable {K : Type} [Field K]

private theorem map_swap_list {S p : ℕ} [Fact p.Prime] (ι : ZMod p →+* K)
    (l : List (Fin S → Fin S)) (x : Fin S → ZMod p) :
    ι ∘ applySwapList l x = applySwapList l (ι ∘ x) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change (ι ∘ applySwapList l x) ∘ s = (applySwapList l (ι ∘ x)) ∘ s
    rw [ih]

namespace Batch
variable (B : Batch) {n p : ℕ} [Fact p.Prime]

theorem map_target (hn : B.N = n) (ι : ZMod p →+* K) (x : Fin n → ZMod p) :
    ι ∘ B.target hn x = B.target hn (ι ∘ x) := by
  apply B.ext_block hn
  intro i r
  change ι ∘ B.block hn (B.target hn x) i r = _
  rw [target,target,block_join,block_join]
  exact map_swap_list ι B.swaps.ops _

def digits (p : ℕ) (bs : List Bool) : Fin bs.length → ZMod p :=
  fun i => digit bs[i.val]

private theorem lifted {a : Repair.Data} {bs : List Bool} [Fact (value a.p).Prime]
    (ι : ZMod (value a.p) →+* K) (x : Fin bs.length → ZMod (value a.p)) :
    a.lifted bs ι (residueBuffer x) = ι ∘ x := funext fun i => congrArg ι (residueBuffer_read x i)

def model (a : Repair.Data) [Fact (value a.p).Prime] (bs : List Bool)
    (A : Setup (value a.p) B.m K) (hn : B.N = bs.length) (x : Fin bs.length → ZMod (value a.p))
    (hpx : a.px = residueBuffer (B.six A hn x).px)
    (hcube : a.cube = residueBuffer (B.six A hn x).cube)
    (hpz : a.pz = residueBuffer (B.six A hn x).pz)
    (hfz : a.fz = residueBuffer (B.six A hn x).fz)
    (dest : digits (value a.p) bs = B.target hn x) :
    Projected (R := B.R) (A := B.Freq) a bs A.ι where
  T := B.T hn
  faithful := B.faithful hn A.twoK
  slice := B.slice A hn x
  project := A.project
  linear := A.linear
  fixed := B.slice_fixed A hn x
  pred_base j i := by
    rw [slice_pred]
    exact ⟨_,map_intCast A.ι _⟩
  sign_base j := A.sign_base _
  px j i := by rw [hpx,lifted]; exact B.six_px A hn x j i
  cube j i := by rw [hcube,lifted]; exact B.six_cube A hn x j i
  pz j i := by rw [hpz,lifted]; exact B.six_pz A hn x j i
  fz j i := by rw [hfz,lifted]; exact B.six_fz A hn x j i
  dest j i := by
    change B.T hn j (A.ι ∘ digits (value a.p) bs) i = _
    rw [dest,map_target,T_target _ _ A.root,slice_x,slice_sign]
  hinj := A.ι.injective

private theorem model_of_eq (a : Repair.Data) (bs : List Bool) (hp : value a.p = p)
    (A : Setup p B.m K) (hn : B.N = bs.length) (x : Fin bs.length → ZMod p)
    (hpx : a.px = residueBuffer (B.six A hn x).px)
    (hcube : a.cube = residueBuffer (B.six A hn x).cube)
    (hpz : a.pz = residueBuffer (B.six A hn x).pz)
    (hfz : a.fz = residueBuffer (B.six A hn x).fz)
    (dest : digits p bs = B.target hn x) :
    ∃ (L : Type) (_ : Field L) (J : Type) (R : ℕ) (ι : ZMod (value a.p) →+* L),
      Nonempty (Projected (A := J) (R := R) a bs ι) := by
  subst p
  exact ⟨K, inferInstance, B.Freq, B.R, A.ι, ⟨B.model a bs A hn x hpx hcube hpz hfz dest⟩⟩

abbrev modulus {cutoff : ℕ} (parameter : ℕ) (i : WidePacket cutoff) :=
  value (stagePrimeWord parameter i.val.n)

variable {cutoff parameter : ℕ} (c : Clock cutoff parameter) (i : WidePacket cutoff)
  [Fact (modulus parameter i).Prime]
  (A : Setup (modulus parameter i) B.m K) (hn : B.N = (destBits c i).length) (x : Bank c i)

private theorem aligned (v : Values c i) :
    v.banks.px = residueBuffer v.px ∧ v.banks.cube = residueBuffer v.cube ∧
      v.banks.pz = residueBuffer v.pz ∧ v.banks.fz = residueBuffer v.fz :=
  by simp only [Values.banks,buildBanks,and_self]

def values : Values c i := B.six A hn x

theorem values_projected (dest : digits (modulus parameter i) (destBits c i) = B.target hn x) :
    Values.ProjectedReads (B.values c i A hn x) := by
  let v := B.six A hn x
  have h := aligned c i v
  exact B.model_of_eq (p := modulus parameter i) (Values.banks (c := c) (i := i) v) (destBits c i)
    rfl A hn x h.1 h.2.1 h.2.2.1 h.2.2.2 dest

#print axioms model
#print axioms values_projected
end Batch
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
