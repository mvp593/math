/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSwaps
import AdaptiveNativeAstraFourierShift
import AdaptiveNativeAstraFourierStripe

/-! Bank layout used by the native predictor: label-major, then prefix,
then shift, clock and full suffix (including innermost word bit). -/
namespace AdaptiveTape.NativeFourier
open NativeGood NativeLarge OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 1000000

structure Batch where
  m : ℕ
  arity : 2 ≤ m
  P : ℕ
  S : ℕ
  pre : 0 < P
  post : 0 < S
  swaps : Swaps m S

namespace Batch
variable (B : Batch) {n : ℕ} {K L : Type} [Field K] [Field L]

abbrev R := rows B.m
abbrev C := capacity B.m
abbrev span := B.P * B.C
abbrev N := B.P * B.R * B.C * B.S
abbrev Freq := Fin B.span × Fin B.S
abbrev Row (K : Type) := Fin (B.span * B.S) → K
abbrev Index := Fin B.R × Fin (B.span * B.S)

private def rearrange : B.Index ≃ ((Fin B.P × Fin B.R) × Fin B.C) × Fin B.S where
  toFun z :=
    let h := finProdFinEquiv.symm z.2
    let f := finProdFinEquiv.symm h.1
    (((f.1,z.1),f.2),h.2)
  invFun z := (z.1.1.2,finProdFinEquiv (finProdFinEquiv (z.1.1.1,z.1.2),z.2))
  left_inv z := by
    obtain ⟨i,k⟩ := z
    obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨u,c⟩,rfl⟩ := finProdFinEquiv.surjective r
    simp only [Equiv.symm_apply_apply]
  right_inv z := by simp

/-- No abstract cardinality equivalence: the shift ordinal sits between
prefix and clock even when multiple labels/prefixes are present. -/
def addr (hn : B.N = n) : B.Index ≃ Fin n :=
  B.rearrange.trans (((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv |>.prodCongr (Equiv.refl _)).trans (finProdFinEquiv.trans (finCongr hn)))

theorem addr_val (hn : B.N = n) (u : Fin B.P) (i : Fin B.R) (c : Fin B.C) (d : Fin B.S) :
    (B.addr hn (i,finProdFinEquiv (finProdFinEquiv (u,c),d))).val =
      ((u.val * B.R + i.val) * B.C + c.val) * B.S + d.val := by
  simp only [addr,Equiv.trans_apply,rearrange,Equiv.coe_fn_mk,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,finCongr_apply,Fin.val_cast]
  simp [finProdFinEquiv]
  ring

def pull (hn : B.N = n) (x : Fin n → K) (i : Fin B.R) : B.Row K :=
  fun z => x (B.addr hn (i,z))

def push (hn : B.N = n) (x : Fin B.R → B.Row K) : Fin n → K :=
  fun z => let h := (B.addr hn).symm z; x h.1 h.2

omit [Field K] in
@[simp] theorem pull_push (hn : B.N = n) (x : Fin B.R → B.Row K) (i : Fin B.R) :
    B.pull hn (B.push hn x) i = x i := by funext z; simp [pull,push]

/-- One contiguous suffix in one numbered shift row. -/
def block (hn : B.N = n) (x : Fin n → K) (i : Fin B.R) (r : Fin B.span) :=
  stripe (B.pull hn x i) r

omit [Field K] in
theorem ext_block (hn : B.N = n) (x y : Fin n → K)
    (h : ∀ i r, B.block hn x i r = B.block hn y i r) : x = y := by
  funext z
  obtain ⟨⟨i,k⟩,rfl⟩ := (B.addr hn).surjective z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact congrFun (h i r) d

/-- The linear readouts used by the projected repair. -/
def T (hn : B.N = n) (j : B.Freq) : (Fin n → K) →ₗ[K] (Fin B.R → K) where
  toFun x i := B.swaps.read j.2 (B.block hn x i j.1)
  map_add' x y := funext fun i => map_add (B.swaps.read j.2) (B.block hn x i j.1) (B.block hn y i j.1)
  map_smul' c x := funext fun i => map_smul (B.swaps.read j.2) c (B.block hn x i j.1)

theorem T_apply (hn : B.N = n) (j : B.Freq) (x : Fin n → K) (i : Fin B.R) :
    B.T hn j x i = B.swaps.read j.2 (B.block hn x i j.1) := rfl

theorem faithful (hn : B.N = n) (two : (2 : K) ≠ 0) (x y : Fin n → K)
    (h : ∀ j, B.T hn j x = B.T hn j y) : x = y := by
  apply B.ext_block hn
  intro i r
  exact B.swaps.faithful two _ _ fun d => congrFun (h (r,d)) i

theorem T_map (hn : B.N = n) (f : K →+ L) (j : B.Freq) (x : Fin n → K) (i : Fin B.R) :
    B.T hn j (f ∘ x) i = f (B.T hn j x i) := B.swaps.read_map f (B.block hn x i j.1) j.2

/-- Reassemble arbitrary suffixes in their original physical order. -/
def join (hn : B.N = n) (x : Fin B.R → Fin B.span → Fin B.S → K) : Fin n → K :=
  B.push hn fun i z => let h := finProdFinEquiv.symm z; x i h.1 h.2

omit [Field K] in
@[simp] theorem block_join (hn : B.N = n) (x : Fin B.R → Fin B.span → Fin B.S → K)
    (i : Fin B.R) (r : Fin B.span) : B.block hn (B.join hn x) i r = x i r := by
  funext d
  simp only [block,join,pull_push,stripe,Equiv.symm_apply_apply]

def target (hn : B.N = n) (x : Fin n → K) : Fin n → K :=
  B.join hn (fun i r => B.swaps.target (B.block hn x i r))

theorem T_target (hn : B.N = n) (hζ : IsPrimitiveRoot (-1 : K) 2)
    (x : Fin n → K) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (B.target hn x) i = countQueryProduct hζ (B.swaps.sign j.2) * B.T hn j x i := by
  rw [T_apply,target,block_join,B.swaps.read_target hζ,T_apply]

/-- Inverse conversion after the two-solve check and lift. -/
def inverse (hn : B.N = n) (x : B.Freq → Fin B.R → K) : Fin n → K :=
  B.join hn (fun i r => simultaneousSwapSpectrumInverse B.swaps.ops (fun d => x (r,d) i))

theorem T_inverse (hn : B.N = n) (two : (2 : K) ≠ 0)
    (x : B.Freq → Fin B.R → K) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (B.inverse hn x) i = x j i := by
  rw [T_apply,inverse,block_join]
  exact congrFun (simultaneousSwapSpectrum_rightInverse B.swaps.ops B.swaps.invol_ops two
    (fun d => x (j.1,d) i)) j.2

#print axioms addr_val
#print axioms faithful
#print axioms T_target
#print axioms T_inverse
end Batch
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
