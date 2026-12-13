/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPredict
import AdaptiveNativeProjected

/-! Six actual banks. `project` is a retraction to the base field, not an
assumption that off-bad lift values in the extension already lie there. -/
namespace AdaptiveTape.NativeFourier
open OAI.LinearAlgebra.FiniteFourier NativeGood NativeLiveFrame.Radices NativeLabelWire
noncomputable section
set_option maxHeartbeats 1400000

structure Setup (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] where
  ι : ZMod p →+* K
  π : K →+ ZMod p
  linear : ∀ c y, ι (π (ι c * y)) = ι c * ι (π y)
  fixed : ∀ c, ι (π (ι c)) = ι c
  two : (2 : ZMod p) ≠ 0
  root : IsPrimitiveRoot (-1 : K) 2
  nodes : Fin (rows m) → K
  distinct : Function.Injective nodes

namespace Setup
variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K] (A : Setup p m K)

def project : K →+ K := A.ι.toAddMonoidHom.comp A.π

include A in
theorem twoK : (2 : K) ≠ 0 := by
  exact_mod_cast A.root.neZero'.out

theorem sign_base (sign : Fin m → ZMod 2) : countQueryProduct A.root sign ∈ Set.range A.ι := by
  refine ⟨∏ j, (-1 : ZMod p) ^ (sign j).val, ?_⟩
  simp only [countQueryProduct,digitPhase_apply,map_prod,map_pow,map_neg,map_one]
end Setup

namespace Batch
variable (B : Batch) {n p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (A : Setup p B.m K) (hn : B.N = n)

def slice (x : Fin n → ZMod p) (j : B.Freq) : Repair.Data.Slice K B.R :=
  spectral B.arity A.root A.nodes A.distinct (B.swaps.sign j.2) (B.T hn j (A.ι ∘ x))

theorem slice_x (x : Fin n → ZMod p) (j : B.Freq) :
    (B.slice A hn x j).x = B.T hn j (A.ι ∘ x) := rfl

theorem slice_pred (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    (B.slice A hn x j).pred i = (eigen (B.swaps.sign j.2) i : K) :=
  spectral_pred B.arity A.root _ A.distinct _ _ i

theorem slice_sign (x : Fin n → ZMod p) (j : B.Freq) :
    (B.slice A hn x j).sign = countQueryProduct A.root (B.swaps.sign j.2) := rfl

theorem slice_fixed (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    A.project ((B.slice A hn x j).x i) = (B.slice A hn x j).x i := by
  rw [slice_x]
  change A.project (B.T hn j (A.ι.toAddMonoidHom ∘ x) i) = B.T hn j (A.ι.toAddMonoidHom ∘ x) i
  rw [T_map]
  exact A.fixed _

/-- Project only after the extension-valued lift, in physical (inverse
transformed) coordinates. -/
def restore (z : B.Freq → Fin B.R → K) : Fin n → ZMod p := A.π ∘ B.inverse hn z

theorem T_restore (z : B.Freq → Fin B.R → K) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (A.ι ∘ B.restore A hn z) i = A.project (z j i) := by
  change B.T hn j (A.project ∘ B.inverse hn z) i = _
  rw [T_map,T_inverse _ _ A.twoK]

/-- Arrays in the order required by the native scene: three powers,
projected Z, the predictor on that same Z, and projected FZ. -/
def six (x : Fin n → ZMod p) : Six (Fin n → ZMod p) :=
  let P := B.predict (p := p) hn
  let z := B.restore A hn (fun j => (B.slice A hn x j).z)
  let fz := B.restore A hn (fun j => (B.slice A hn x j).fz)
  ⟨P x,P (P x),P (P (P x)),z,P z,fz⟩

theorem six_px (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (A.ι ∘ (B.six A hn x).px) i =
      (B.slice A hn x j).pred i * (B.slice A hn x j).x i := by
  rw [slice_pred,slice_x]
  exact B.T_predict_map hn A.two A.ι x j i

theorem six_cube (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (A.ι ∘ (B.six A hn x).cube) i =
      (B.slice A hn x j).pred i ^ 3 * (B.slice A hn x j).x i := by
  change B.T hn j (A.ι ∘ B.predict hn (B.predict hn (B.predict hn x))) i = _
  rw [T_predict_map _ _ A.two,T_predict_map _ _ A.two,T_predict_map _ _ A.two,slice_pred,slice_x]
  ring

theorem six_pz (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (A.ι ∘ (B.six A hn x).pz) i =
      (B.slice A hn x j).pred i * A.project ((B.slice A hn x j).z i) := by
  change B.T hn j (A.ι ∘ B.predict hn (B.restore A hn (fun k => (B.slice A hn x k).z))) i = _
  rw [T_predict_map _ _ A.two,T_restore,slice_pred]

theorem six_fz (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (A.ι ∘ (B.six A hn x).fz) i = A.project ((B.slice A hn x j).fz i) :=
  B.T_restore A hn (fun k => (B.slice A hn x k).fz) j i

#print axioms six_px
#print axioms six_cube
#print axioms six_pz
#print axioms six_fz
end Batch
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
