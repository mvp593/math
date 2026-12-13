/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose
import AdaptiveNativeSolvePass

namespace AdaptiveTape.NativeLabelWire.Repair.Data
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.LinearAlgebra.FiniteFourier Matrix NativeFieldZmod
noncomputable section
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] {R : ℕ}

/-- A frequency slice of the check banks. The bad shifts are an embedding,
not a table indexed by all sign strings. -/
structure Slice (K : Type) [Field K] (R : ℕ) where
  nodes : Fin R → K
  distinct : Function.Injective nodes
  pred : Fin R → K
  sign : K
  sq : sign^2 = 1
  x : Fin R → K
  j : ℕ
  s : ℕ
  bad : Fin j ↪ Fin R
  room : j ≤ s
  good : ∀ i ∉ Set.range bad, pred i = sign

namespace Slice
variable (v : Slice K R)

def checks := repairCheck v.nodes v.s
def solved := solvePass v.nodes v.pred v.sign v.bad v.room
  (v.checks *ᵥ (v.pred * v.x), v.checks *ᵥ v.x)
def z := v.checksᵀ *ᵥ v.solved.1
def fz := v.checksᵀ *ᵥ v.solved.2

theorem repair {half : K} (hh : 2 * half = 1) (i : Fin R) :
    v.fz i + half * (3 * (v.pred i * v.x i) - v.pred i ^ 3 * v.x i) - v.pred i * v.z i =
      v.sign * v.x i := by
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul_eq_one hh
  have he : (2 : K)⁻¹ = half := inv_eq_of_mul_eq_one_right hh
  have ht : (v.pred i - (2 : K)⁻¹ * (v.pred i ^ 3 - v.pred i)) * v.x i -
      v.pred i * v.z i + v.fz i = v.sign * v.x i :=
    solvePass_correct v.nodes v.pred v.distinct v.sign v.sq h2 v.bad v.room v.good v.x i
  rw [he] at ht
  linear_combination ht + (v.pred i * v.x i) * hh
end Slice

variable (a : Data) (bs : List Bool)

def lifted (ι : ZMod (value a.p) →+* K) (x : Buffer) : Fin bs.length → K :=
  fun i => ι (a.atZ x i.val)

def target (ι : ZMod (value a.p) →+* K) : Fin bs.length → K :=
  fun i => ι (digit bs[i.val] : ZMod (value a.p))

/-- Fourier equality is tested after conversion; in particular PX and P³X
are not assumed to be scalar multiples in the original packet basis. -/
theorem represents_of_slices {A : Type} (ι : ZMod (value a.p) →+* K) (hinj : Function.Injective ι)
    (hlen : a.px.length = bs.length)
    (T : A → (Fin bs.length → K) →ₗ[K] (Fin R → K))
    (faithful : ∀ x y, (∀ j, T j x = T j y) → x = y)
    (v : A → Slice K R)
    (px : ∀ j i, T j (a.lifted bs ι a.px) i = (v j).pred i * (v j).x i)
    (cube : ∀ j i, T j (a.lifted bs ι a.cube) i = (v j).pred i ^ 3 * (v j).x i)
    (pz : ∀ j i, T j (a.lifted bs ι a.pz) i = (v j).pred i * (v j).z i)
    (fz : ∀ j i, T j (a.lifted bs ι a.fz) i = (v j).fz i)
    (dest : ∀ j i, T j (a.target bs ι) i = (v j).sign * (v j).x i) : a.Represents bs := by
  let half := ι (wordValZ (value a.p) a.half)
  have hh : 2 * half = 1 := by simpa only [map_mul,map_ofNat,map_one,half] using congrArg ι a.inv
  have he : a.lifted bs ι a.fz + half • ((3 : K) • a.lifted bs ι a.px - a.lifted bs ι a.cube) -
      a.lifted bs ι a.pz = a.target bs ι := by
    apply faithful; intro j; funext i
    simp only [map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      px,cube,pz,fz,dest]
    exact (v j).repair hh i
  refine ⟨hlen,fun i => hinj ?_⟩
  simpa only [corrected,map_add,map_mul,map_sub,map_ofNat,lifted,target,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,half] using congrFun he i

#print axioms Slice.repair
#print axioms represents_of_slices
end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
