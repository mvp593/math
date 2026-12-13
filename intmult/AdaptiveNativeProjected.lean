/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMakeSpectral

namespace AdaptiveTape.NativeLiveFrame.Radices
open NativeLabelWire NativeFieldZmod InterchangeFrameExec
open OAI.Computability.IntegerMultiplication.Bits
noncomputable section
set_option maxHeartbeats 1200000

/-- A base-linear projection need not be multiplicative. In particular the
unrestricted extension-valued correction need not itself be a base word. -/
structure Projected {K : Type} [Field K] {R : ℕ} {A : Type}
    (a : Repair.Data) (bs : List Bool) (ι : ZMod (value a.p) →+* K) where
  T : A → (Fin bs.length → K) →ₗ[K] (Fin R → K)
  faithful : ∀ u v, (∀ j, T j u = T j v) → u = v
  slice : A → Repair.Data.Slice K R
  project : K →+ K
  linear : ∀ c y, project (ι c * y) = ι c * project y
  fixed : ∀ j i, project ((slice j).x i) = (slice j).x i
  pred_base : ∀ j i, (slice j).pred i ∈ Set.range ι
  sign_base : ∀ j, (slice j).sign ∈ Set.range ι
  px : ∀ j i, T j (a.lifted bs ι a.px) i = (slice j).pred i * (slice j).x i
  cube : ∀ j i, T j (a.lifted bs ι a.cube) i = (slice j).pred i ^ 3 * (slice j).x i
  pz : ∀ j i, T j (a.lifted bs ι a.pz) i = (slice j).pred i * project ((slice j).z i)
  fz : ∀ j i, T j (a.lifted bs ι a.fz) i = project ((slice j).fz i)
  dest : ∀ j i, T j (a.target bs ι) i = (slice j).sign * (slice j).x i
  hinj : Function.Injective ι

theorem Projected.represents {K : Type} [Field K] {R : ℕ} {A : Type}
    {a : Repair.Data} {bs : List Bool} {ι : ZMod (value a.p) →+* K}
    (M : Projected (R := R) (A := A) a bs ι) (hlen : a.px.length = bs.length) :
    a.Represents bs := by
  let half := ι (wordValZ (value a.p) a.half)
  have hh : 2 * half = 1 := by simpa only [map_mul,map_ofNat,map_one,half] using congrArg ι a.inv
  have he : a.lifted bs ι a.fz + half • ((3 : K) • a.lifted bs ι a.px - a.lifted bs ι a.cube) -
      a.lifted bs ι a.pz = a.target bs ι := by
    apply M.faithful
    intro j
    funext i
    simp only [map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      M.px,M.cube,M.pz,M.fz,M.dest]
    have e := congrArg M.project ((M.slice j).repair hh i)
    obtain ⟨c,hc⟩ := M.pred_base j i
    obtain ⟨d,hd⟩ := M.sign_base j
    have h3 (y : K) : M.project (3*y) = 3*M.project y := by
      simpa only [map_ofNat] using M.linear 3 y
    have hpow (y : K) : M.project (ι c ^ 3 * y) = ι c ^ 3 * M.project y := by
      rw [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_two]
      simp only [mul_assoc,M.linear]
    rw [← hc,← hd] at e ⊢
    simp only [half,map_sub,map_add,M.linear,h3,hpow,M.fixed] at e
    exact e
  refine ⟨hlen,fun i => M.hinj ?_⟩
  simpa only [Repair.Data.corrected,map_add,map_mul,map_sub,map_ofNat,Repair.Data.lifted,
    Repair.Data.target,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,half] using congrFun he i

namespace Values
variable {cutoff parameter : ℕ} {c : Clock cutoff parameter}

def ProjectedReads {i : WidePacket cutoff} (v : Values c i) : Prop :=
  ∃ (K : Type) (_ : Field K) (A : Type) (R : ℕ)
    (ι : ZMod (value v.banks.p) →+* K),
    Nonempty (Projected (A := A) (R := R) v.banks (destBits c i) ι)

theorem projected_correct {i : WidePacket cutoff} (v : Values c i) (h : ProjectedReads v) :
    v.banks.Represents (destBits c i) := by
  obtain ⟨K,inst,A,R,ι,⟨M⟩⟩ := h
  exact M.represents v.length

def projectedRun (v : (i : WidePacket cutoff) → Values c i) (h : ∀ i, ProjectedReads (v i)) :
    RunData c.radices := runData v (fun i => projected_correct (v i) (h i))

#print axioms projected_correct
#print axioms projectedRun
end Values
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
