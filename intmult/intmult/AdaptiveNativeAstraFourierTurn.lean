/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintFlip
import AdaptiveNativeAstraMintSegment

/-! A narrow transpose with the whole [short][long] matrix *flat* on
one side. The reverse command re-forms the inner lists by the two rulers.
Both directions use the same long linear, short polynomial envelope. -/
namespace AdaptiveTape.NativeFourier.Turn
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 900000
variable {I : Type} {P R W : I → ℕ}

abbrev total (P R : I → ℕ) (i : I) := P i * R i

theorem encoded (f : (i : I) → Fin (R i) → Fin (P i) → List Word)
    (hr : ∀ i, 0 < R i) (hp : ∀ i, 0 < P i) (hw : Dom R W)
    (hf : ∀ i j u, size (f i j u) ≤ blockSize 1 (2*W i+1)) :
    Fast R (total P R) (fun i => (tally (R i),Narrow.outer f i))
      (fun i => (Narrow.inner f i).flatten) ∧
    Fast R (total P R) (fun i => ((tally (R i),tally (P i)),(Narrow.inner f i).flatten))
      (Narrow.outer f) := by
  have h := outer_cost (P := P) (R := R) (N := total P R) (T := fun _ => 1) hp hr
    (fun _ => Nat.zero_lt_one) (fun _ => Nat.mul_one _) (((Dom.const _ 2).mul hw).add (Dom.const _ 1))
  obtain ⟨front,back⟩ := Narrow.reversible f hf h
  have flat := front.thenDo (Fast.easy front.finish Easy.flatten)
  refine ⟨flat,?_⟩
  let x := fun i => ((tally (R i),tally (P i)),(Narrow.inner f i).flatten)
  have hdr : Fits R (total P R) (fun i => (tally (R i),tally (P i))) := back.start.easy Easy.fst
  have hx : Fits R (total P R) x := hdr.pair flat.finish
  have ctrl := Fast.easy hx Easy.fst
  have hv : Cost R (total P R) (fun i => R i * P i) :=
    (Cost.vol _ _).mono (fun i => (Nat.mul_comm _ _).le)
  have rows := Fast.chunks (Fast.easy hx Easy.fst.fstCompose) (Fast.easy hx Easy.fst.sndCompose)
    hv (Narrow.inner f) (fun _ => List.length_ofFn) (by
      intro i y hy; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy; exact List.length_ofFn)
      (Fast.easy hx Easy.snd)
  exact (ctrl.pair rows).thenDo back

#print axioms encoded
end AdaptiveTape.NativeFourier.Turn
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
