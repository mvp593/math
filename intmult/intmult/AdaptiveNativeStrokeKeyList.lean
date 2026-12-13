/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSharedRows
import AdaptiveNativeStrokeRegisterFast

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint NativeSite.AstraMint.StrokeMicro
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512
variable {I : Type} {R N p k f m G S P : I → ℕ}

def decoded {p k f m : ℕ} (P N G S : ℕ) (s : Scan p k f m) : Dispatch :=
  decode ((registers P N f G S).1,tall (expand f G S (encode s)))

theorem registers_fits (R : I → ℕ) (hp : ∀ i, 0 < P i)
    (pos : ∀ i, 0 < N i) (hm : ∀ i, 2 ≤ m i)
    (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i) :
    Fits R (fun i => P i * N i) (fun i => registers (P i) (N i) (f i) (G i) (S i)) := by
  have b (i : I) := limits (pos i) (hm i) (cap i)
  have v := Cost.vol R (fun i => P i * N i)
  have cn : Cost R (fun i => P i * N i) N := v.mono (fun i => Nat.le_mul_of_pos_left _ (hp i))
  have cp : Cost R (fun i => P i * N i) P := v.mono (fun i => Nat.le_mul_of_pos_right _ (pos i))
  have base : Cost R (fun i => P i * N i) (fun i => 2^f i) := cn.mono (fun i => (b i).2.2.2.2)
  exact (cp.unary.pair (cn.unary.pair base.unary)).pair
    (((cn.mono (fun i => (b i).2.2.1)).unary).pair ((cn.mono (fun i => (b i).2.2.2.1)).unary))

theorem keyList (l : ∀ i, List (Scan (p i) (k i) (f i) (m i))) (hp : ∀ i, 0 < P i)
    (pos : ∀ i, 0 < N i) (hm : ∀ i, 2 ≤ m i)
    (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m)
    (len : Dom R (fun i => (l i).length)) :
    Fast R (fun i => P i * N i)
      (fun i => (registers (P i) (N i) (f i) (G i) (S i),(l i).map encode))
      (fun i => (l i).map (decoded (P i) (N i) (G i) (S i))) := by
  apply Fast.sharedRows l (fun _ => encode) (fun i => decoded (P i) (N i) (G i) (S i)) len
    (registers_fits R hp pos hm cap)
  exact registerFast (I := Σ i, Scan (p i) (k i) (f i) (m i))
    (p := fun j => p j.1) (k := fun j => k j.1) (f := fun j => f j.1) (m := fun j => m j.1)
    (fun j => j.2) (fun j => hp j.1) (fun j => pos j.1) (fun j => hm j.1)
    (fun j => cap j.1) (hw.map Sigma.fst) (hd.map Sigma.fst)

#print axioms registers_fits
#print axioms keyList
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
