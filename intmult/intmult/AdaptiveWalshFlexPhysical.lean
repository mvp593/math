/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShear

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 440000
variable {X : Type} {r : Regime X} {m n d : X → ℕ}

theorem parts_iff (x : (i : X) → Bits (n i+m i))
    (hn : r.Has (fun i => tally (n i))) (hm : r.Has (fun i => tally (m i))) :
    VectorAt r x ↔ VectorAt r (n:=n) (fun i => (splitBits (n i) (m i) (x i)).1) ∧
    VectorAt r (n:=m) (fun i => (splitBits (n i) (m i) (x i)).2) := by
  refine ⟨fun h => h.parts hn hm,?_⟩
  rintro ⟨a,b⟩
  simpa only [Prod.mk.eta,LinearEquiv.symm_apply_apply] using a.join b

abbrev Dual (d n : ℕ) := Bits d ≃ₗ[ZMod 2] WalshSplitSpace n

def Duplex (r : Regime X) {d n : X → ℕ} (u : (i : X) → Dual (d i) (n i)) :=
  ∀ x : (i : X) → Bits (d i), VectorAt r x ↔ SplitAt r (n:=n) (fun i => u i (x i))

theorem half_iff (x : (i : X) → Bits (m i+1+n i))
    (hm : r.Has (fun i => tally (m i))) (hn : r.Has (fun i => tally (n i)))
    (j : (i : X) → Fin (m i+1)) (hj : r.Has (fun i => tally (j i).val))
    (u : (i : X) → Dual (d i) (n i)) (hu : Duplex r u) :
    VectorAt r x ↔ VectorAt r (n:=d) (fun i => (u i).symm
      (x i (Fin.castAdd _ (j i)),fun a => x i (Fin.natAdd (m i+1) a))) ∧
      VectorAt r (n:=m) (fun i t => x i (Fin.castAdd _ ((j i).succAbove t))) := by
  rw [parts_iff (n:=fun i => m i+1) (m:=n) x (tallySum (b:=fun _ => 1) hm (Regime.fixed _)) hn,hu]
  simp only [LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a.get (k:=j) hj,b⟩,a.remove (j:=j) hm hj⟩
  · rintro ⟨⟨h,b⟩,t⟩
    refine ⟨?_,b⟩
    have g := t.insert (j:=j) h hm hj
    let y i := (splitBits (m i+1) (n i) (x i)).1
    have eq (i : X) : (j i).insertNth (α:=fun _ => ZMod 2) (y i (j i)) (fun z => y i ((j i).succAbove z)) = y i := by
      exact Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
    change VectorAt r (n:=fun i => m i+1) (fun i => (j i).insertNth (α:=fun _ => ZMod 2)
      (y i (j i)) (fun z => y i ((j i).succAbove z))) at g
    simp only [eq] at g
    exact g

abbrev Physical (d m : ℕ) := ((Fin 1 → Bits d) × (Fin 1 → Bits d)) × EndpointDigitPairs (Fin 1) (Fin m) (ZMod 2)

def PhysicalAt (r : Regime X) {d m : X → ℕ} (z : (i : X) → Physical (d i) (m i)) :=
  (VectorAt r (n:=d) (fun i => (z i).1.1 0) ∧ VectorAt r (n:=m) (fun i => (z i).2.1 0)) ∧
  (VectorAt r (n:=d) (fun i => (z i).1.2 0) ∧ VectorAt r (n:=m) (fun i => (z i).2.2 0))

theorem physical_iff (x : (i : X) → Bits (Arity (m i+1) (n i)))
    (hm : r.Has (fun i => tally (m i))) (hn : r.Has (fun i => tally (n i)))
    (j : (i : X) → Fin (m i+1)) (hj : r.Has (fun i => tally (j i).val))
    (u v : (i : X) → Dual (d i) (n i)) (hu : Duplex r u) (hv : Duplex r v) :
    VectorAt r x ↔ PhysicalAt r (d:=d) (m:=m) (fun i => physicalLinear (j i) (u i) (v i) (x i)) := by
  have len := tallySum (a:=fun i => m i+1) (b:=n) (tallySum (b:=fun _ => 1) hm (Regime.fixed _)) hn
  rw [parts_iff (n:=fun i => m i+1+n i) (m:=fun i => m i+1+n i) x len len]
  exact and_congr (half_iff _ hm hn j hj u hu) (half_iff _ hm hn j hj v hv)

#print axioms physical_iff
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
