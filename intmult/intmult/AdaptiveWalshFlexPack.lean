/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDuplex

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private packPair axes_split from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {r : Regime X} {d m n a : X → ℕ} {P : X → Parent}

def resize {n a : ℕ} (e : n = a) : Bits n ≃ₗ[ZMod 2] Bits a := e ▸ LinearEquiv.refl _ (Bits n)

theorem resize_iff (e : ∀ i, n i = a i) (x : (i : X) → Bits (n i)) :
    VectorAt r x ↔ VectorAt r (n:=a) (fun i => resize (e i) (x i)) := by
  obtain rfl := funext e
  rfl

abbrev Coordinates (n d m : ℕ) := Bits n ≃ₗ[ZMod 2] Physical d m

def Available (r : Regime X) {n d m : X → ℕ} (c : (i : X) → Coordinates (n i) (d i) (m i)) :=
  ∀ x : (i : X) → Bits (n i), VectorAt r x ↔ PhysicalAt r (d:=d) (m:=m) (fun i => c i (x i))

def pair (d : ℕ) (out : Bool) :=
  if out then (LinearEquiv.prodComm (ZMod 2) _ _).trans (packPair d) else packPair d

def packed (d m : ℕ) (out : Bool) : Coordinates (d+d+(m+m)) d m :=
  (splitBits (d+d) (m+m)).trans ((pair d out).symm.prodCongr (packPair m).symm)

theorem packed_at (hd : r.Has (fun i => tally (d i))) (hm : r.Has (fun i => tally (m i))) (out : Bool) :
    Available r (n:=fun i => d i+d i+(m i+m i)) (d:=d) (m:=m) (fun i => packed (d i) (m i) out) := by
  intro x
  rw [parts_iff (n:=fun i => d i+d i) (m:=fun i => m i+m i) x (tallySum hd hd) (tallySum hm hm),
    parts_iff (n:=d) (m:=d) _ hd hd,parts_iff (n:=m) (m:=m) _ hm hm]
  cases out with
  | false => exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  | true => exact ⟨fun h => ⟨⟨h.1.2,h.2.1⟩,h.1.1,h.2.2⟩,fun h => ⟨⟨h.2.1,h.1.1⟩,h.1.2,h.2.2⟩⟩

abbrev LocalChart (k : ℕ) := Coordinates (A k) (extentD k) (p k)

def inside (k : ℕ) (out : Bool) : LocalChart k :=
  (resize ((axes_eq k).symm.trans (axes_split (walshHalfLabels k) (walshAlphabetExponent k) (p k)))).trans
    (packed (extentD k) (p k) out)

def outside {k : ℕ} (j : Fin (p k+1)) (v : WalshFilmLabel k) : LocalChart k :=
  (resize (axes_eq k).symm).trans (walshGeneratedChargedChart _ _ _ j v)

def Realized (r : Regime X) (P : X → Parent) (c : (i : X) → LocalChart (P i).k) :=
  Available r (n:=fun i => A (P i).k) (d:=fun i => extentD (P i).k) (m:=fun i => p (P i).k) c

theorem inside_at (b : Environment r P) (out : Bool) : Realized r P (fun i => inside (P i).k out) := by
  intro x
  obtain ⟨hm,_,hd⟩ := sizes b
  exact (resize_iff (r:=r) (n:=fun i => A (P i).k) (a:=fun i => extentD (P i).k+extentD (P i).k+(p (P i).k+p (P i).k))
    (fun i => (axes_eq (P i).k).symm.trans (axes_split _ _ _)) x).trans
      (packed_at (d:=fun i => extentD (P i).k) (m:=fun i => p (P i).k) hd hm out _)

theorem outside_at (b : Environment r P) (j : (i : X) → Fin (p (P i).k+1)) (v : (i : X) → WalshFilmLabel (P i).k)
    (hj : r.Has (fun i => tally (j i).val)) (hv : r.Has (fun i => Gather.key (v i))) :
    Realized r P (fun i => outside (k:=(P i).k) (j i) (v i)) := by
  intro x
  exact (resize_iff (r:=r) (n:=fun i => A (P i).k) (a:=fun i => axesD (P i).k)
    (fun i => (axes_eq (P i).k).symm) x).trans (charged_iff b j v hj hv _)

#print axioms inside_at
#print axioms outside_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
