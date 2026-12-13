/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraStrokeReady
import AdaptiveNativeAstraTariffPlates
import AdaptiveNativeStrokeJoin
import AdaptiveNativeStrokePrice
import AdaptiveNativePhysicalScore

namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (e : ℕ)

abbrev Index := Score.Stroke (score H)
abbrev rate (u : Index H) := budget parameter e u.i
abbrev initial (u : Index H) := (u.tickets,u.initial)

/-- A uniform layer for arbitrary reached stage data, with its ordered
physical calls and their common per-stroke tariff. -/
def Layer {X Y : Type} [Codec X] [Codec Y] (x : Index H → X) (y : Index H → Y) :=
  ∃ t, Ribbon (rate H e) x y t ∧ (score H).Tariff parameter t

namespace Layer
variable {H e} {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
  {x : Index H → X} {y : Index H → Y} {z : Index H → Z}

theorem seq (a : Layer H e x y) (b : Layer H e y z) : Layer H e x z := by
  obtain ⟨t,r,p⟩ := a
  obtain ⟨u,s,q⟩ := b
  exact ⟨_,StrokeJoin.join r s,p.append q⟩

theorem localPass (a : Pass (rate H e) x y) : Layer H e x y :=
  ⟨_,Ribbon.closed a,Score.tariff_nil⟩

theorem save (a : Layer H e x y) (hold : NativeAstraChart.Fits (rate H e) (fun u => Code.size (z u))) :
    Layer H e (fun u => (x u,z u)) (fun u => (y u,z u)) := by
  obtain ⟨t,r,p⟩ := a
  exact ⟨t,r.keep hold,p⟩

theorem exchange (p : Index H → Program H) : Layer H e
    (fun u => ((score H).context u.i,((p u).rows u.i).map (Program.addresses u.i)))
    (fun u => (p u).target.get u.i) :=
  ⟨_,programRibbon H p e,Score.platesTariff (fun u => (p u).plates) (fun _ => rfl)⟩

theorem finish (h : Layer H e (initial H) Score.Stroke.final) : Plays H e := h

#print axioms seq
#print axioms localPass
#print axioms save
#print axioms exchange
#print axioms finish
end Layer
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
