/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraStroke
import AdaptiveNativeAstraChartPaid

/-! Actual Stroke ABI. The data, labels, selectors and number of jobs may
vary even at equal packet and stage. Calls are the ordered physical
requests consumed by the plate and program meters. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

namespace Score
variable {A : Score (WidePacket cutoff)} {D : Radices cutoff parameter}

def visits (p : Stroke A → Plates D) : Visits D (fun u : Stroke A => u.i) where
  rows u := (p u).rows u.i
  bound u := (p u).bound u.i

theorem platesRibbon (p : Stroke A → Plates D) (e : ℕ) :
    Ribbon (fun u : Stroke A => ReadyMint.budget parameter e u.i)
      (fun u => (D.context u.i,(p u).raw.get u.i))
      (fun u => (p u).target.get u.i) (fun u => (p u).calls u.i) :=
  (visits p).ribbon e

#print axioms platesRibbon
end Score

namespace ReadyMint
variable (H : Ready cutoff parameter)

theorem strokeRibbon (p : Score.Stroke (score H) → Plates H.clock.radices) (e : ℕ) :
    Ribbon (fun u : Score.Stroke (score H) => budget parameter e u.i)
      (fun u => ((score H).context u.i,(p u).raw.get u.i))
      (fun u => (p u).target.get u.i) (fun u => (p u).calls u.i) :=
  Score.platesRibbon p e

theorem programRibbon (p : Score.Stroke (score H) → Program H) (e : ℕ) :
    Ribbon (fun u : Score.Stroke (score H) => budget parameter e u.i)
      (fun u => ((score H).context u.i,((p u).rows u.i).map (Program.addresses u.i)))
      (fun u => (p u).target.get u.i) (fun u => (p u).plates.calls u.i) := by
  have h := strokeRibbon H (fun u => (p u).plates) e
  simp_rw [Program.raw_eq] at h
  exact h

#print axioms strokeRibbon
#print axioms programRibbon
end ReadyMint
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
