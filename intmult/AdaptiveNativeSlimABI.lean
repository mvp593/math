/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFourierRequest
import AdaptiveNativeAstraSolveGate
import AdaptiveNativeSlimCheck
import AdaptiveNativeSlimLift

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)

abbrev thin := B.R / B.m ^ 3
abbrev Sheet := Fin B.span → Fin B.S → Checks

def spatial (x : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) (i : Fin B.R) :=
  B.block hn x i r d

def form (x y : Fin n → ZMod p) : B.Sheet := fun r d =>
  AstraSolve.forward ((AstraSolve.Setup.context p B.m,tally B.m),
    residueBuffer (B.spatial hn x r d),residueBuffer (B.spatial hn y r d))

def inCheck (p : ℕ) (a : B.Sheet) : B.Sheet := fun r =>
  inward (AstraSolve.Setup.context p B.m).1.1 B.thin B.swaps.ops (a r)

def decode (p : ℕ) (a : B.Sheet) : B.Sheet := fun r d =>
  recover ((AstraSolve.Setup.context p B.m,signs (B.swaps.sign d)),a r d)

def outCheck (p : ℕ) (a : B.Sheet) : B.Sheet := fun r =>
  outward (AstraSolve.Setup.context p B.m).1.1 B.thin B.swaps.ops (a r)

def deposit (p : ℕ) (a : B.Sheet) : B.Sheet := fun r d =>
  finish ((AstraSolve.Setup.context p B.m,tally B.m),a r d)

def slim (px x : Fin n → ZMod p) : B.Sheet :=
  B.deposit p (B.outCheck p (B.decode p (B.inCheck p (B.form hn px x))))

variable (g : Generated p B.m)
def H := repairCheck (g.P.point (r := B.R)) B.thin

def unpack (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :=
  pairVec g.P.d g.P.α B.thin (a r d)

#print axioms slim
#print axioms unpack
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
