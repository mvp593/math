/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilReal
import AdaptiveNativeCompilerLinear
import AdaptiveNativeCompilerLeaf
import AdaptiveNativeCompilerSum
import AdaptiveNativeCompilerPhase
import AdaptiveNativeCompilerAdvance

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Sum over the actual query banks, including the constant matrix. -/
def action (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p) (f : Formula) (s : ℕ) :
    Module.End (ZMod p) (Vec p l.n) :=
  ∑ q ∈ Finset.range (m+1), Formula.termVal x q •
    evalPathsLinearMap (M := p) a w (f.paths s q)

/-- A single source ordinal; only this column of the matrix is needed. -/
def column {P b S n : ℕ} (hn : P*b*S = n) (u : Fin P) (i : Fin b) (v : Fin S)
    (z : ZMod p) : Vec p n := Pi.single (Fin.cast hn (idx u i v)) z

/-- Application of the small matrix to one column in a long spectator bank. -/
def embed {P b S n : ℕ} (hn : P*b*S = n) (u : Fin P) (v : Fin S) (y : Vec p b) : Vec p n :=
  ∑ i, column hn u i v (y i)

#print axioms action
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
