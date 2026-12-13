/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilScalar
import AdaptiveNativePencilLayout
import AdaptiveCountPredictor

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier

/-- Balanced coefficient extraction. The zero grade is a scalar, so no
identity stage is appended to a positive degree product. -/
def join (u v : Formula) := Formula.sum 0 (max u.stageLen v.stageLen) u v

def collect (a : List Formula) := a.foldr join (.leaf [])

def piece (i j : ℕ) (u v : Formula) :=
  if i = 0 then v else if j = 0 then u else prod u v

def elem : ℕ → List Formula → ℕ → Formula
  | 0, a, i => if i = 0 then .leaf [(0,1)] else if i = 1 then a.headD (.leaf []) else .leaf []
  | n+1, a, i =>
    if i = 0 then .leaf [(0,1)] else
    collect ((List.range (i+1)).map fun j =>
      piece j (i-j) (elem n (a.take (a.length/2)) j) (elem n (a.drop (a.length/2)) (i-j)))

/-- Query j+1 names the indicator (1-Qⱼ)/2. The shift complements it. -/
def indicator (j : ℕ) (b : ZMod 2) : Formula :=
  if b = 0 then .leaf [(j+1,1)] else .leaf [(0,1),(j+1,-1)]

def indicators {m : ℕ} (β : Fin m → ZMod 2) := List.ofFn fun i => indicator i.val (β i)

def window (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g : ℕ) : Formula :=
  scale ((-1 : ℤ)^phase.val) (collect ((List.range (g+1)).map fun i =>
    scale ((-2 : ℤ)^i) (collect ((List.range (i+1)).map fun j =>
      scale (signedBinomial (-start) (i-j)) (elem n a j)))))

#print axioms window
end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
