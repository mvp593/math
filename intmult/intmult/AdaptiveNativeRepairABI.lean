/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFieldFlip
import AdaptiveNativeLabelNormalize
import AdaptiveNativeFieldShape
import AdaptiveNativeTermZero

namespace AdaptiveTape.NativeLabelWire.Repair
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeFieldScan NativeLiveFieldStep NativeFieldZmod
open NativePairLoop.Path (zeroLike)
noncomputable section

/-- Banks in field coordinates, before the two final signed passes.
No pointer to the changed payload is present in this command input. -/
structure Data where
  p : Word
  half : Word
  px : Buffer
  cube : Buffer
  pz : Buffer
  fz : Buffer
  w : ℕ
  prime : (value p).Prime
  inv : (2 : ZMod (value p)) * wordValZ (value p) half = 1
  hw : 2 ≤ w
  hp : p.length ≤ w
  hh : half.length ≤ w
  len : cube.length = px.length ∧ pz.length = px.length ∧ fz.length = px.length
  one : ∀ x ∈ [px,cube,pz,fz], ∀ r ∈ x, r.length = 1
  short : ∀ x ∈ [px,cube,pz,fz], ∀ r ∈ x, ∀ z ∈ r, z.length ≤ w

namespace Data
variable (a : Data)
def wire := (a.p,a.half,a.px,a.cube,a.pz,a.fz)
def first : LiveFieldStreamInput := (a.p,[true,true],zeroLike a.px,a.px,a.cube)
def middle := liveFieldStream a.first
def second : LiveFieldStreamInput := (a.p,a.half,a.fz,a.middle,a.pz)
def result := liveFieldStream a.second
def cost (d : ℕ) := (a.px.length+1)*(1+a.w+2)^d

def atZ (x : Buffer) (i : ℕ) := wordValZ (value a.p) ((x[i]?.getD [])[0]?.getD [])
def corrected (i : ℕ) := a.atZ a.fz i + wordValZ (value a.p) a.half *
  (3*a.atZ a.px i - a.atZ a.cube i) - a.atZ a.pz i

def Represents (bs : List Bool) := a.px.length = bs.length ∧
  ∀ i : Fin bs.length, a.corrected i.val = (digit bs[i.val] : ZMod (value a.p))
end Data
end
end AdaptiveTape.NativeLabelWire.Repair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
