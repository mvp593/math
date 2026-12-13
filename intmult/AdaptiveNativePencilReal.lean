/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleFormula
import AdaptiveNativeSiteCompiler
import AdaptiveNativeCapacity

namespace AdaptiveTape.NativeSite
open NativeLarge NativeCycle NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- Inputs to a stage on one shift slice. P and S are the outer and inner
spectators; k is the number of words of data stored at each key. -/
structure Slice where
  p : ℕ
  prime : p.Prime
  m : ℕ
  arity : 2 ≤ m
  β : Fin m → ZMod 2
  start : ℤ
  P : ℕ
  S : ℕ
  pre : 0 < P
  post : 0 < S
  k : ℕ

namespace Slice
variable (a : Slice)
instance : Fact a.p.Prime := ⟨a.prime⟩

def tree := Formula.predictor a.β a.start (largeG a.m)

def limits : Limits where
  n := a.P * capacity a.m * a.S
  k := a.k
  w := Nat.clog 2 a.p + 1
  b := largeG a.m * largeG a.m
  steps := (largeG a.m * largeG a.m)^2
  p := phrase (Nat.clog 2 a.p + 1) a.p
  hp := (phrase_length _ _).le

theorem modulus : a.p = value a.limits.p := by
  symm
  apply value_phrase
  exact lt_of_le_of_lt (Nat.le_pow_clog (by decide : 1 < 2) a.p)
    (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _))

def layout : Layout a.p a.tree a.limits where
  pre := a.P * padSpectator a.m (largeRadixProd (phaseRadixAt a.p) a.tree)
  post := a.S
  valid := (large_predictor_bounds a.arity a.β a.start).1
  positive := Nat.mul_pos (Nat.mul_pos a.pre (capacity_pos _)) a.post
  count := by
    have H := (capacity_split a.arity a.β a.start (phaseRadixAt_spec a.prime)).2
    rw [Nat.mul_assoc a.P]
    exact congrArg (fun x => a.P * x * a.S) H
  small := by
    have h := (large_predictor_bounds a.arity a.β a.start).2.1
    exact Nat.mul_le_mul h h
  steps := le_rfl
  width := le_rfl

def family (s q : ℕ) (x : Buffer) (hx : Full a.limits x) :=
  a.layout.compiler.family a.tree s q x hx

theorem read (s q : ℕ) (x : Buffer) (hx : Full a.limits x) {w : ℕ} (hw : w < a.k) :
    readFlat a.p (a.family s q x hx).toProgram.out (a.family s q x hx).toProgram.out_full.len w =
      evalPaths (tokAct (M := a.p) a.layout.compiler.emit w) (readFlat a.p x hx.len w)
        (a.tree.paths s q) :=
  family_toProgram_readFlat_eq_evalPaths a.layout.compiler _ _ _ _ hx a.modulus hw

def pencil (sign : Fin a.m → ZMod 2) :=
  realize (affineQuery (signField (K := ZMod a.p) sign)) a.tree a.layout.valid

theorem cycle (h2 : (2 : ZMod a.p) ≠ 0) (sign : Fin a.m → ZMod 2) :
    Cycles (a.pencil sign).ops
      (binaryPredictorValue ((a.start : ZMod 2) - ∑ j, a.β j)
        (shiftedCount sign a.β) a.start (largeG a.m) : ZMod a.p) := by
  rw [← predictor_eval_affine_signField h2 sign a.β a.start (largeG a.m)]
  exact (a.pencil sign).scalar

#print axioms layout
#print axioms read
#print axioms cycle
end Slice
end
end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
