/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBatch
import AdaptiveNativeAstraFourierRun

/-! Full prediction from the numbered shift tape, on the native label bank. -/
namespace AdaptiveTape.NativeFourier.Batch
open OAI.LinearAlgebra.FiniteFourier NativeGood NativeLarge
noncomputable section
set_option maxHeartbeats 1000000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- A single word per key as in the native residue buffer. -/
def pencil (p : ℕ) [Fact p.Prime] (i : Fin B.R) : NativeSite.Slice where
  p := p
  prime := Fact.out
  m := B.m
  arity := B.arity
  β := shift B.m i
  start := start B.m
  P := B.P
  S := B.S
  pre := B.pre
  post := B.post
  k := 1

/-- Actual source ordinal of a routed positive query. -/
def Q (hn : B.N = n) (j : Fin B.m) (z : Fin n) : Fin n :=
  let u := (B.addr hn).symm z
  let k := finProdFinEquiv.symm u.2
  B.addr hn (u.1,finProdFinEquiv (k.1,B.swaps.Q j k.2))

theorem Q_at (hn : B.N = n) (j : Fin B.m) (i : Fin B.R) (r : Fin B.span) (d : Fin B.S) :
    B.Q hn j (B.addr hn (i,finProdFinEquiv (r,d))) =
      B.addr hn (i,finProdFinEquiv (r,B.swaps.Q j d)) := by
  simp only [Q,Equiv.symm_apply_apply]

theorem Q_involutive (hn : B.N = n) (j : Fin B.m) : Function.Involutive (B.Q hn j) := by
  intro z
  obtain ⟨⟨i,k⟩,rfl⟩ := (B.addr hn).surjective z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [Q_at,Q_at,B.swaps.invol j]

theorem pull_query (hn : B.N = n) (j : Fin B.m) (i : Fin B.R) (x : Fin n → ZMod p) :
    Pencil.query (B.pencil p i) B.swaps (j.val+1) (B.pull hn x i) =
      B.pull hn (fun z => (x z - x (B.Q hn j z)) / 2) i := by
  funext z
  change Fin (B.span * B.S) at z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective z
  change _ = (x _ - x (B.Q hn j (B.addr hn (i,finProdFinEquiv (r,d))))) / 2
  rw [Q_at]
  exact Pencil.query_at (B.pencil p i) B.swaps j (B.pull hn x i) r d

private def composeRows (hn : B.N = n) (F : Fin B.R → Module.End K (B.Row K)) :
    Module.End K (Fin n → K) where
  toFun x := B.push hn fun i => F i (B.pull hn x i)
  map_add' x y := by
    funext z
    let h := (B.addr hn).symm z
    exact congrFun (map_add (F h.1) (B.pull hn x h.1) (B.pull hn y h.1)) h.2
  map_smul' c x := by
    funext z
    let h := (B.addr hn).symm z
    exact congrFun (map_smul (F h.1) c (B.pull hn x h.1)) h.2

def rowPredict (p : ℕ) [Fact p.Prime] (i : Fin B.R) : Module.End (ZMod p) (B.Row (ZMod p)) :=
  Pencil.run (B.pencil p i) B.swaps 0

/-- The compiled native predictor. No Fourier transform, solve, or ideal
scalar multiplication occurs in this definition. -/
def predict (hn : B.N = n) : Module.End (ZMod p) (Fin n → ZMod p) :=
  B.composeRows hn (B.rowPredict p)

theorem pull_predict (hn : B.N = n) (x : Fin n → ZMod p) (i : Fin B.R) :
    B.pull hn (B.predict hn x) i = B.rowPredict p i (B.pull hn x i) :=
  B.pull_push hn (fun k => B.rowPredict p k (B.pull hn x k)) i

theorem T_predict (hn : B.N = n) (two : (2 : ZMod p) ≠ 0)
    (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (B.predict hn x) i = (eigen (B.swaps.sign j.2) i : ZMod p) * B.T hn j x i := by
  rw [T_apply,block,pull_predict]
  exact Pencil.read_run (B.pencil p i) B.swaps 0 two j.1 j.2 (B.pull hn x i)

theorem T_predict_map (hn : B.N = n) (two : (2 : ZMod p) ≠ 0) (ι : ZMod p →+* K)
    (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (ι ∘ B.predict hn x) i = (eigen (B.swaps.sign j.2) i : K) * B.T hn j (ι ∘ x) i := by
  change B.T hn j (ι.toAddMonoidHom ∘ B.predict hn x) i =
    (eigen (B.swaps.sign j.2) i : K) * B.T hn j (ι.toAddMonoidHom ∘ x) i
  rw [T_map,T_map,T_predict _ _ two]
  exact (map_mul ι _ _).trans (congrArg (fun c => c * ι (B.T hn j x i)) (map_intCast ι _))

#print axioms pull_query
#print axioms T_predict_map
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
