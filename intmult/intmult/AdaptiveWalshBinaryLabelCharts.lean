/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshKernelFactorization

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

private abbrev F₂ := ZMod 2

abbrev WalshSplitSpace (n : ℕ) := F₂ × (Fin n → F₂)

def walshTailDot {n : ℕ} (u z : Fin n → F₂) : F₂ :=
  ∑ i, u i * z i

def walshSplitDot {n : ℕ} (x y : WalshSplitSpace n) : F₂ :=
  x.1 * y.1 + walshTailDot x.2 y.2

private theorem walshTailDot_add {n : ℕ} (u z w : Fin n → F₂) :
    walshTailDot u (z + w) = walshTailDot u z + walshTailDot u w := by
  simp [walshTailDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem walshTailDot_smul {n : ℕ} (u z : Fin n → F₂) (a : F₂) :
    walshTailDot u (a • z) = a * walshTailDot u z := by
  simp [walshTailDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The head update is a binary linear involution. -/
def walshHeadShear {n : ℕ} (u : Fin n → F₂) : WalshSplitSpace n ≃ₗ[F₂] WalshSplitSpace n :=
  let step (x : WalshSplitSpace n) := (x.1 + walshTailDot u x.2, x.2)
  have inv (x : WalshSplitSpace n) : step (step x) = x :=
    Prod.ext (by change x.1 + walshTailDot u x.2 + walshTailDot u x.2 = x.1
                 rw [add_assoc, ZModModule.add_self, add_zero]) rfl
  { toFun := step
    invFun := step
    left_inv := inv
    right_inv := inv
    map_add' := fun x y => Prod.ext (by
      change x.1 + y.1 + walshTailDot u (x.2 + y.2) =
        x.1 + walshTailDot u x.2 + (y.1 + walshTailDot u y.2)
      rw [walshTailDot_add]
      abel) rfl
    map_smul' := fun a x => Prod.ext (by
      change a * x.1 + walshTailDot u (a • x.2) = a * (x.1 + walshTailDot u x.2)
      rw [walshTailDot_smul, mul_add]) rfl }

/-- The transposed update is also a binary linear involution. -/
def walshTailShear {n : ℕ} (u : Fin n → F₂) : WalshSplitSpace n ≃ₗ[F₂] WalshSplitSpace n :=
  let step (x : WalshSplitSpace n) := (x.1, fun i => x.2 i + x.1 * u i)
  have inv (x : WalshSplitSpace n) : step (step x) = x :=
    Prod.ext rfl (funext fun i => by
      change x.2 i + x.1 * u i + x.1 * u i = x.2 i
      rw [add_assoc, ZModModule.add_self, add_zero])
  { toFun := step
    invFun := step
    left_inv := inv
    right_inv := inv
    map_add' := fun x y => Prod.ext rfl (funext fun i => by
      change x.2 i + y.2 i + (x.1 + y.1) * u i = x.2 i + x.1 * u i + (y.2 i + y.1 * u i)
      ring)
    map_smul' := fun a x => Prod.ext rfl (funext fun i => by
      change a * x.2 i + (a * x.1) * u i = a * (x.2 i + x.1 * u i)
      ring) }

private theorem walshSplitDot_comm {n : ℕ} (x y : WalshSplitSpace n) :
    walshSplitDot x y = walshSplitDot y x := by
  simp [walshSplitDot, walshTailDot, mul_comm]

private theorem walshShears_pair {n : ℕ} (u : Fin n → F₂) (x y : WalshSplitSpace n) :
    walshSplitDot (walshHeadShear u x) (walshTailShear u y) = walshSplitDot x y := by
  change (x.1 + walshTailDot u x.2) * y.1 +
    walshTailDot x.2 (y.2 + y.1 • u) = x.1 * y.1 + walshTailDot x.2 y.2
  rw [walshTailDot_add, walshTailDot_smul, add_mul]
  have h : walshTailDot x.2 u = walshTailDot u x.2 := by simp [walshTailDot, mul_comm]
  rw [h, mul_comm y.1 (walshTailDot u x.2)]
  calc
    _ = x.1 * y.1 + walshTailDot x.2 y.2 +
        (walshTailDot u x.2 * y.1 + walshTailDot u x.2 * y.1) := by abel
    _ = _ := by rw [ZModModule.add_self, add_zero]

def walshFirstLabelChart {n : ℕ} (u : Fin n → F₂) : WalshSplitSpace n ≃ₗ[F₂] WalshSplitSpace n :=
  (walshHeadShear u).trans (walshTailShear u)

def walshSecondLabelChart {n : ℕ} (u : Fin n → F₂) : WalshSplitSpace n ≃ₗ[F₂] WalshSplitSpace n :=
  (walshTailShear u).trans (walshHeadShear u)

theorem walshLabelCharts_pair {n : ℕ} (u : Fin n → F₂) (x y : WalshSplitSpace n) :
    walshSplitDot (walshFirstLabelChart u x) (walshSecondLabelChart u y) = walshSplitDot x y := by
  change walshSplitDot (walshTailShear u (walshHeadShear u x))
    (walshHeadShear u (walshTailShear u y)) = _
  rw [walshSplitDot_comm, walshShears_pair, walshSplitDot_comm _ (walshHeadShear u x), walshShears_pair]

theorem walshLabelCharts_coordinate {n : ℕ} (u : Fin n → F₂) (hu : walshTailDot u u = 0)
    (x : WalshSplitSpace n) :
    (walshFirstLabelChart u x).1 = walshSplitDot (1, u) x ∧
      (walshSecondLabelChart u x).1 = walshSplitDot (1, u) x := by
  change x.1 + walshTailDot u x.2 = 1 * x.1 + walshTailDot u x.2 ∧
    x.1 + walshTailDot u (x.2 + x.1 • u) = 1 * x.1 + walshTailDot u x.2
  simp [walshTailDot_add, walshTailDot_smul, hu]

theorem walshLabelCharts_vector {n : ℕ} (u : Fin n → F₂) (hu : walshTailDot u u = 0) :
    walshFirstLabelChart u (1, u) = (1, 0) ∧ walshSecondLabelChart u (1, u) = (1, 0) := by
  constructor
  · apply Prod.ext
    · change 1 + walshTailDot u u = 1
      rw [hu, add_zero]
    · funext i
      change u i + (1 + walshTailDot u u) * u i = 0
      rw [hu, add_zero, one_mul, ZModModule.add_self]
  · have hz : u + (1 : F₂) • u = 0 := by rw [one_smul, ZModModule.add_self]
    apply Prod.ext
    · change 1 + walshTailDot u (u + (1 : F₂) • u) = 1
      rw [hz]
      simp [walshTailDot]
    · exact hz

private abbrev walshDictionarySize (m b : ℕ) := 1 + 2 * m * 2 ^ b

private def walshDictionarySuccessor (m b : ℕ) :
    Fin (walshDictionarySize m b) ≃ Fin ((walshDictionarySize m b - 1) + 1) :=
  finCongr (by dsimp [walshDictionarySize]; omega)

private def walshGeometrySplit (m b : ℕ) :
    (Fin (walshDictionarySize m b) → F₂) ≃ₗ[F₂] WalshSplitSpace (walshDictionarySize m b - 1) :=
  (LinearEquiv.piCongrLeft' F₂ (fun _ => F₂) (walshDictionarySuccessor m b)).trans
    (Fin.consLinearEquiv F₂ (fun _ => F₂)).symm

private theorem walshGeometrySplit_form (m b : ℕ) (x y : (walshRoutingGeometry m b).Space) :
    walshSplitDot (walshGeometrySplit m b x) (walshGeometrySplit m b y) =
      (walshRoutingGeometry m b).form x y := by
  have bridge (x y : Fin (walshDictionarySize m b) → F₂) :
      walshSplitDot (walshGeometrySplit m b x) (walshGeometrySplit m b y) =
        Matrix.toBilin' (1 : Matrix (Fin (walshDictionarySize m b))
          (Fin (walshDictionarySize m b)) F₂) x y := by
    let e := walshDictionarySuccessor m b
    change x (e.symm 0) * y (e.symm 0) +
      (∑ i : Fin (walshDictionarySize m b - 1), x (e.symm i.succ) * y (e.symm i.succ)) = _
    rw [← Fin.sum_univ_succ (fun i => x (e.symm i) * y (e.symm i)),
      e.symm.sum_comp (fun i => x i * y i)]
    simp [Matrix.toBilin'_apply', dotProduct]
  exact bridge x y

private theorem walshGeometrySplit_head (m b : ℕ) (v : BitLabel (2 * m) b) :
    (walshGeometrySplit m b ((walshRoutingGeometry m b).vector v)).1 = 1 := by
  rfl

def walshGeneratedLabelMaps (m b : ℕ) (v : BitLabel (2 * m) b) :=
  let e := walshGeometrySplit m b
  let u := (e (walshRoutingFeature fun i => walshLetterIndex b (v i))).2
  (e.trans (walshFirstLabelChart u), e.trans (walshSecondLabelChart u))

/-- The generated binary shears give a pair of dual charts for the actual
dictionary, with the label's direction in the leading coordinate. -/
noncomputable def walshGeneratedLabelCharts (m b : ℕ) (v : BitLabel (2 * m) b) :
    (walshRoutingGeometry m b).LabelCharts v := by
  let G := walshRoutingGeometry m b
  let e := walshGeometrySplit m b
  let u := (e (walshRoutingFeature fun i => walshLetterIndex b (v i))).2
  have hv : e (G.vector v) = (1, u) := Prod.ext (walshGeometrySplit_head m b v) rfl
  have hu : walshTailDot u u = 0 := by
    have h := walshGeometrySplit_form m b (G.vector v) (G.vector v)
    change walshSplitDot (e (G.vector v)) (e (G.vector v)) = G.form (G.vector v) (G.vector v) at h
    rw [hv, G.vector_self] at h
    exact add_left_cancel (show (1 : F₂) + walshTailDot u u = 1 + 0 by
      simpa only [walshSplitDot, one_mul, add_zero] using h)
  refine ⟨(walshGeneratedLabelMaps m b v).1, (walshGeneratedLabelMaps m b v).2, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := walshLabelCharts_coordinate u hu (e x)
    rw [← hv, walshGeometrySplit_form] at h
    exact h
  · change walshFirstLabelChart u (e (G.vector v)) = _
    rw [hv]
    exact (walshLabelCharts_vector u hu).1
  · change walshSecondLabelChart u (e (G.vector v)) = _
    rw [hv]
    exact (walshLabelCharts_vector u hu).2
  · intro x y
    have h := walshLabelCharts_pair u (e x) (e y)
    rw [walshGeometrySplit_form] at h
    exact h.symm

/-- The physical address change for the query uses the generated charts
on its two common halves and leaves its spectator axes in place. -/
def walshGeneratedChargedChart (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :=
  BinaryQuery.physicalLinear j (walshGeneratedLabelMaps m b v).1 (walshGeneratedLabelMaps m b v).2

theorem walshGeneratedChargedChart_query (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :
    let G := walshRoutingGeometry m b
    BinaryQuery.query (u := G.D - 1) j =
      (primeCommonKernel KernelNormalization.binaryRoot G.form 1 G.D).submatrix
        (walshGeneratedChargedChart m b p j v) (walshGeneratedChargedChart m b p j v) := by
  intro G
  have hD : (walshRoutingGeometry m b).D - 1 + 1 = (walshRoutingGeometry m b).D := by
    change (1 + 2 * m * 2 ^ b) - 1 + 1 = 1 + 2 * m * 2 ^ b
    omega
  let c := walshGeneratedLabelCharts m b v
  change _ = (primeCommonKernel KernelNormalization.binaryRoot G.form 1 G.D).submatrix
    (BinaryQuery.physicalLinear j c.first c.second) (BinaryQuery.physicalLinear j c.first c.second)
  simpa only [hD] using
    BinaryQuery.physical_query_linear j G.form c.first c.second c.pair

#print axioms walshLabelCharts_pair
#print axioms walshGeneratedLabelCharts
#print axioms walshGeneratedChargedChart_query

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
