/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleFormula
import AdaptiveNativeBasisAdvance
import AdaptiveNativeBasisLift
import AdaptiveNativeSitePhase

/-! Column coordinates in the reindexed tensor basis of a sum node. -/
namespace AdaptiveTape.NativeMatch.SumNode
open NativeCycle NativeSite NativeLarge
open scoped TensorProduct
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {p h b m n d : ℕ} [Fact p.Prime] [NeZero b]

/-- Pack two clocks and the phase and child coordinates in physical order. -/
def pack (i j : ZMod b) (k : Fin d) (u : Fin m) (v : Fin n) : Fin (b*b*d*m*n) :=
  clockIndexEquiv b d m n ⟨i,j,k,u,v⟩

theorem pack_val (i j : ZMod b) (k : Fin d) (u : Fin m) (v : Fin n) :
    (pack i j k u v).val = (((i.val*d + k.val)*b + j.val)*m + u.val)*n + v.val :=
  clockIndexEquiv_val b d m n ⟨i,j,k,u,v⟩

theorem pack_surj (x : Fin (b*b*d*m*n)) :
    ∃ (i j : ZMod b) (k : Fin d) (u : Fin m) (v : Fin n), pack i j k u v = x := by
  obtain ⟨⟨i,j,k,u,v⟩,hx⟩ := (clockIndexEquiv b d m n).surjective x
  exact ⟨i,j,k,u,v,hx⟩

abbrev PairSpace (p m n : ℕ) [Fact p.Prime] := Vec p m ⊗[ZMod p] Vec p n
abbrev PhaseSpace (p h m n : ℕ) [Fact p.Prime] :=
  CycloRing h p ⊗[ZMod p] PairSpace p m n

/-- Precisely the basis used for conjugating the sum list. -/
def sumBasis (p b h m n : ℕ) [Fact p.Prime] [NeZero b] :=
  (clockTensorBasis (b := b) (cyclotomicBasis h p)
    (Pi.basisFun (ZMod p) (Fin m)) (Pi.basisFun (ZMod p) (Fin n))).reindex
      (clockIndexEquiv b h.totient m n)

/-- Insert a single clock row and express it in the packed basis. -/
def row (p h m n : ℕ) [Fact p.Prime] (i j : ZMod b) :
    PhaseSpace p h m n →ₗ[ZMod p] Vec p (b*b*h.totient*m*n) :=
  (sumBasis p b h m n).equivFun.toLinearMap ∘ₗ
    (LinearMap.single (ZMod p) (fun _ => ZMod b → PhaseSpace p h m n) i) ∘ₗ
    LinearMap.single (ZMod p) (fun _ => PhaseSpace p h m n) j

omit [NeZero b] in
theorem coords_single (B : Module.Basis (Fin m) (ZMod p) (ClockRows b (PhaseSpace p h d n)))
    (a : Fin m) : B.equivFun (B a) = Pi.single a 1 := by
  funext c
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

theorem row_basis (i j : ZMod b) (k : Fin h.totient) (u : Fin m) (v : Fin n) :
    row p h m n i j
      (cyclotomicBasis h p k ⊗ₜ[ZMod p]
        ((Pi.single u (1 : ZMod p) : Vec p m) ⊗ₜ[ZMod p] (Pi.single v (1 : ZMod p) : Vec p n))) =
    Pi.single (pack i j k u v) 1 := by
  rw [← coords_single (sumBasis p b h m n)]
  unfold sumBasis pack
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, clockTensorBasis_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

private theorem vec_expansion (y : Vec p m) :
    y = ∑ t, y t • (Pi.single t (1 : ZMod p) : Vec p m) := by
  funext k
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem row_left (i j : ZMod b) (k : Fin h.totient) (y : Vec p m) (v : Fin n) :
    row p h m n i j (cyclotomicBasis h p k ⊗ₜ[ZMod p]
      (y ⊗ₜ[ZMod p] (Pi.single v (1 : ZMod p) : Vec p n))) =
      ∑ u, y u • (Pi.single (pack i j k u v) (1 : ZMod p) : Vec p _) := by
  conv_lhs => rw [vec_expansion y]
  rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, row_basis]

theorem row_right (i j : ZMod b) (k : Fin h.totient) (u : Fin m) (y : Vec p n) :
    row p h m n i j (cyclotomicBasis h p k ⊗ₜ[ZMod p]
      ((Pi.single u (1 : ZMod p) : Vec p m) ⊗ₜ[ZMod p] y)) =
      ∑ v, y v • (Pi.single (pack i j k u v) (1 : ZMod p) : Vec p _) := by
  conv_lhs => rw [vec_expansion y]
  rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, row_basis]

theorem row_phase_right (hh : 0 < h) (i j : ZMod b) (k : Fin h.totient)
    (u : Fin m) (y : Vec p n) :
    row p h m n i j ((cycloRoot h p ^ i.val) • (cyclotomicBasis h p k ⊗ₜ[ZMod p]
      ((Pi.single u (1 : ZMod p) : Vec p m) ⊗ₜ[ZMod p] y))) =
      ∑ k', phaseMatrix (p := p) hh i.val k' k •
        ∑ v, y v • (Pi.single (pack i j k' u v) (1 : ZMod p) : Vec p _) := by
  have hpow : (cycloRoot h p ^ i.val) • cyclotomicBasis h p k =
      ∑ k', phaseMatrix (p := p) hh i.val k' k • cyclotomicBasis h p k' := by
    simp only [cyclotomicBasis_apply, smul_eq_mul, cycloRoot, ← pow_add]
    exact eq_sum_smul_root_pow hh ((cyclotomicRoot h p) ^ (i.val + k.val))
  rw [TensorProduct.smul_tmul', hpow, TensorProduct.sum_tmul, map_sum]
  apply Finset.sum_congr rfl
  intro k' _
  rw [← TensorProduct.smul_tmul', map_smul, row_right]

#print axioms row_left
#print axioms row_phase_right
end
end AdaptiveTape.NativeMatch.SumNode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
