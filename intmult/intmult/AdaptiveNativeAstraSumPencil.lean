/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSumBasis

/-! Explicit action of one conjugated sum-pencil stage on a basis vector. -/
namespace AdaptiveTape.NativeMatch.SumNode
open NativeCycle NativeSite NativeLarge
open scoped TensorProduct
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000

variable {p h b m n s t : ℕ} [Fact p.Prime] [NeZero b]

/- Identity padding is preserved both by the child tensor action and by scalar extension. -/
omit [NeZero b] in
private theorem lifted_stages {M N : Type} [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup N] [Module (ZMod p) N]
    (T : Module.End (ZMod p) M →ₐ[ZMod p] Module.End (ZMod p) N)
    (l : List (Module.End (ZMod p) M)) (i : ZMod b) :
    stages ((l.map T).map fun f => LinearMap.baseChange (CycloRing h p) f) i =
      LinearMap.baseChange (CycloRing h p) (T (stages l i)) := by
  simp only [stages, List.getElem?_map]
  cases l[i.val]? <;> simp [LinearMap.baseChange_one]

/-- The single operator that is replicated `b` times before conjugation. -/
def raw (p h b m n : ℕ) [Fact p.Prime]
    (l : List (Module.End (ZMod p) (Vec p m))) (r : List (Module.End (ZMod p) (Vec p n))) :
    Module.End (CycloRing h p) (ClockRows b (PhaseSpace p h m n)) :=
  leftAdvance (fun i => LinearMap.baseChange (CycloRing h p)
    (leftTensorEnd (N := Vec p n) (stages l i))) +
  rightAdvance (cycloRoot h p) (fun j => LinearMap.baseChange (CycloRing h p)
    (rightTensorEnd (M := Vec p m) (stages r j)))

theorem raw_column (l : List (Module.End (ZMod p) (Vec p m)))
    (r : List (Module.End (ZMod p) (Vec p n)))
    (hh : 0 < h) (i j : ZMod b) (k : Fin h.totient) (u : Fin m) (v : Fin n) :
    (conjByEquivFun (sumBasis p b h m n) ((raw p h b m n l r).restrictScalars (ZMod p)))
      (Pi.single (pack i j k u v) 1) =
      (∑ u', stages l i (Pi.single u 1) u' •
        (Pi.single (pack (i+1) j k u' v) (1 : ZMod p) : Vec p _)) +
      ∑ k', phaseMatrix (p := p) hh i.val k' k •
        ∑ v', stages r j (Pi.single v 1) v' •
          (Pi.single (pack i (j+1) k' u v') (1 : ZMod p) : Vec p _) := by
  have hc : ∀ z, (conjByEquivFun (sumBasis p b h m n)
      ((raw p h b m n l r).restrictScalars (ZMod p))) (Pi.single z 1) =
        (sumBasis p b h m n).equivFun (raw p h b m n l r (sumBasis p b h m n z)) := by
    intro z
    rw [← coords_single (sumBasis p b h m n) z, conjByEquivFun_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  rw [hc, raw, LinearMap.add_apply, map_add]
  have hB : sumBasis p b h m n (pack i j k u v) =
      clockTensorBasis (b := b) (cyclotomicBasis h p)
        (Pi.basisFun (ZMod p) (Fin m)) (Pi.basisFun (ZMod p) (Fin n)) ⟨i,j,k,u,v⟩ := by
    unfold sumBasis pack
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [hB, leftAdvance_clockTensorBasis_apply, rightAdvance_clockTensorBasis_apply,
    baseChange_leftTensorEnd_tmul, baseChange_rightTensorEnd_tmul,
    Pi.basisFun_apply, Pi.basisFun_apply]
  exact congrArg₂ (· + ·) (row_left (i+1) j k (stages l i (Pi.single u 1)) v)
    (row_phase_right hh i (j+1) k u (stages r j (Pi.single v 1)))

variable {a c : ZMod p}

theorem sum_op (hb : 0 < b) (hs : s ≤ b) (ht : t ≤ b)
    (l : Pencil p m s a) (r : Pencil p n t c) {z : ℕ} (hz : z < b) :
    (Pencil.sum hb hs ht l r).ops[z]?.getD 1 =
      conjByEquivFun (sumBasis p b (strippedRadix p b) m n)
        ((raw p (strippedRadix p b) b m n l.ops r.ops).restrictScalars (ZMod p)) := by
  let L := leftTensorEnd (R := ZMod p) (M := Vec p m) (N := Vec p n)
  let R := rightTensorEnd (R := ZMod p) (M := Vec p m) (N := Vec p n)
  let B := sumBasis p b (strippedRadix p b) m n
  change ((sumList p b (l.ops.map L) (r.ops.map R)).map (conjByEquivFun B).toAlgHom)[z]?.getD 1 = _
  simp only [sumList, clockList, List.getElem?_map, List.getElem?_replicate, hz, ↓reduceIte,
    Option.map_some, Option.getD_some]
  have eL : stages (b := b)
      ((l.ops.map L).map fun f => LinearMap.baseChange (CycloRing (strippedRadix p b) p) f) =
      fun i => LinearMap.baseChange (CycloRing (strippedRadix p b) p) (L (stages l.ops i)) :=
    funext (lifted_stages L l.ops)
  have eR : stages (b := b)
      ((r.ops.map R).map fun f => LinearMap.baseChange (CycloRing (strippedRadix p b) p) f) =
      fun i => LinearMap.baseChange (CycloRing (strippedRadix p b) p) (R (stages r.ops i)) :=
    funext (lifted_stages R r.ops)
  rw [eL, eR]
  rfl

/-- At every valid outer stage the two children are selected by their own
source clock digits. The right child splits over the columns of `q^i`. -/
theorem pencil_column (hb : 0 < b) (hs : s ≤ b) (ht : t ≤ b)
    (l : Pencil p m s a) (r : Pencil p n t c) {z : ℕ} (hz : z < b)
    (i j : ZMod b) (k : Fin (phaseRadixAt p b)) (u : Fin m) (v : Fin n) :
    ((Pencil.sum hb hs ht l r).ops[z]?.getD 1) (Pi.single (pack i j k u v) 1) =
      (∑ u', stages l.ops i (Pi.single u 1) u' •
        (Pi.single (pack (i+1) j k u' v) (1 : ZMod p) : Vec p _)) +
      ∑ k' : Fin (phaseRadixAt p b), phaseMatrix (p := p) (strippedRadix_pos (Fact.out : p.Prime) hb) i.val k' k •
        ∑ v', stages r.ops j (Pi.single v 1) v' •
          (Pi.single (pack i (j+1) k' u v') (1 : ZMod p) : Vec p _) := by
  rw [sum_op hb hs ht l r hz]
  exact raw_column l.ops r.ops (strippedRadix_pos (Fact.out : p.Prime) hb) i j k u v

#print axioms raw_column
#print axioms sum_op
#print axioms pencil_column
end
end AdaptiveTape.NativeMatch.SumNode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
