/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-! Use polynomial remainder coefficients as the binary shift field's
coordinates, so field elements and shift rows have fixed radix-two indices. -/

namespace AdaptiveTape

open Polynomial OAI.Computability.NearSquareRoot

variable {g : (ZMod 2)[X]}

/-- Every positive binary extension degree has a monic irreducible modulus. -/
theorem exists_binaryShiftModulus (d : ℕ) (hd : d ≠ 0) :
    ∃ g : (ZMod 2)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = d := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 d)
  have hai := IsIntegral.of_finite (ZMod 2) a
  refine ⟨minpoly (ZMod 2) a, minpoly.monic hai, minpoly.irreducible hai, ?_⟩
  rw [← IntermediateField.adjoin.finrank hai, ha, IntermediateField.finrank_top']
  exact GaloisField.finrank 2 hd

/-- The leading coefficient is one and is omitted from the candidate word. -/
def binaryMonicPolynomial (d : ℕ) (lower : Fin d → ZMod 2) : (ZMod 2)[X] :=
  Polynomial.ofFn (d + 1) (Fin.snoc lower 1)

theorem binaryMonicPolynomial_monic (d : ℕ) (lower : Fin d → ZMod 2) :
    (binaryMonicPolynomial d lower).Monic := by
  unfold binaryMonicPolynomial
  apply monic_of_natDegree_le_of_coeff_eq_one d
  · exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos _) _)
  · rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self _)]
    exact Fin.snoc_last _ _

theorem binaryMonicPolynomial_natDegree (d : ℕ) (lower : Fin d → ZMod 2) :
    (binaryMonicPolynomial d lower).natDegree = d := by
  unfold binaryMonicPolynomial
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos _) _)
  · rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self _)]
    change Fin.snoc (α := fun _ => ZMod 2) lower 1 (Fin.last d) ≠ 0
    simp

theorem binaryMonicPolynomial_covers (hg : g.Monic) :
    binaryMonicPolynomial g.natDegree (fun i => g.coeff i.val) = g := by
  ext i
  rcases lt_trichotomy i g.natDegree with h | rfl | h
  · unfold binaryMonicPolynomial
    rw [ofFn_coeff_eq_val_of_lt _ (by omega)]
    exact Fin.snoc_castSucc _ _ ⟨i, h⟩
  · rw [binaryMonicPolynomial, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self _)]
    change Fin.snoc (α := fun _ => ZMod 2) (fun i : Fin g.natDegree => g.coeff i.val)
      1 (Fin.last _) = _
    rw [Fin.snoc_last, coeff_natDegree, hg.leadingCoeff]
  · rw [binaryMonicPolynomial, ofFn_coeff_eq_zero_of_ge _ (by omega),
      coeff_eq_zero_of_natDegree_lt h]

/-- Only monic binary words of positive degree at most half are needed in a
trial-division test. The candidates of each degree `e` fit exactly `e` bits. -/
theorem binaryMonicPolynomial_irreducible_iff (d : ℕ) (hd : 0 < d)
    (lower : Fin d → ZMod 2) :
    Irreducible (binaryMonicPolynomial d lower) ↔
      ∀ e, 0 < e → e ≤ d / 2 → ∀ divisor : Fin e → ZMod 2,
        binaryMonicPolynomial d lower %ₘ binaryMonicPolynomial e divisor ≠ 0 := by
  let p := binaryMonicPolynomial d lower
  have hp := binaryMonicPolynomial_monic d lower
  have hdeg : p.natDegree = d := binaryMonicPolynomial_natDegree d lower
  have hu : ¬ IsUnit p := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  rw [irreducible_iff_lt_natDegree_lt hp.ne_zero hu, hdeg]
  simp only [Finset.mem_Ioc]
  constructor
  · intro h e he hhalf divisor
    have hmon := binaryMonicPolynomial_monic e divisor
    have hbound : 0 < (binaryMonicPolynomial e divisor).natDegree ∧
        (binaryMonicPolynomial e divisor).natDegree ≤ d / 2 := by
      simpa only [binaryMonicPolynomial_natDegree] using And.intro he hhalf
    exact fun hz => h _ hmon hbound ((modByMonic_eq_zero_iff_dvd hmon).mp hz)
  · intro h q hq hbound hdiv
    apply h q.natDegree hbound.1 hbound.2 (fun i => q.coeff i.val)
    rw [binaryMonicPolynomial_covers hq]
    exact (modByMonic_eq_zero_iff_dvd hq).mpr hdiv

noncomputable def shiftFieldCoordinates (hg : g.Monic) :
    AdjoinRoot g ≃ₗ[ZMod 2] (Fin g.natDegree → ZMod 2) :=
  (AdjoinRoot.powerBasisAux' hg).equivFun

theorem shiftFieldCoordinates_apply (hg : g.Monic) (a : AdjoinRoot g) (i : Fin g.natDegree) :
    shiftFieldCoordinates hg a i = (AdjoinRoot.modByMonicHom hg a).coeff i.val := by
  simp only [shiftFieldCoordinates, Module.Basis.equivFun_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]

/-- The index is the binary encoding of the unique polynomial remainder. -/
noncomputable def shiftFieldIndex (hg : g.Monic) : AdjoinRoot g ≃ Fin (2 ^ g.natDegree) :=
  (shiftFieldCoordinates hg).toEquiv.trans (KernelComputableAddress.packSig g.natDegree)

@[instance_reducible]
noncomputable def shiftFieldFintype (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv (Fin (2 ^ g.natDegree)) (shiftFieldIndex hg).symm

theorem shiftFieldCard (hg : g.Monic) :
    letI := shiftFieldFintype hg
    Fintype.card (AdjoinRoot g) = 2 ^ g.natDegree := by
  let := shiftFieldFintype hg
  simpa only [Fintype.card_fin] using Fintype.card_congr (shiftFieldIndex hg)

/-- Project to a selected binary remainder coefficient. -/
noncomputable def shiftFieldProject (hg : g.Monic) (i : Fin g.natDegree) : AdjoinRoot g →+ ZMod 2 :=
  ((LinearMap.proj i).comp (shiftFieldCoordinates hg).toLinearMap).toAddMonoidHom

theorem shiftFieldProject_surjective (hg : g.Monic) (i : Fin g.natDegree) :
    Function.Surjective (shiftFieldProject hg i) := by
  intro z
  exact ⟨(shiftFieldCoordinates hg).symm (fun _ => z),
    congrFun ((shiftFieldCoordinates hg).apply_symm_apply _) i⟩

theorem shiftFieldProject_mk (hg : g.Monic) (i : Fin g.natDegree) (p : (ZMod 2)[X]) :
    shiftFieldProject hg i (AdjoinRoot.mk g p) = (p %ₘ g).coeff i.val := by
  change shiftFieldCoordinates hg (AdjoinRoot.mk g p) i = _
  rw [shiftFieldCoordinates_apply, AdjoinRoot.modByMonicHom_mk]

/-- The row index splits into `v` binary words of the extension degree.
Decode each word to its corresponding coefficient before evaluation. -/
noncomputable def shiftFieldRowOrder (hg : g.Monic) (v : ℕ) :
    Fin ((2 ^ g.natDegree) ^ v) ≃ (Fin v → AdjoinRoot g) :=
  let e : (Fin v → Fin (2 ^ g.natDegree)) ≃ Fin ((2 ^ g.natDegree) ^ v) := finFunctionFinEquiv
  e.symm.trans (Equiv.piCongrRight fun _ => (shiftFieldIndex hg).symm)

/-- Use the first `m` field elements as the distinct evaluation nodes. -/
noncomputable def shiftFieldNodes (hg : g.Monic) {m : ℕ} (hm : m ≤ 2 ^ g.natDegree) :
    Fin m → AdjoinRoot g :=
  fun j => (shiftFieldIndex hg).symm (j.castLE hm)

theorem shiftFieldNodes_injective (hg : g.Monic) {m : ℕ} (hm : m ≤ 2 ^ g.natDegree) :
    Function.Injective (shiftFieldNodes hg hm) := by
  intro i j h
  apply Fin.ext
  exact congrArg (Fin.val : Fin (2 ^ g.natDegree) → ℕ) ((shiftFieldIndex hg).symm.injective h)

/-- A chosen monic irreducible supplies the precise field projection, node
order, and shift order used by the compact Walsh Hermite construction. -/
theorem walshShiftField_setup (k : ℕ) (hg : g.Monic) (hi : Irreducible g)
    (hd : g.natDegree = walshShiftDegree k) :
    letI : Fact (Irreducible g) := ⟨hi⟩
    letI := shiftFieldFintype hg
    ∃ (project : AdjoinRoot g →+ ZMod 2) (node : Fin (walshQueryCount k) → AdjoinRoot g)
      (_row : WalshShiftOrder k (AdjoinRoot g)),
      Fintype.card (AdjoinRoot g) = 2 ^ walshShiftDegree k ∧
      Function.Surjective project ∧ Function.Injective node := by
  have hdegree : 0 < g.natDegree := by
    rw [hd]
    change 0 < Nat.clog 2 (walshQueryCount k)
    rw [walshQueryCount_clog]
    omega
  have hcount : walshQueryCount k ≤ 2 ^ g.natDegree := by
    rw [hd]
    exact Nat.le_pow_clog (by decide) _
  have hrows : walshShiftCount k = (2 ^ g.natDegree) ^ walshShiftMoment k := by
    rw [walshShiftCount, hd]
  refine ⟨shiftFieldProject hg ⟨0, hdegree⟩, shiftFieldNodes hg hcount,
    (finCongr hrows).trans (shiftFieldRowOrder hg _), ?_, shiftFieldProject_surjective _ _,
    shiftFieldNodes_injective _ _⟩
  rw [← hd]
  exact shiftFieldCard hg

end AdaptiveTape

#print axioms AdaptiveTape.shiftFieldProject_mk
#print axioms AdaptiveTape.walshShiftField_setup
#print axioms AdaptiveTape.exists_binaryShiftModulus
#print axioms AdaptiveTape.binaryMonicPolynomial_irreducible_iff
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
