/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleSystem
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier

private def walshChargedSupport {L : ℕ} (S : Finset (Fin L)) : ChargedSupport L S.card :=
  ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩

private def walshSupportLetters (b : ℕ) {L : ℕ} (S : Finset (Fin L)) :
    Fin ((2 ^ b) ^ S.card) ≃ (↥S → BitLetter b) :=
  (walshTupleIndex (2 ^ b) S.card).symm.trans <|
    (Equiv.piCongrRight fun _ => (walshLetterIndex b).symm).trans <|
      (S.orderIsoOfFin rfl).toEquiv.piCongrLeft' (fun _ => BitLetter b)

private def walshChargedOnSupport {L : ℕ} (b t : ℕ) (S : Finset (Fin L)) :
    List (ChargedRectangle L b t) :=
  if h : S.card ≤ t then
    List.ofFn fun i => ⟨⟨S.card, Nat.lt_succ_of_le h⟩, walshChargedSupport S, walshSupportLetters b S i⟩
  else []

private def walshRectangleSupports (L : ℕ) : List (Finset (Fin L)) :=
  List.ofFn fun i : Fin (2 ^ L) => Finset.univ.filter ((walshLetterIndex L).symm i · = true)

/-- Enumerate each allowed support and then its assignments, with at most
`(2^b)^t` assignments per support. -/
def walshChargedRectangles (L b t : ℕ) : List (ChargedRectangle L b t) :=
  (walshRectangleSupports L).flatMap (walshChargedOnSupport b t)

private theorem walshRectangleSupports_mem {L : ℕ} (S : Finset (Fin L)) :
    S ∈ walshRectangleSupports L := by
  let x (i : Fin L) : Bool := decide (i ∈ S)
  apply List.mem_ofFn.mpr
  refine ⟨walshLetterIndex L x, ?_⟩
  ext i
  simp [x]

private theorem walshChargedOnSupport_mem {L b t : ℕ} (R : ChargedRectangle L b t) :
    R ∈ walshChargedOnSupport b t R.2.1.val := by
  obtain ⟨⟨j, hj⟩, ⟨S, hS⟩, a⟩ := R
  have heq : S.card = j := (Finset.mem_powersetCard.mp hS).2
  subst j
  have hl : S.card ≤ t := Nat.le_of_lt_succ hj
  simp only [walshChargedOnSupport, dite_eq_left hl, List.mem_ofFn]
  refine ⟨(walshSupportLetters b S).symm a, ?_⟩
  rw [(walshSupportLetters b S).apply_symm_apply]
  rfl

theorem walshChargedRectangles_mem {L b t : ℕ} (R : ChargedRectangle L b t) :
    R ∈ walshChargedRectangles L b t := by
  exact List.mem_flatMap.mpr ⟨R.2.1.val, walshRectangleSupports_mem _, walshChargedOnSupport_mem R⟩

private theorem walshChargedOnSupport_support {L b t : ℕ} {S : Finset (Fin L)}
    {R : ChargedRectangle L b t} (h : R ∈ walshChargedOnSupport b t S) :
    R.2.1.val = S := by
  unfold walshChargedOnSupport at h
  split at h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    rfl
  · simp at h

private theorem walshChargedOnSupport_nodup {L : ℕ} (b t : ℕ) (S : Finset (Fin L)) :
    (walshChargedOnSupport b t S).Nodup := by
  unfold walshChargedOnSupport
  split
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    have hinner := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact (walshSupportLetters b S).injective (eq_of_heq (Sigma.mk.inj_iff.mp hinner).2)
  · exact List.nodup_nil

private theorem walshRectangleSupports_nodup (L : ℕ) : (walshRectangleSupports L).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply (walshLetterIndex L).symm.injective
  funext k
  have hk := Finset.ext_iff.mp h k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  cases hi : (walshLetterIndex L).symm i k <;>
    cases hj : (walshLetterIndex L).symm j k <;> simp_all

theorem walshChargedRectangles_nodup (L b t : ℕ) : (walshChargedRectangles L b t).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun S _ => walshChargedOnSupport_nodup b t S, (walshRectangleSupports_nodup L).imp ?_⟩
  intro S S' h R hR hR'
  exact h ((walshChargedOnSupport_support hR).symm.trans (walshChargedOnSupport_support hR'))

private theorem walshChargedOnSupport_length_le {L : ℕ} (b t : ℕ) (S : Finset (Fin L)) :
    (walshChargedOnSupport b t S).length ≤ (2 ^ b) ^ t := by
  unfold walshChargedOnSupport
  split
  · rename_i h
    simpa only [List.length_ofFn] using
      Nat.pow_le_pow_right (show 0 < 2 ^ b by positivity) h
  · exact Nat.zero_le _

theorem walshChargedRectangles_length_le (L b t : ℕ) :
    (walshChargedRectangles L b t).length ≤ 2 ^ L * (2 ^ b) ^ t := by
  have h (l : List (Finset (Fin L))) :
      (l.flatMap (walshChargedOnSupport b t)).length ≤ l.length * (2 ^ b) ^ t := by
    induction l with
    | nil => simp
    | cons S l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (l.length * (2 ^ b) ^ t)]
      exact Nat.add_le_add (walshChargedOnSupport_length_le b t S) ih
  simpa only [walshChargedRectangles, walshRectangleSupports, List.length_ofFn] using
    h (walshRectangleSupports L)

#print axioms walshChargedRectangles_mem
#print axioms walshChargedRectangles_nodup
#print axioms walshChargedRectangles_length_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
