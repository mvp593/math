/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBasis
import InterchangeAdaptiveTemplate
import OAI.Computability.NearSquareRoot.InterchangeStageScriptCost

/-! # Literal low-rank stage for the native dyadic slot alphabet

The arithmetic is over ZMod p, the address permutations are over ZMod
(2^f), and the same row operators are applied at each chart address.
Counts below refer to the number of full reserve conversions in the
literal program, not the time for compiling any particular conversion. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute StageScript
open OAI.Computability.NearSquareRoot.AdaptiveTape
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
variable {p k m : ℕ} [Fact p.Prime]

abbrev H (p k : ℕ) [Fact p.Prime] := Fin (hammingLabelMatrix p (2^k)).rank

def select (p k : ℕ) [Fact p.Prime] :=
  Basis.minor p k

theorem select_ok (p k : ℕ) [Fact p.Prime] :
    MinorROM.valid (hammingLabelMatrix p (2^k)) (select p k) = true :=
  Basis.minor_valid p k

theorem factor (p k : ℕ) [Fact p.Prime] :
    let b := select p k
    let a := rectangleMatrix (K := ZMod p) (nodeRectangles p k)
    a.submatrix id b.col * b.middle * a.submatrix b.row id = a := by
  simp only [nodeRectangles,rectangleMatrix_hammingRectangle]
  exact ((MinorROM.valid_iff _ _).mp (select_ok p k)).2.2.2

abbrev Op (p k m : ℕ) [Fact p.Prime] :=
  Move (nodeRectangles p k) (Fin m) (select p k).row (select p k).col

def perm (hp : 2 < p) (k m f : ℕ) : Op p k m → Equiv.Perm (Addr p k (2^f) m) :=
  (atlas (p : ZMod (2^f))⁻¹ k m (Fact.out : p.Prime).pos (prime_unit hp f)).perm

variable {E : Type} [AddCommGroup E] [Module (ZMod p) E]

def plan (p k : ℕ) [Fact p.Prime] [Module (ZMod p) E] (a : E →+ E) (b : Fin m → E →+ E) :
    Program (Op p k m) E (Lbl p k) (Lbl p k) :=
  stage (nodeRectangles p k) (select p k).row (select p k).col (select p k).middle a b

variable (hp : 2 < p) (a : E →+ E) (b : Fin m → E →+ E)

theorem plan_eq (f : ℕ) (X : Lbl p k → Addr p k (2^f) m → E) (w : Lbl p k)
    (t : Addr p k (2^f) m) :
    eval (perm hp k m f) (plan p k a b) X w t = a (X w t) + ∑ j, b j (X w (Q j t)) := by
  let A := atlas (p : ZMod (2^f))⁻¹ k m (Fact.out : p.Prime).pos (prime_unit hp f)
  refine (eval_stage (select p k).row (select p k).col A X (select p k).middle
    (factor p k) a b w t).trans ?_
  exact congrArg (a (X w t) + ·) (Finset.sum_congr rfl (fun j _ =>
    congrArg (b j ∘ X w) (pivot _ (prime_unit hp f) (Fact.out : p.Prime).pos j w t)))

/-- One unit for a full conversion; triangular moves do not exchange
whole reserve slots. -/
def quote : Op p k m → ℕ
  | .idle | .align _ _ | .unalign _ _ => 0
  | _ => 1

def incidence (p k : ℕ) [Fact p.Prime] := labelIncidence p k (Fact.out : p.Prime).pos

theorem conversions (p k : ℕ) [Fact p.Prime] [Module (ZMod p) E] :
    cost quote (plan p k a b) ≤ 2 * (1 + incidence p k) *
      (Fintype.card (Lbl p k) + m * (hammingLabelMatrix p (2^k)).rank) := by
  let u := select p k
  have h := scalar_stage_cost_le (r := nodeRectangles p k) (I := u.row) (J := u.col)
    Unit u.middle a b quote rfl (fun _ _ => rfl) (fun _ _ => rfl) (cap := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (hamming_incident_le p k (Fact.out : p.Prime).pos)
  simpa only [plan,incidence,u,Fintype.card_unit,Fintype.card_fin,one_mul,mul_one] using h

/-- At the actual adaptive radix the m-dependent pivot volume is absorbed
by the label count. This is before applying the cost per conversion. -/
theorem conversions_adaptive (p : ℕ) [Fact p.Prime] [Module (ZMod p) E] (hm : 2 ≤ m) :
    let k := adaptiveLabelRadixExponent p m
    cost quote (plan p k a b) ≤ 4 * (1 + incidence p k) * Fintype.card (Lbl p k) := by
  intro k
  apply (conversions a b p k).trans
  have h : m * (hammingLabelMatrix p (2^k)).rank ≤ Fintype.card (Lbl p k) :=
    adaptive_radix_rank_mass hm
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)).trans (le_of_eq (by ring))
end
#print axioms factor
#print axioms plan_eq
#print axioms conversions_adaptive
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
