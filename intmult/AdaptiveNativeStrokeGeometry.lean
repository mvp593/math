/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCompact
import AdaptiveInterchangePivotHeader

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange OAI.Computability.NearSquareRoot.AdaptiveTape
open InterchangePivotHeader LabelPack30 AstraPivot
noncomputable section
set_option maxHeartbeats 700000

abbrev Core := Tally × Tally × Tally × Tally × Tally

def core (p k : ℕ) : Core :=
  (tally p,tally k,tally (2^k),tally ((2*p-1)*Fintype.card (Word p (2^k))),tally (Fintype.card (Lbl p k)))

def project (z : StageHeader) : Core :=
  let t := z.2.2
  (t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1)

theorem project_easy : Easy project := by unfold project; fun_prop

theorem project_eq {cutoff : ℕ} (parameter : ℕ) (f : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    project (mkStageHeader parameter f i) = core (stagePrime parameter i.val.n) (stageRadixExponent parameter i.val.n) := by
  unfold core
  rw [card_word,show Fintype.card (Lbl (stagePrime parameter i.val.n) (stageRadixExponent parameter i.val.n)) =
    stageLabelCount parameter i.val.n from card_label _ _]
  rfl

def height (x : Tally) := (cutLists (tally 1,x ++ x)).2

theorem height_poly : Poly height := by
  have h : Easy (fun x : Tally => (tally 1,x ++ x)) :=
    (Easy.const _).pair ((Easy.identity.pair Easy.identity).compose Easy.append)
  exact (easy_cut h).sndCompose.poly

theorem height_eq (p : ℕ) : height (tally p) = tally (2*p-1) := by
  simp [height,cutLists,tally,← List.replicate_add,two_mul]

def dimensions (z : Core) : Geometry :=
  (z.1,height z.1,z.2.2.1,divTally (z.2.2.2.1,height z.1),z.2.2.2.2)

theorem dimensions_poly : Poly dimensions := by
  have a : Poly (fun z : Core => z.1) := by fun_prop
  have b : Poly (fun z : Core => z.2.2.1) := by fun_prop
  have c : Poly (fun z : Core => z.2.2.2.1) := by fun_prop
  have d : Poly (fun z : Core => z.2.2.2.2) := by fun_prop
  have t := a.compose height_poly
  exact a.pair (t.pair (b.pair (((c.pair t).compose divTally_poly).pair d)))

theorem dimensions_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : dimensions (core p k) = geometry p k := by
  simp only [dimensions,core,height_eq,divTally_tally,geometry,Nat.mul_div_cancel_left _ (show 0 < 2*p-1 by omega)]

#print axioms project_easy
#print axioms project_eq
#print axioms dimensions_poly
#print axioms dimensions_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
