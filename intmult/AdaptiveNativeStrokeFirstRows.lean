/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokeFirstPacked

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeFourier NativeAstraChart.Layout NativeAstraChart.Slab.Wing
open StrokeMinor StrokeMinor.Control PrepareOrder35 AstraPivot StrokeMicro StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
variable (u : BankJob)
local instance factPrime : Fact u.prime.Prime := ⟨(modulus_spec u.2.1 u.i).1⟩

abbrev src (d : u.Dest) := prepareSrc hammingRectangle d
abbrev labelRank := labelIndex u.prime u.exponent
def tag (d : u.Dest) := tally (u.labelRank (u.src d)).val
def action (d : u.Dest) : u.op := firstMove (m := m u.j) d
abbrev opHeader (g : u.atom) := (g.calls.map (BasicWire.ordinal u.width),
  ((scans g).map inverseField).map Shape.encode)

theorem ranked : ∃ rs : List (AstraPivot.Key u.exponent (Fact.out : u.prime.Prime).pos),
    rs.Perm Finset.univ.toList ∧ packetKeys u.coreOf = rs.map Incidence.key ∧
    (prepList rs).Perm Finset.univ.toList ∧
    packed firstControl (planHeader u.params) = (prepList rs).map fun d =>
      (u.tag d,(u.script (u.action d)).map u.opHeader) := by
  rw [u.planEq]
  exact firstPacked (m := m u.j) (f := f u.j) u.odd u.exp_pos

def keyOrder := Classical.choose u.ranked
def firstRows : List u.Dest := prepList u.keyOrder

theorem rowsPerm : u.firstRows.Perm Finset.univ.toList :=
  (Classical.choose_spec u.ranked).2.2.1

theorem firstHeaders : packed firstControl (planHeader u.params) = u.firstRows.map fun d =>
    (u.tag d,(u.script (u.action d)).map u.opHeader) :=
  (Classical.choose_spec u.ranked).2.2.2

theorem rowsDom : Dom R (fun v => v.firstRows.length) := by
  refine destDom.mono fun v => ?_
  exact v.rowsPerm.length_eq.le.trans (by simp)

theorem tagFits : Fits (fun z : Sigma Dest => z.1.R) (fun z => z.1.V) (fun z => z.1.tag z.2) := by
  have d := labelsDom.map (Sigma.fst : Sigma Dest → BankJob)
  exact (Cost.small _ (d.mono (b := fun z => (z.1.labelRank (z.1.src z.2)).val)
    (fun z => (z.1.labelRank (z.1.src z.2)).isLt.le))).unary

#print axioms firstHeaders
#print axioms rowsDom
#print axioms tagFits
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
