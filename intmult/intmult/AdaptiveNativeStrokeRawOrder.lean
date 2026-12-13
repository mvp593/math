/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrderPass
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokeHeaderBank

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication.Code
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control StrokeMinor.FunctionOrder
open StrokeMicro StrokeLocalKeys
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

abbrev Input := Tally × Tally × Core
abbrev RawPlan := Shape.BankCode ScanRaw.Raw

def rawPack (g : Input → RawPlan) (q : Input) :=
  Shape.packBank ((q.2.1,q.2.2.2.2.2.1,q.1),g q)

theorem rawPack_poly {g : Input → RawPlan} (h : Poly g) : Poly (rawPack g) := by
  have a : Poly (fun q : Input => (q.2.1,q.2.2.2.2.2.1,q.1)) := by fun_prop
  exact (a.pair h).compose Shape.packBank_poly

def rawOf (u : BankJob) (g : u.atom) := (u.logOf g,ScanRaw.rawScans g)

theorem rawOrder {A D : BankJob → Type} [∀ u, Fintype (A u)]
    (xs : ∀ u, List (A u)) (hx : ∀ u, (xs u).Perm Finset.univ.toList)
    (width : Dom R (fun u => (xs u).length))
    (ys : ∀ u, List (D u)) (len : Dom R (fun u => (ys u).length))
    (s : ∀ u, D u → A u) (f : ∀ u, D u → u.op)
    {g : Input → RawPlan} (hg : Poly g)
    (eq : ∀ u : BankJob, g (tally (m u.j),tally (2^NativeAstraChart.Layout.f u.j),u.coreOf) =
      (ys u).map fun d => (tally ((posEquiv (hx u)).symm (s u d)).val,(u.script (f u d)).map u.rawOf)) :
    canOrder ys (fun u d => tally ((posEquiv (hx u)).symm (s u d)).val) f := by
  refine orderPass xs hx width ys len s f (rawPack_poly hg) ?_
  intro u
  refine (congrArg (rawPack g) u.planEq).trans ?_
  simp only [rawPack,eq]
  unfold controlOf
  simp only [List.map_map]
  exact Shape.packBank_eq (ys u) (fun d => tally ((posEquiv (hx u)).symm (s u d)).val)
    (fun d => u.script (f u d)) u.logOf scans

#print axioms rawOrder
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
