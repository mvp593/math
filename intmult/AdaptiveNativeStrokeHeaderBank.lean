/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeKeyWire

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open NativeSite.AstraMint.StrokeMicro NativeSite.AstraMint.StrokeLocalKeys ScanRaw
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512

abbrev Params := Tally × Tally × Tally
abbrev SlotLog := List (Tally × Tally)
abbrev AtomCode (A : Type) := SlotLog × List A
abbrev BankCode (A : Type) := List (Tally × List (AtomCode A))

def packAtom (z : Params × AtomCode Raw) : AtomCode Header :=
  (z.2.1,polyPush keyWire (z.1,z.2.2))

theorem packAtom_poly : Poly packAtom := by
  have a : Easy (fun z : Params × AtomCode Raw => z.2.1) := by fun_prop
  have b : Easy (fun z : Params × AtomCode Raw => (z.1,z.2.2)) := by fun_prop
  exact a.poly.pair (b.poly.compose (Poly.push default default keyWire_poly))

def packBranch (z : Params × Tally × List (AtomCode Raw)) :=
  (z.2.1,polyPush packAtom (z.1,z.2.2))

theorem packBranch_poly : Poly packBranch := by
  have a : Easy (fun z : Params × Tally × List (AtomCode Raw) => z.2.1) := by fun_prop
  have b : Easy (fun z : Params × Tally × List (AtomCode Raw) => (z.1,z.2.2)) := by fun_prop
  exact a.poly.pair (b.poly.compose (Poly.push default default packAtom_poly))

def packBank (z : Params × BankCode Raw) : BankCode Header := polyPush packBranch z

theorem packBank_poly : Poly packBank := Poly.push default default packBranch_poly

variable {p k f m : ℕ} [NeZero (2^f)]

theorem packBank_eq {D A : Type} (l : List D) (rank : D → Tally) (code : D → List A)
    (logs : A → SlotLog) (steps : A → List (Scan p k f m)) :
    packBank ((tally (2^f),tally (hammingReserve p k),tally m),l.map (fun d =>
      (rank d,(code d).map (fun a => (logs a,(steps a).map rawScan))))) =
    l.map (fun d => (rank d,(code d).map (fun a => (logs a,(steps a).map (encode ∘ inverseField))))) := by
  simp only [packBank,packBranch,packAtom,polyPush,List.map_map,Function.comp_def,keyWire_encode]

#print axioms packBank_poly
#print axioms packBank_eq
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
