/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitAxisRun
import AdaptiveWalshConversionOrder

/-! Label-major, degree-minor enumeration. `Finset.toList` has no runtime
order guarantee; the physical encoder instead uses the chart label index. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical
open private lanes degree from AdaptiveWalshScheduledChecks
noncomputable section

abbrev labelWidth (k : ℕ) := (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)
abbrev CheckLane (k : ℕ) := WalshFilmLabel k × Fin (walshRepairChecks k)

def serial (k : ℕ) : List (CheckLane k) :=
  ((List.finRange (labelWidth k)).map (label k).symm).product
    (List.finRange (walshRepairChecks k))

theorem serial_perm (k : ℕ) : (serial k).Perm (lanes k) := by
  refine List.perm_ext_iff_of_nodup
    (((List.nodup_finRange _).map (label k).symm.injective).product (List.nodup_finRange _))
    (Finset.nodup_toList _) |>.mpr ?_
  rintro ⟨w,b⟩
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_product,List.mem_map]
  exact ⟨⟨label k w,List.mem_finRange _,(label k).symm_apply_apply _⟩,List.mem_finRange _⟩

def digit {k : ℕ} (a : CheckLane k) := tally (role a.1 (degree a.2)).val

private def stretch (p : Tally × Tally) := (p.1.map fun _ => p.2).flatten
@[local fun_prop] private theorem stretch_poly : Poly stretch :=
  (Packed.chamber (X := Tally)).compose Easy.flatten.poly

private def addDigit (p : Tally × Tally) := p.1 ++ p.2
@[local fun_prop] private theorem adds_poly : Poly (polyPush addDigit) :=
  Poly.push [] [] (by unfold addDigit; fun_prop)
private def row (p : (Tally × Tally) × Tally) :=
  polyPush addDigit (stretch (p.2,p.1.1),Iter.lineup p.1.2)
@[local fun_prop] private theorem rows_poly : Poly (polyPush row) :=
  Poly.push ([],[]) [] (by unfold row; fun_prop)

def emitRoles (p : Tally × Tally × Tally) :=
  (polyPush row (p.2,Iter.lineup p.1)).flatten

theorem emitRoles_poly : Poly emitRoles :=
  ((Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose rows_poly).compose Easy.flatten.poly

def roleInput (k : ℕ) := (tally (labelWidth k),tally (walshShiftCount k),tally (walshRepairChecks k))

theorem emitRoles_eq (k : ℕ) : emitRoles (roleInput k) = (serial k).map digit := by
  simp only [emitRoles,roleInput,serial,List.product,List.map_flatMap,List.flatMap_map,
    polyPush,Iter.lined,List.ofFn_eq_map,List.map_map,← List.flatMap_def]
  apply List.flatMap_congr
  intro i _
  simp only [Function.comp_def,row,polyPush,Iter.lined,List.ofFn_eq_map,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [digit,role_val,Equiv.apply_symm_apply,addDigit,stretch,degree]
  refine (recover_tally _).symm.trans (congrArg tally ?_)
  simp [List.map_const',List.length_flatten]
  rfl

#print axioms emitRoles_eq
#print axioms emitRoles_poly
#print axioms serial_perm
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
