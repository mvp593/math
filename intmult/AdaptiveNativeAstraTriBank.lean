/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriCut
import AdaptiveNativeRouteOrder

/-! Exact row-major layout, preserving any number of suffix records.
The shift table has one tally per prefix, not one per record. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open NativeFourier.Route
variable {A : Type} {p n s : ℕ}

abbrev Grid (p n s : ℕ) (A : Type) := Fin p → ZMod n → Fin s → A

def fibers (x : Grid p n s A) := List.ofFn fun u => tab fun z => List.ofFn (x u z)

def bank (x : Grid p n s A) := (fibers x).flatten.flatten

def offsets (d : Fin p → ZMod n) := List.ofFn fun u => tally (d u).val

def permute (g : Fin p → ZMod n → ZMod n) (x : Grid p n s A) : Grid p n s A :=
  fun u z => x u (g u z)

theorem packed (x : Grid p n s A) : bank x = List.ofFn fun t : Fin (p*n*s) =>
    x (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2.val (finProdFinEquiv.symm t).2 :=
  flatten_ofFn_three_raw (fun u z v => x u (z : Fin n).val v)

theorem bank_length (x : Grid p n s A) : (bank x).length = p*n*s := by rw [packed,List.length_ofFn]

noncomputable def ordinal [NeZero n] (u : Fin p) (z : ZMod n) (v : Fin s) : Fin (p*n*s) :=
  finProdFinEquiv (finProdFinEquiv (u,⟨z.val,z.val_lt⟩),v)

theorem ordinal_val [NeZero n] (u : Fin p) (z : ZMod n) (v : Fin s) :
    (ordinal u z v).val = (u.val*n+z.val)*s+v.val := by
  simp [ordinal,finProdFinEquiv]; ring

theorem read [NeZero n] (x : Grid p n s A) (u : Fin p) (z : ZMod n) (v : Fin s) :
    (bank x)[(ordinal u z v).val]? = some (x u z v) := by
  rw [packed,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (ordinal u z v).isLt),List.getElem_ofFn]
  simp only [Fin.eta,ordinal,Equiv.symm_apply_apply,ZMod.natCast_zmod_val]

theorem flip_rows [NeZero n] (x : Grid p n s A) :
    (fibers x).map flip = fibers (permute (fun _ z => -z) x) := by
  simp only [fibers,List.map_ofFn,Function.comp_def,flip_tab,permute]

theorem slide_rows [NeZero n] (x : Grid p n s A) (d : Fin p → ZMod n) :
    lock slide [] [] (offsets d,fibers x) = fibers (permute (fun u z => z+d u) x) := by
  have h := fair (fun u => tally (d u).val) (fun u => tab fun z => List.ofFn (x u z))
    (List.ofFn (id : Fin p → Fin p)) [] []
  simp only [List.map_ofFn,Function.comp_def,id_eq] at h
  simp only [lock,fibers,offsets,h,List.map_ofFn,Function.comp_def,slide_tab,permute]

#print axioms read
#print axioms flip_rows
#print axioms slide_rows
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
