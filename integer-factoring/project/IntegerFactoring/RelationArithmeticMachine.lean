/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationElimination
import Mathlib.Data.Nat.Size
import ToTuring.Lib.Int

namespace IntegerFactoring

open Groundwork

theorem int_abs_le_pow_len {z : Int} {L : Nat} (hz : len z ≤ L) : z.natAbs ≤ 2 ^ L := by
  rw [len_int] at hz
  exact (Nat.lt_size_self z.natAbs).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem signedSum_abs_le (xs : List Int) (B : Nat) (h : ∀ x ∈ xs, x.natAbs ≤ B) :
    (xs.foldr (· + ·) 0).natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (by
      rw [Nat.add_comm]
      exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx))))
        (h a (List.mem_cons.mpr (Or.inl rfl))))

private theorem signedSum_polyT : PolyT (fun xs : List Int => xs.foldr (· + ·) 0) := by
  have hp := PolyT.id' (α := List Int × Int × Int)
  have hstep := PolyT.addZ (PolyT.fst (PolyT.snd hp)) (PolyT.snd (PolyT.snd hp))
  refine PolyT.foldr (l := id) (a := fun _ => (0 : Int)) (g := fun _ x s => x + s)
    PolyT.id' (PolyT.const 0) hstep ?_
  refine ⟨fun L => 6 * L + 8, ((PB.const 6).mul PB.id').add (PB.const 8), ?_⟩
  intro xs k
  let zs := xs.drop k
  let L := len xs
  have hl : zs.length ≤ L := (length_le_len zs).trans (len_drop_le xs k)
  have hB := signedSum_abs_le zs (2 ^ L)
    (fun z hz => int_abs_le_pow_len ((len_le_of_mem hz).trans (len_drop_le xs k)))
  have hh := hB.trans (Nat.mul_le_mul (hl.trans Nat.lt_two_pow_self.le) (Nat.le_refl (2 ^ L)))
  rw [← Nat.pow_add] at hh
  have hs := Nat.size_le_size hh
  rw [Nat.size_pow] at hs
  change len (zs.foldr (· + ·) 0) ≤ 6 * L + 8
  rw [len_int]
  omega

theorem intListSum_polyT : PolyT (fun xs : List Int => xs.sum) :=
  signedSum_polyT.congr (fun _ => List.sum_eq_foldr.symm)

theorem relationDot_polyT : PolyT (fun p : List Int × List Int => relationDot p.1 p.2) := by
  let P := List Int × List Int
  have hp := PolyT.id' (α := P)
  have hzip := PolyT.zip (PolyT.fst hp) (PolyT.snd hp)
  have hprod : PolyT (fun p : P × (Int × Int) => p.2.1 * p.2.2) :=
    PolyT.mulZ (PolyT.fst (PolyT.snd PolyT.id')) (PolyT.snd (PolyT.snd PolyT.id'))
  have h := PolyT.map (f := fun (_ : P) q => q.1 * q.2) hprod hzip
  exact (PolyT.comp signedSum_polyT h).congr (fun p => (relationDot_eq_zip_foldr p.1 p.2).symm)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
