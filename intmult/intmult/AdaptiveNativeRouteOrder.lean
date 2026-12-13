/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBatch

namespace AdaptiveTape.NativeFourier.Route

open AdaptiveTape.NativeFourier

/-- Flattening a two-fold `List.ofFn` is `List.ofFn` over the product
index, via `finProdFinEquiv.symm`. -/
theorem flatten_ofFn_pair {α : Type*} {a b : ℕ} (f : Fin a → Fin b → α) :
    (List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f i j).flatten =
      List.ofFn fun t : Fin (a * b) =>
        f (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  rw [List.ofFn_mul (fun t : Fin (a * b) =>
        f (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext j
  have hval : (⟨i.val * b + j.val, by
        have hi := i.isLt; have hj := j.isLt
        calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left hj _
          _ ≤ a * b := by
              have h1 : i.val + 1 ≤ a := hi
              calc i.val * b + b = (i.val + 1) * b := by ring
                _ ≤ a * b := Nat.mul_le_mul_right b h1⟩ : Fin (a * b)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    show i.val * b + j.val = j.val + b * i.val
    ring
  rw [hval]
  simp

/-- Three-fold flattening, in left-associated product order. -/
theorem flatten_ofFn_three_raw {α : Type*} {p c s : ℕ}
    (f : Fin p → Fin c → Fin s → α) :
    ((List.ofFn fun u : Fin p => List.ofFn fun r : Fin c =>
      List.ofFn fun d : Fin s => f u r d).flatten).flatten =
      List.ofFn fun t : Fin ((p * c) * s) =>
        f (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2
          (finProdFinEquiv.symm t).2 := by
  simp only [flatten_ofFn_pair]

/-- Four-fold flattening, in left-associated product order. -/
theorem flatten_ofFn_four_raw {α : Type*} {p r c s : ℕ}
    (f : Fin p → Fin r → Fin c → Fin s → α) :
    (((List.ofFn fun u : Fin p => List.ofFn fun i : Fin r =>
      List.ofFn fun w : Fin c => List.ofFn fun d : Fin s => f u i w d).flatten).flatten).flatten =
      List.ofFn fun t : Fin (((p * r) * c) * s) =>
        f (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).2
          (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2
          (finProdFinEquiv.symm t).2 := by
  simp only [flatten_ofFn_pair]

variable (B : Batch) {n : ℕ}

/-- Unflatten a flat bank into `(u, i, r, d)` coordinates along `B.addr`. -/
def unflatten {α : Type*} (hn : B.N = n) (x : Fin n → α) :
    Fin B.P → Fin B.R → Fin B.C → Fin B.S → α :=
  fun u i r d => x (B.addr hn (i, finProdFinEquiv (finProdFinEquiv (u, r), d)))

theorem unflatten_apply {α : Type*} (hn : B.N = n) (x : Fin n → α)
    (u : Fin B.P) (i : Fin B.R) (r : Fin B.C) (d : Fin B.S) :
    unflatten B hn x u i r d =
      x (B.addr hn (i, finProdFinEquiv (finProdFinEquiv (u, r), d))) := rfl

/-- Reblock nested `(u, i, r, d)` coordinates into the flat bank along `B.addr`. -/
def reblock {α : Type*} (hn : B.N = n)
    (y : Fin B.P → Fin B.R → Fin B.C → Fin B.S → α) : Fin n → α :=
  fun z =>
    let h := (B.addr hn).symm z
    y (finProdFinEquiv.symm (finProdFinEquiv.symm h.2).1).1 h.1
      (finProdFinEquiv.symm (finProdFinEquiv.symm h.2).1).2
      (finProdFinEquiv.symm h.2).2

theorem reblock_addr {α : Type*} (hn : B.N = n)
    (y : Fin B.P → Fin B.R → Fin B.C → Fin B.S → α)
    (u : Fin B.P) (i : Fin B.R) (r : Fin B.C) (d : Fin B.S) :
    reblock B hn y (B.addr hn (i, finProdFinEquiv (finProdFinEquiv (u, r), d))) =
      y u i r d := by
  simp [reblock]

theorem unflatten_reblock {α : Type*} (hn : B.N = n)
    (y : Fin B.P → Fin B.R → Fin B.C → Fin B.S → α) :
    unflatten B hn (reblock B hn y) = y := by
  funext u i r d
  exact reblock_addr B hn y u i r d

theorem reblock_unflatten {α : Type*} (hn : B.N = n) (x : Fin n → α) :
    reblock B hn (unflatten B hn x) = x := by
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := (B.addr hn).surjective z
  obtain ⟨⟨r, d⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨u, w⟩, rfl⟩ := finProdFinEquiv.surjective r
  exact reblock_addr B hn (unflatten B hn x) u i w d

/-- **Explicit packing for the row pull.** Nesting `List.ofFn` over
`u : Fin B.P`, `i : Fin B.R`, `r : Fin B.C`, `d : Fin B.S` of entries of `x`
read through `B.addr`, and flattening three times, recovers `List.ofFn x`. -/
theorem packing_ofFn_unflatten {α : Type*} (hn : B.N = n) (x : Fin n → α) :
    (((List.ofFn fun u : Fin B.P => List.ofFn fun i : Fin B.R =>
      List.ofFn fun r : Fin B.C => List.ofFn fun d : Fin B.S =>
        x (B.addr hn (i, finProdFinEquiv (finProdFinEquiv (u, r), d)))).flatten).flatten).flatten =
      List.ofFn x := by
  rw [flatten_ofFn_four_raw]
  symm
  rw [List.ofFn_congr hn.symm]
  apply List.ofFn_inj.mpr
  funext t
  congr 1
  apply Fin.ext
  have htt := B.addr_val hn
    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2
    (finProdFinEquiv.symm t).2
  rw [htt]
  simp only [Fin.val_cast]
  have e1 : (finProdFinEquiv.symm t).2.val = t.val % B.S := rfl
  have e2 : (finProdFinEquiv.symm t).1.val = t.val / B.S := rfl
  have e3 : (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2.val =
      (t.val / B.S) % B.C := rfl
  have e4 : (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1.val =
      (t.val / B.S) / B.C := rfl
  have e5 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).2.val =
      ((t.val / B.S) / B.C) % B.R := rfl
  have e6 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).1.val =
      ((t.val / B.S) / B.C) / B.R := rfl
  rw [e1, e3, e5, e6]
  have hS : (finProdFinEquiv.symm t).2.val + B.S * (finProdFinEquiv.symm t).1.val =
      t.val := by
    show t.val % B.S + B.S * (t.val / B.S) = t.val
    exact Nat.mod_add_div _ _
  have hC : (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2.val +
        B.C * (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1.val =
      (finProdFinEquiv.symm t).1.val := by
    show (t.val / B.S) % B.C + B.C * ((t.val / B.S) / B.C) = t.val / B.S
    exact Nat.mod_add_div _ _
  have hR : (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).2.val +
        B.R * (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1).1.val =
      (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1.val := by
    show ((t.val / B.S) / B.C) % B.R + B.R * (((t.val / B.S) / B.C) / B.R) =
      (t.val / B.S) / B.C
    exact Nat.mod_add_div _ _
  rw [e1, e2] at hS
  rw [e3, e4, e2] at hC
  rw [e5, e6, e4] at hR
  calc t.val = t.val % B.S + B.S * (t.val / B.S) := (Nat.mod_add_div _ _).symm
    _ = t.val % B.S + B.S * ((t.val / B.S) % B.C + B.C * ((t.val / B.S) / B.C)) := by
        rw [hC]
    _ = t.val % B.S + B.S * ((t.val / B.S) % B.C +
          B.C * (((t.val / B.S) / B.C) % B.R + B.R * (((t.val / B.S) / B.C) / B.R))) := by
        rw [hR]
    _ = _ := by ring

/-- Fixed-row packing: flattening over `u, r, d` at fixed `i` recovers
`List.ofFn` of the `i`-th row read through `B.addr`. -/
theorem packing_ofFn_row {α : Type*} (hn : B.N = n) (x : Fin n → α) (i : Fin B.R) :
    ((List.ofFn fun u : Fin B.P => List.ofFn fun r : Fin B.C =>
      List.ofFn fun d : Fin B.S =>
        x (B.addr hn (i, finProdFinEquiv (finProdFinEquiv (u, r), d)))).flatten).flatten =
      List.ofFn fun z : Fin (B.span * B.S) => x (B.addr hn (i, z)) := by
  rw [flatten_ofFn_three_raw]
  apply List.ofFn_inj.mpr
  funext z
  congr 2
  -- pair (i, rebuilt) = (i, z); rebuild z via apply_symm_apply twice
  have hz : finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2), (finProdFinEquiv.symm z).2) = z := by
    have h1 : finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2) = (finProdFinEquiv.symm z).1 := by
      rw [← Equiv.apply_symm_apply finProdFinEquiv ((finProdFinEquiv.symm z).1)]
      simp
    rw [h1, Equiv.apply_symm_apply]
  rw [hz]

/-- Reblock: flattening nested `List.ofFn` of arbitrary nested data `y`
equals `List.ofFn` of its reblocking along `B.addr`. -/
theorem flatten_nested_reblock {α : Type*} (hn : B.N = n)
    (y : Fin B.P → Fin B.R → Fin B.C → Fin B.S → α) :
    (((List.ofFn fun u : Fin B.P => List.ofFn fun i : Fin B.R =>
      List.ofFn fun r : Fin B.C => List.ofFn fun d : Fin B.S =>
        y u i r d).flatten).flatten).flatten =
      List.ofFn (reblock B hn y) := by
  have hp := packing_ofFn_unflatten B hn (reblock B hn y)
  rw [← hp]
  congr 3
  apply List.ofFn_inj.mpr
  funext u
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext r
  apply List.ofFn_inj.mpr
  funext d
  exact (reblock_addr B hn y u i r d).symm

#print axioms flatten_ofFn_pair
#print axioms packing_ofFn_row
#print axioms packing_ofFn_unflatten
#print axioms flatten_nested_reblock
#print axioms reblock_unflatten
#print axioms unflatten_reblock

end AdaptiveTape.NativeFourier.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
