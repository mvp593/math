/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib
import Submission.Compiler.Layout

/-! Facts used by the adaptive proof that PR 223 does not carry, and
argument-order wrappers for the two existing loop lemmas. Both
compilers use the same pinned RAM syntax and semantics. -/

namespace OAI.PowerSaving.Tape
variable {α : Type*}

theorem look_set_ne (v : Tape α) (i j z y) (h : j ≠ i) :
    (v.set i y).look j z = v.look j z := by
  by_cases j < v.len <;> simp [look, set, *]

theorem look_set_eq (v : Tape α) (i z y) (h : i < v.len) :
    (v.set i y).look i z = y := by simp [look, set, h]

@[simp] theorem sow_zero (n : ℕ) (z : α) (f : ℕ → ℕ × α) :
    sow n 0 z f = tab n (fun _ => z) := rfl

@[simp] theorem sow_succ (n k : ℕ) (z : α) (f : ℕ → ℕ × α) :
    sow n (k+1) z f = (sow n k z f).set (f k).1 (f k).2 := rfl

theorem sow_consecutive (n : ℕ) (z : α) (f : ℕ → α) :
    (sow n n z fun i => (i,f i)) = tab n f := sow_tab n z f

end OAI.PowerSaving.Tape

namespace OAI.PowerSaving.RAM.Bill
open Finset
variable {α : Type*}

theorem word_ok {x p : ℕ} (h : x ≤ p) : (word x).OK x 1 p :=
  ⟨rfl,le_rfl,h,trivial⟩

theorem native_steps_ok {v : ℕ → α} {f : ℕ → α → Bill α}
    (W : ℕ → ℕ) (n p : ℕ) (hn : n ≤ p)
    (h : ∀ i, i < n → (f i (v i)).OK (v (i+1)) (W i) p) :
    (steps (v 0) f n).OK (v n) (1+∑ i ∈ range n, (W i+1)) p := steps_ok (A := W) hn h

theorem native_sow_ok {v : ℕ → ℕ × α} {f : ℕ → Bill (ℕ × α)}
    (W : ℕ → ℕ) (len n p : ℕ) (z : α) (hl : len ≤ p) (hn : n ≤ p)
    (h : ∀ i, i < n → (f i).OK (v i) (W i) p) :
    (sow len n z f).OK (Tape.sow len n z v)
      ((1+∑ i ∈ range n, (W i+2))+(1+len)) p := sow_ok W z hl hn h

end OAI.PowerSaving.RAM.Bill

namespace OAI.PowerSaving.RAM.Bench.Grain
variable {I : Type*} {allow : Bool} {b : Bench allow I} {S x y : I → ℕ}

theorem sub (h : b.Grain S x) (g : b.Grain S y) : b.Grain S fun i => x i-y i :=
  ⟨PolyCan.wsub h.dry g.dry h.small.sub,h.small.sub⟩

end OAI.PowerSaving.RAM.Bench.Grain
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
