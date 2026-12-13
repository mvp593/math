/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativePencilTree
import AdaptiveNativePencilBounds
import AdaptiveNativeSumExec

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes

/-- Length of a token path mapped through a compiler emitting at most
`k` legal controls per token. -/
theorem flatMap_compile_length_le {l : Limits} (compile : Tok → List {c // Legal l c})
    {k : ℕ} (hcompile : ∀ t, (compile t).length ≤ k) (path : List Tok) :
    (path.flatMap compile).length ≤ path.length * k := by
  induction path with
  | nil => simp
  | cons t path ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ht := hcompile t
    omega

/-- The actual `Program` (from `AdaptiveNativeSumExec`) obtained from a
pencil formula `f`, stage `s`, query `q`, a token compiler emitting at
most `k` legal controls per token, and a full buffer `x` with `1 ≤ l.w`.
Every active path of `f` at `(s, q)` is compiled by `flatMap compile`;
its length is at most `3 * f.treeSize * k` (`Formula.path_length_le`). -/
def pencilProgram {l : Limits} (f : Formula) (s q k : ℕ)
    (compile : Tok → List {c // Legal l c})
    (hcompile : ∀ t, (compile t).length ≤ k)
    (x : Buffer) (hx : Full l x) (hw : 1 ≤ l.w) : Program where
  l := l
  u := 3 * f.treeSize * k
  paths := (f.paths s q).map fun path => path.flatMap compile
  short := by
    intro p hp
    obtain ⟨path, hpath, rfl⟩ := List.mem_map.mp hp
    exact (flatMap_compile_length_le compile hcompile path).trans
      (Nat.mul_le_mul_right k (Formula.path_length_le f s q path hpath))
  x := x
  full := hx
  wide := hw

/-- One explicit indexed family containing every pencil-program input:
the limits `l`, the per-token emission bound `k`, the formula `f`, the
stage `s`, the query `q`, the compiler `compile` with its length bound,
and a full buffer `x` with `1 ≤ l.w`. -/
structure PencilFamily where
  l : Limits
  k : ℕ
  f : Formula
  s : ℕ
  q : ℕ
  compile : Tok → List {c // Legal l c}
  hcompile : ∀ t, (compile t).length ≤ k
  x : Buffer
  hx : Full l x
  hw : 1 ≤ l.w

namespace PencilFamily

/-- The `Program` of a family member. -/
def toProgram (a : PencilFamily) : Program :=
  pencilProgram a.f a.s a.q a.k a.compile a.hcompile a.x a.hx a.hw

/-- The uniform clock bound for a family member, at price parameter `d`:
`(2 * treeSize + 1)^2 * (3 * treeSize * k + 1)^2 * price d l`. -/
def clock (d : ℕ) (a : PencilFamily) : ℕ :=
  (2 * a.f.treeSize + 1) ^ 2 * (3 * a.f.treeSize * a.k + 1) ^ 2 * price d a.l

/-- The `Program.charge` of a family member is at most its uniform clock:
the number of paths is at most `2 * f.treeSize` (`Formula.paths_le`). -/
theorem charge_le (d : ℕ) (a : PencilFamily) :
    a.toProgram.charge d ≤ a.clock d := by
  have hnum : (a.f.paths a.s a.q).length + 1 ≤ 2 * a.f.treeSize + 1 := by
    have h := a.f.paths_le a.s a.q
    omega
  unfold Program.charge PencilFamily.clock toProgram pencilProgram
  simp only [List.length_map]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left hnum 2) le_rfl) le_rfl

end PencilFamily

/-- **Uniform task for all pencil-program inputs.** There is a uniform
`d` (from `Program.task`) such that the whole indexed family
`PencilFamily` — every `l`, `k`, `f`, `s`, `q`, compiler bounded by `k`,
full `x` with `1 ≤ l.w` — is one `BoundedTask` with both clocks
`(2 * f.treeSize + 1)^2 * (3 * f.treeSize * k + 1)^2 * price d l`,
sending `Program.wire` to `Program.out` of the compiled program. -/
theorem pencil_uniform_task :
    ∃ d : ℕ, 2 ≤ d ∧ BoundedTask
      (fun a : PencilFamily => a.clock d) (fun a : PencilFamily => a.clock d)
      (fun a => send a.toProgram.wire) (fun a => send a.toProgram.out) := by
  obtain ⟨d, hd, H⟩ := Program.task
  exact ⟨d, hd, (H.on PencilFamily.toProgram).mono
    (fun a => a.charge_le d) (fun a => a.charge_le d)⟩

#print axioms flatMap_compile_length_le
#print axioms pencilProgram
#print axioms PencilFamily.charge_le
#print axioms pencil_uniform_task

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
