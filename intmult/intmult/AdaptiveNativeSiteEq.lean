/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler

/-!
# `Compiler.emit` is the singleton legal control per token, and its
program sums token evaluations on the immutable source

Specializes the general `TokEval` theorem
`PencilFamily.toProgram_readFlat_out_eq_evalPaths` (and `Program.exact`)
to the actual compiler `Compiler a`: `a.emit t = [a.one t]`, so every
token emits *exactly one* legal control; a token path compiles to the
list of those singleton controls, in order; and the output of the
`Compiler.family` program, read flat at word `w`, is the sum over the
formula's active paths of the sequential `tokAct a.emit w` evaluations,
every path starting from the *same* flat read of the unchanged source
buffer `x` (`evalPaths` starts each path at the same input), equivalently
the sum of `runOperators` over the flat-mapped compiled paths applied to
that same source read.
-/

namespace AdaptiveTape.NativeSite

open AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

variable {l : Limits} {M : ℕ} [Fact M.Prime] (a : Compiler l)

/-- `Compiler.emit` emits, by definition, the singleton list containing
the one legal control `a.one t` assigned to the token. -/
theorem emit_eq_singleton (t : Tok) : a.emit t = [a.one t] := rfl

/-- Exactly one control is emitted per token. -/
theorem emit_length (t : Tok) : (a.emit t).length = 1 := rfl

/-- The emitted control is legal (it is a `Legal` subtype element), and
it is the unique element of `a.emit t`: membership in `a.emit t` is
equality with `a.one t`. -/
theorem emit_unique (t : Tok) :
    Legal l (a.one t).1 ∧ a.one t ∈ a.emit t ∧
      ∀ c ∈ a.emit t, c = a.one t := by
  refine ⟨(a.one t).2, by simp [emit_eq_singleton a t], ?_⟩
  intro c hc
  simp only [emit_eq_singleton a t, List.mem_singleton] at hc
  exact hc

/-- Compiling a token path by `flatMap a.emit` is mapping the path to the
singleton controls `a.one`, in order; hence the compiled path has the
same length as the token path. -/
theorem emit_flatMap_eq_map (path : List Tok) :
    path.flatMap a.emit = path.map a.one := by
  induction path with
  | nil => rfl
  | cons t path ih =>
      simp [List.flatMap_cons, emit_eq_singleton a t, ih]

theorem emit_flatMap_length (path : List Tok) :
    (path.flatMap a.emit).length = path.length := by
  rw [emit_flatMap_eq_map a path, List.length_map]

/-- The action of one token under `a.emit` at word `w` is the single flat
operator of its unique emitted legal control. -/
theorem tokAct_emit_apply (w : ℕ) (t : Tok) (y : Fin l.n → ZMod M) :
    tokAct (M := M) a.emit w t y
      = operator (M := M) (a.one t).1 (a.one t).2 w y := rfl

/-- Sequential token evaluation along a path equals running the operators
of the flat-mapped singleton controls, head token first (specialization
of `runOperators_flatMap_compile_eq_evalOps` to `a.emit`). -/
theorem runOperators_emit_flatMap (w : ℕ) (path : List Tok)
    (y : Fin l.n → ZMod M) :
    runOperators (M := M) w (path.flatMap a.emit) y
      = evalOps (tokAct (M := M) a.emit w) y path :=
  runOperators_flatMap_compile_eq_evalOps a.emit w path y

/-- The compiled paths of the actual `Compiler.family` program are the
formula paths flat-mapped through `a.emit` (equivalently, mapped through
`a.one`), and its source buffer is the unchanged `x`. -/
theorem family_toProgram_paths (f : Formula) (s q : ℕ) (x : Buffer)
    (hx : Full l x) :
    (a.family f s q x hx).toProgram.paths
        = (f.paths s q).map (fun path => path.flatMap a.emit) ∧
      (a.family f s q x hx).toProgram.paths
        = (f.paths s q).map (fun path => path.map a.one) ∧
      (a.family f s q x hx).toProgram.x = x := by
  refine ⟨rfl, ?_, rfl⟩
  apply List.map_congr_left
  intro path _
  exact emit_flatMap_eq_map a path

/-- **Main specialization.** The flat read at word `w` of the output of
the actual `Compiler.family` program is `evalPaths` of the token actions
`tokAct a.emit w` over the formula's active paths `f.paths s q`, every
path starting from the same flat read of the immutable source `x`.  This
is `PencilFamily.toProgram_readFlat_out_eq_evalPaths` specialized to
`compile = a.emit` (no new program semantics is proved here). -/
theorem family_toProgram_readFlat_eq_evalPaths
    (f : Formula) (s q : ℕ) (x : Buffer) (hx : Full l x)
    (hm : M = value l.p) {w : ℕ} (hwlt : w < l.k) :
    readFlat M (a.family f s q x hx).toProgram.out
        (a.family f s q x hx).toProgram.out_full.len w
      = evalPaths (tokAct (M := M) a.emit w)
          (readFlat M x hx.len w) (f.paths s q) :=
  (a.family f s q x hx).toProgram_readFlat_out_eq_evalPaths hm hwlt

/-- The same output, in the exact `Program.exact` form: the sum over the
compiled paths of `runOperators` applied to the flat read of the
*unchanged* source `x` — each compiled path starts from that same source
read, and the token actions are the singleton emitted controls. -/
theorem family_toProgram_readFlat_eq_sum_runOperators
    (f : Formula) (s q : ℕ) (x : Buffer) (hx : Full l x)
    (hm : M = value l.p) {w : ℕ} (hwlt : w < l.k) :
    readFlat M (a.family f s q x hx).toProgram.out
        (a.family f s q x hx).toProgram.out_full.len w
      = ((f.paths s q).map fun path =>
          runOperators (M := M) w (path.flatMap a.emit)
            (readFlat M x hx.len w)).sum := by
  rw [family_toProgram_readFlat_eq_evalPaths a f s q x hx hm hwlt]
  rw [evalPaths]
  congr 1
  apply List.map_congr_left
  intro path _
  exact (runOperators_emit_flatMap a w path _).symm

/-- Package: exactly one legal control per token under `a.emit`, the
compiled-path identification, and the exact output equation summed over
token-path evaluations on the immutable source. -/
theorem compiler_emit_spec (f : Formula) (s q : ℕ) (x : Buffer)
    (hx : Full l x) (hm : M = value l.p) {w : ℕ} (hwlt : w < l.k) :
    (∀ t : Tok, (a.emit t).length = 1 ∧ Legal l (a.one t).1 ∧
        a.one t ∈ a.emit t ∧ ∀ c ∈ a.emit t, c = a.one t) ∧
      (a.family f s q x hx).toProgram.paths
        = (f.paths s q).map (fun path => path.map a.one) ∧
      (a.family f s q x hx).toProgram.x = x ∧
      readFlat M (a.family f s q x hx).toProgram.out
          (a.family f s q x hx).toProgram.out_full.len w
        = evalPaths (tokAct (M := M) a.emit w)
            (readFlat M x hx.len w) (f.paths s q) ∧
      readFlat M (a.family f s q x hx).toProgram.out
          (a.family f s q x hx).toProgram.out_full.len w
        = ((f.paths s q).map fun path =>
            runOperators (M := M) w (path.flatMap a.emit)
              (readFlat M x hx.len w)).sum := by
  refine ⟨fun t => ⟨emit_length a t, emit_unique a t⟩,
    (family_toProgram_paths a f s q x hx).2.1,
    (family_toProgram_paths a f s q x hx).2.2,
    family_toProgram_readFlat_eq_evalPaths a f s q x hx hm hwlt,
    family_toProgram_readFlat_eq_sum_runOperators a f s q x hx hm hwlt⟩

#print axioms emit_unique
#print axioms emit_flatMap_eq_map
#print axioms tokAct_emit_apply
#print axioms family_toProgram_paths
#print axioms family_toProgram_readFlat_eq_evalPaths
#print axioms family_toProgram_readFlat_eq_sum_runOperators
#print axioms compiler_emit_spec

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
