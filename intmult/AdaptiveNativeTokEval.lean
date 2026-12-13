/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativePencilSum
import AdaptiveNativePencilProgram

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- The action of a single token at word coordinate `w`, for an arbitrary
compiler `compile` emitting legal controls: run the flat operators of the
controls compiled from that token, in order. -/
def tokAct (compile : Tok → List {c // Legal l c}) (w : ℕ) (tk : Tok) :
    (Fin l.n → ZMod M) → (Fin l.n → ZMod M) :=
  fun y => runOperators (M := M) w (compile tk) y

/-- Running operators over appended control lists composes them in order. -/
theorem runOperators_append (w : ℕ)
    (cs₁ cs₂ : List {c // Legal l c}) (y : Fin l.n → ZMod M) :
    runOperators (M := M) w (cs₁ ++ cs₂) y
      = runOperators (M := M) w cs₂ (runOperators (M := M) w cs₁ y) := by
  unfold runOperators
  rw [List.foldl_append]

/-- Running operators over the controls compiled from a token path (via
`flatMap compile`) is exactly sequential evaluation of the token actions
of that path, head token first.  Holds for every compiler. -/
theorem runOperators_flatMap_compile_eq_evalOps
    (compile : Tok → List {c // Legal l c}) (w : ℕ)
    (path : List Tok) (y : Fin l.n → ZMod M) :
    runOperators (M := M) w (path.flatMap compile) y
      = evalOps (tokAct (M := M) compile w) y path := by
  induction path generalizing y with
  | nil => rfl
  | cons tk path ih =>
      rw [List.flatMap_cons, runOperators_append, ih]
      rfl

/-- **Compiled pencil paths evaluate token paths.**  `Program.exact` for
`pencilProgram`: the flat read at word `w` of its output buffer equals
`evalPaths` of the token actions (each token acting by `runOperators`
over `compile tk`) over the active paths `f.paths s q`, all starting
from the flat read of the input buffer `x` at `w`.  For any compiler
`compile : Tok → List {c // Legal l c}`. -/
theorem pencilProgram_readFlat_out_eq_evalPaths
    (f : Formula) (s q k : ℕ)
    (compile : Tok → List {c // Legal l c})
    (hcompile : ∀ t, (compile t).length ≤ k)
    (x : Buffer) (hx : Full l x) (hw : 1 ≤ l.w)
    (hm : M = value l.p) {w : ℕ} (hwlt : w < l.k) :
    readFlat M
        (pencilProgram f s q k compile hcompile x hx hw).out
        (pencilProgram f s q k compile hcompile x hx hw).out_full.len w
      = evalPaths (tokAct (M := M) compile w)
          (readFlat M x hx.len w) (f.paths s q) := by
  rw [Program.exact (pencilProgram f s q k compile hcompile x hx hw) hm hwlt]
  show (((f.paths s q).map fun path => path.flatMap compile).map
      fun p => runOperators (M := M) w p (readFlat M x hx.len w)).sum
    = ((f.paths s q).map fun p => evalOps (tokAct (M := M) compile w)
        (readFlat M x hx.len w) p).sum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro path _
  exact runOperators_flatMap_compile_eq_evalOps compile w path _

/-- Family form of `pencilProgram_readFlat_out_eq_evalPaths`. -/
theorem PencilFamily.toProgram_readFlat_out_eq_evalPaths
    (a : PencilFamily) (hm : M = value a.l.p) {w : ℕ} (hwlt : w < a.l.k) :
    readFlat M a.toProgram.out a.toProgram.out_full.len w
      = evalPaths (tokAct (M := M) a.compile w)
          (readFlat M a.x a.hx.len w) (a.f.paths a.s a.q) :=
  pencilProgram_readFlat_out_eq_evalPaths a.f a.s a.q a.k a.compile
    a.hcompile a.x a.hx a.hw hm hwlt

#print axioms runOperators_flatMap_compile_eq_evalOps
#print axioms pencilProgram_readFlat_out_eq_evalPaths
#print axioms PencilFamily.toProgram_readFlat_out_eq_evalPaths

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
