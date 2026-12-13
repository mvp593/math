/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI
import AdaptiveNativePencilReal

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
noncomputable section

/-- The explicit `PencilFamily` supplied by one `Slice` read. -/
def sliceFamily (a : Slice) (s q : ℕ) (x : Buffer) (hx : Full a.limits x) :
    PencilFamily :=
  a.family s q x hx

/-- **Weighted readback equals the `Slice.layout.compiler` action.**
For a slice `a`, stage `s`, word `w < a.k`, query values `t`, and a full
buffer `x`, applying the ABI `action` of `a.layout.compiler` at width
`w`, query bound `a.m`, formula `a.tree`, and stage `s` to the flat read
of `x` is the sum over `q ∈ Finset.range (a.m + 1)` of `termVal t q`
times the flat read of the actual `Program` output for the explicit
family at `(s, q)`.  Each summand is identified by `Slice.read`. -/
theorem action_slice_readFlat_eq_sum_readFlat (a : Slice) (s : ℕ)
    (t : ℕ → ZMod a.p) (x : Buffer) (hx : Full a.limits x)
    {w : ℕ} (hw : w < a.k) :
    action a.layout.compiler w a.m t a.tree s
        (readFlat a.p x hx.len w)
      = ∑ q ∈ Finset.range (a.m + 1), Formula.termVal t q •
          readFlat a.p (a.family s q x hx).toProgram.out
            (a.family s q x hx).toProgram.out_full.len w := by
  unfold action
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [LinearMap.smul_apply, evalPathsLinearMap_apply, ← a.read s q x hx hw]
  exact rfl

/-- Index type for the explicit slice families: a slice, stage, query,
buffer, and its fullness proof. -/
structure ReadInput where
  a : Slice
  s : ℕ
  q : ℕ
  x : Buffer
  hx : Full a.limits x

namespace ReadInput

/-- The explicit `PencilFamily` of a read input. -/
def family (i : ReadInput) : PencilFamily :=
  sliceFamily i.a i.s i.q i.x i.hx

/-- The actual program output read of a read input at word `w`. -/
def outRead (i : ReadInput) {w : ℕ} (_hw : w < i.a.k) :
    Vec i.a.p i.a.limits.n :=
  readFlat i.a.p (i.family.toProgram.out) i.family.toProgram.out_full.len w

end ReadInput

/-- **Uniform `BoundedTask` for all explicit slice read families.**
Obtained by restricting `PencilFamily.pencil_uniform_task` along
`ReadInput.family`; the input is the program's input wire and the
output is the wire of its actual output. -/
theorem read_uniform_task :
    ∃ d : ℕ, 2 ≤ d ∧ BoundedTask
      (fun i : ReadInput => i.family.clock d)
      (fun i : ReadInput => i.family.clock d)
      (fun i : ReadInput => send i.family.toProgram.wire)
      (fun i : ReadInput => send i.family.toProgram.out) := by
  obtain ⟨d, hd, H⟩ := pencil_uniform_task
  exact ⟨d, hd, H.on ReadInput.family⟩

/-- The uniform task specialised to one fixed slice `a`: for every
stage, query, and full buffer, the explicit family of that read is a
`BoundedTask` with the uniform clock at the same `d`. -/
theorem read_uniform_task_slice (a : Slice) (s q : ℕ) (x : Buffer)
    (hx : Full a.limits x) :
    ∃ d : ℕ, 2 ≤ d ∧ BoundedTask
      (fun _ : Unit => (sliceFamily a s q x hx).clock d)
      (fun _ : Unit => (sliceFamily a s q x hx).clock d)
      (fun _ : Unit => send (sliceFamily a s q x hx).toProgram.wire)
      (fun _ : Unit => send (sliceFamily a s q x hx).toProgram.out) := by
  obtain ⟨d, hd, H⟩ := read_uniform_task
  exact ⟨d, hd, H.on (fun _ : Unit =>
    (⟨a, s, q, x, hx⟩ : ReadInput))⟩

#print axioms action_slice_readFlat_eq_sum_readFlat
#print axioms read_uniform_task
#print axioms read_uniform_task_slice

end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
