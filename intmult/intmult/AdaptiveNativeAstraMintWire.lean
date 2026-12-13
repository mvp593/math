/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSlice

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
open NativePairLoop NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {I : Type} {r : Regime I} {a : I → Slice} {s q : I → ℕ}

def allow (r : Regime I) (F : I → PencilFamily) (d C e : ℕ) (i : I) :=
  C*(r.scale i+1)^e + (F i).clock d

/-- Keep the source parked until the controls and modulus have been minted.
The rearrangement is a linear codec map; the complete live input and output
are both charged against the program clock. -/
theorem attach (F : I → PencilFamily)
    (h : Mint r (fun i => ((F i).toProgram.raw,(F i).toProgram.l.p))) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C e, BoundedTask (allow r F d C e) (allow r F d C e)
      (fun i => Code.Tree.fork (r.header i) (send (F i).x))
      (fun i => send (F i).toProgram.wire) := by
  obtain ⟨t,ht,H⟩ := h
  obtain ⟨e,C,hC⟩ := r.gauge.add ht
  have assoc : Easy (fun y : (List (List Control) × Word) × Buffer => (y.1.1,y.1.2,y.2)) := by fun_prop
  let b (i : I) := ((F i).toProgram.raw,(F i).toProgram.l.p)
  have ready := BoundedTask.of_time ((H.left (fun i => send (F i).x)).compose
    (assoc.on (fun i => (b i,(F i).x))))
  have size (i : I) : Code.size (b i) + Code.size (F i).x + 1 ≤ 3000 * (F i).clock d := by
    have h₀ := ((F i).toProgram.sizes hd).1.trans (Nat.mul_le_mul_left _ ((F i).charge_le d))
    unfold Program.wire at h₀
    simp only [b,size_prod] at h₀ ⊢
    change Code.size (F i).toProgram.raw + (Code.size (F i).toProgram.l.p + Code.size (F i).x + 1) + 1 ≤ _ at h₀
    omega
  refine ⟨C,e,ready.bound 10000 10000 ?_ ?_⟩
  · intro i
    change t i + Code.size (b i) + Code.size (b i,(F i).x) + 1 ≤ _
    rw [size_prod (b i,(F i).x),allow]; have hi := hC i; have := size i; dsimp only at hi ⊢; omega
  · intro i
    change (r.header i).count + Code.size (F i).x + 1 +
      (t i + Code.size (b i) + Code.size (b i,(F i).x)) + 1 ≤ _
    rw [size_prod (b i,(F i).x),allow]; have hi := hC i; have := size i; dsimp only at hi ⊢; omega

/-- Actual producer of the input to `pencil_uniform_task`, with one fixed
command for the entire indexed family. -/
theorem Feed.wire (h : Feed r a s q) (x : I → Buffer) (hx : ∀ i, Full (a i).limits (x i))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C e, let F i := (a i).family (s i) (q i) (x i) (hx i)
      BoundedTask (allow r F d C e) (allow r F d C e)
        (fun i => Code.Tree.fork (r.header i) (send (x i)))
        (fun i => send (F i).toProgram.wire) :=
  attach _ (h.mint x hx) hd

/-- Materialize and execute one stage/query. No program code, site split,
coefficient, or threshold path is supplied to the command. -/
theorem Feed.execute (h : Feed r a s q) (x : I → Buffer) (hx : ∀ i, Full (a i).limits (x i)) :
    ∃ d C e, 2 ≤ d ∧
      let F i := (a i).family (s i) (q i) (x i) (hx i)
      BoundedTask (allow r F d C e) (allow r F d C e)
        (fun i => Code.Tree.fork (r.header i) (send (x i)))
        (fun i => send (F i).toProgram.out) := by
  obtain ⟨d,hd,run⟩ := pencil_uniform_task
  obtain ⟨C,e,pre⟩ := h.wire x hx hd
  let F i := (a i).family (s i) (q i) (x i) (hx i)
  refine ⟨d,C,e,hd,(pre.compose (run.on F)).bound 2 2 ?_ ?_⟩ <;>
    intro i <;> simp only [allow,F] <;> omega

#print axioms Feed.wire
#print axioms Feed.execute
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
