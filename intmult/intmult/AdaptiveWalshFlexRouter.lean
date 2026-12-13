/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexColumns
import AdaptiveWalshFlexReplay
import OAI.Computability.NearSquareRoot.BoundedProduct

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice AstraWeighted
noncomputable section
set_option maxHeartbeats 420000

variable {I : Type} (P : I → Parent) (s : (i : I) → Chart (P i).k)
    (key : (i : I) → Gate (P i).k → Tree)

def instructions (i : I) := Task.forest (key i) (program (s i))

def tickets (i : I) := Tree.fork (send (mask (P i) (s i))) (instructions P s key i)

abbrev Visit := (i : I) × {a // a ∈ program (s i)} × (P i).Bank

def Primitive (time space : I → ℕ) :=
  BoundedTask (fun z : Visit P s => time z.1) (fun z => space z.1)
    (fun z => .fork (key z.1 z.2.1) (bank z.2.2)) (fun z => bank (pass z.2.2 z.2.1))

theorem router {time space : I → ℕ} (one : Primitive P s key time space)
    (fits : ∀ i, (instructions P s key i).count ≤ space i)
    (room : ∀ i, (P i).volume ≤ space i) (x : (i : I) → (P i).Bank) :
    BoundedTask (fun i => labelWidth (P i).k * (A (P i).k * (A (P i).k + 3)) * time i + space i)
      space (fun i => .fork (send (mask (P i) (s i))) (.fork (instructions P s key i) (bank (x i))))
      (fun i => bank (routeBank (s i) (x i))) := by
  have run := replay (D := fun i => (P i).Bank) (fun i => program (s i)) key (fun _ => bank)
    (fun _ => pass) x time space one fits (fun i d => ((P i).words_le d).trans (room i))
  have read : BoundedTask (fun i => (program (s i)).length * time i + space i) space
      (fun i => .fork (instructions P s key i) (bank (x i))) (fun i => bank (relocate (s i) (x i))) :=
    run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i => congrArg bank (program_result (s i) (x i)))
  have sizeMask (i : I) : (send (mask (P i) (s i))).count ≤ 2 * space i := by
    apply le_trans _ (Nat.mul_le_mul_left 2 (room i))
    change size (mask (P i) (s i)) ≤ _
    simp only [mask,Bits.size_word,List.length_ofFn,extent,Parent.volume]
    ring_nf; omega
  apply ((read.right (fun i => send (mask (P i) (s i)))).compose (polarity P s x)).bound 4 3
  · intro i
    have := Nat.mul_le_mul_right (time i) (program_length (s i))
    have := sizeMask i
    have := room i
    omega
  · intro i
    have := sizeMask i
    have := room i
    omega

#print axioms router
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
