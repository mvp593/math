/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShuffle

/-! Separate reindexing from the exact final sign on each physical record.
No sign multiplication is pushed through a rounded arithmetic operation. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AstraWeighted
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent}

def relocate (s : Chart P.k) (x : P.Bank) : P.Bank :=
  liftRows (fun a v b z => a v b ((s v).pull z)) x

def negative (s : Chart P.k) (i : Fin (extent P)) : Bool :=
  let a := (placeRank P).symm ((physical P).symm i).2
  decide ((s a.1.2).sign a.2.1 ≠ 1)

def mask (P : Parent) (s : Chart P.k) := List.ofFn (negative (P := P) s)

theorem route_sign (s : Chart P.k) (x : P.Bank) (i : Fin (extent P)) :
    routeBank s x i = bif negative (P := P) s i then -(relocate s x i) else relocate s x i := by
  unfold routeBank relocate liftRows write negative shuffle Signed.act
  dsimp only
  split <;> simp_all

private def flip (z : Bool × Dusk.Pair) := bif z.1 then Dusk.lower z.2 else z.2
private def applySigns := lock id false (([],[]) : Dusk.Pair)

private theorem compiled : Easy (fun z => (applySigns z).map flip) :=
  (easy_lock id Easy.identity false ([],[])).compose
    (show Easy flip from Easy.ifst Easy.identity Dusk.lower_easy).mapping

theorem apply_mask (s : Chart P.k) (x : P.Bank) :
    (applySigns (mask P s, P.words (relocate s x))).map flip = P.words (routeBank s x) := by
  simp only [mask,Parent.words,applySigns,lock,List.ofFn_eq_map,fair,List.map_map,Function.comp_def,id_eq]
  apply List.map_congr_left
  intro i _
  rw [route_sign]
  cases negative (P := P) s i <;> simp [flip,Dusk.lowered]

theorem polarity {I : Type} (p : I → Parent) (s : (i : I) → Chart (p i).k)
    (x : (i : I) → (p i).Bank) :
    BoundedTask (fun i => (p i).volume) (fun i => (p i).volume)
      (fun i => .fork (send (mask (p i) (s i))) (bank (relocate (s i) (x i))))
      (fun i => bank (routeBank (s i) (x i))) := by
  let input i := (mask (p i) (s i),(p i).words (relocate (s i) (x i)))
  have h (i : I) : size (input i) ≤ 3*(p i).volume+1 := by
    have h₁ : size (mask (p i) (s i)) ≤ 2 * (p i).volume := by
      simp only [mask,Bits.size_word,List.length_ofFn,extent,Parent.volume]
      ring_nf; omega
    have h₂ := (p i).words_le (relocate (s i) (x i))
    unfold input; rw [size_prod]; dsimp only; omega
  have run : BoundedTask (fun i => size (input i)) (fun i => size (input i)+size (input i))
      (fun i => send (input i)) (fun i => bank (routeBank (s i) (x i))) :=
    (BoundedTask.of_time (compiled.on input)).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => congrArg send (apply_mask (s i) (x i)))
  exact run.bound 3 6 (fun i => by have := h i; omega) (fun i => by have := h i; omega)

#print axioms route_sign
#print axioms polarity
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
