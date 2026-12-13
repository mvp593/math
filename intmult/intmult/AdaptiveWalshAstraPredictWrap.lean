/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictAll
import AdaptiveWalshAstraPredictPredictor

/-! Semantic saved-bank driver. The only externally supplied driver work
used on the reached log belongs to rectangles. The saved bank used in the
semantic recurrence is the actual argument of this predictor; the physical
command reads it from the maintained parked slot, never from advice. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Forecast
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Route
open private halfCount numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private turns_append from AdaptiveWalshAstraPredictReady
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable (p : Parent)

def inject (n : ℕ) (x y : p.Bank) : p.Bank := fun j =>
  walshGrainMulAdd (exactFraction (numeratorCoeff p.k n)) (x j) (y j)

def seed (saved : p.Bank) := inject p (walshWindowDegree p.k) saved (fun _ => 0)
def init (x : p.Bank) : p.Bank := fun j => walshGrainMulAdd (exactFraction (halfCount p.k)) (x j) 0

def single (saved x : p.Bank) : State p := (x,send (p.words saved))
def double (saved x y : p.Bank) : State p := (y,send (p.words x,p.words saved))

def wrap (saved : p.Bank) (d : Driver p) : Driver p where
  prog := d.prog
  work b u := match b.2 with
    | .start => single p u.1 (seed p u.1)
    | .pencil => double p saved u.1 (init p u.1)
    | .horner => single p saved (inject p b.1 saved u.1)
    | .finish => empty p (Phase.scale p u.1)
    | _ => d.work b u

def body (k n : ℕ) := charged k n ++ (freeList k).flatMap (sides n)

private theorem pass_split (k n : ℕ) : pass k n = [(n,.pencil)] ++ body k n ++ [(n,.horner)] := by
  simp only [Tape.pass,body,List.append_assoc]

theorem opcode_body {k n : ℕ} {b : Block k} (hb : b ∈ body k n) :
    2 ≤ (pin b).2.1.length ∧ (pin b).2.1.length ≤ 6 := by
  simp only [body,charged,chargedAt,common,sides,List.mem_append,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with ⟨i,_,v,_,rfl|rfl⟩ | ⟨f,_,rfl|rfl|rfl⟩ <;> simp [pin]

variable (d : Driver p) (src : CoreSource) (op : Cmd) (L : ℕ)

structure Run (bs : List (Block p.k)) (x y : State p) : Prop where
  out : bs.foldl (Tape.next p d src) x = y
  applied : ∀ u ∈ turns p d src bs x, Phase.Local op L p (mark p u.1) (packed p u.2)
    (packed p (d.work u.1 u.2))

namespace Run
variable {p d src op L} {x y z : State p} {bs cs : List (Block p.k)}

theorem nil : Run p d src op L [] x x := ⟨rfl, by simp [turns]⟩

theorem add (a : Run p d src op L bs x y) (b : Run p d src op L cs y z) :
    Run p d src op L (bs++cs) x z := by
  refine ⟨by rw [List.foldl_append,a.out,b.out],?_⟩
  rw [turns_append,a.out]
  intro u hu
  exact (List.mem_append.mp hu).elim (a.applied u) (b.applied u)

theorem singleton {b : Block p.k} (hv : req (scheduledFreeRoles p.k) b = [])
    (h : d.work b x = y) (localRun : Phase.Local op L p (mark p b) (packed p x) (packed p y)) :
    Run p d src op L [b] x y := by
  refine ⟨by simp only [List.foldl_cons,List.foldl_nil,Tape.next,visits,hv,List.map_nil,h,Prod.mk.eta],?_⟩
  intro u hu
  simp only [turns,List.mem_singleton] at hu
  subst u
  simpa only [h] using localRun
end Run

variable (saved : p.Bank)

/-- Only ordinary commands between the actual ordered child contacts, plus
restoration of the two parked banks at the end of the rectangle sweep. -/
structure Rectangles (n : ℕ) (x total : p.Bank) : Prop where
  restored : (body p.k n).foldl (Tape.next p (wrap p saved d) src) (double p saved x (init p x)) =
    double p saved x total
  localRun : ∀ u ∈ turns p (wrap p saved d) src (body p.k n) (double p saved x (init p x)),
    Ordinary op (L*p.volume) (mark p u.1) (packed p u.2) (packed p (d.work u.1 u.2))

theorem rectangles {n : ℕ} {x total : p.Bank} (r : Rectangles p d src op L saved n x total) :
    Run p (wrap p saved d) src op L (body p.k n) (double p saved x (init p x)) (double p saved x total) := by
  refine ⟨r.restored,?_⟩
  intro u hu
  have ht := List.mem_map_of_mem (f := Prod.fst) hu
  rw [project] at ht
  have h := opcode_body ht
  have e : (wrap p saved d).work u.1 u.2 = d.work u.1 u.2 := by
    obtain ⟨⟨i,k⟩,s⟩ := u
    cases k <;> simp [wrap,pin] at h ⊢
  rw [e]
  exact .rectangle h.1 h.2 (r.localRun u hu)

#print axioms rectangles
end
end AdaptiveTape.SharedExecution.AstraPredict.Forecast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
