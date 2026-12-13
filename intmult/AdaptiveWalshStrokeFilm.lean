/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCharts
import AdaptiveWalshStrokeDriver
import AdaptiveWalshAstraWeightedLayout

/-! All five rounded transitions on the physical grouped bank. A row fixes
both spectators; only the label, shift and paired-column address are live. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private p axes_eq queries_eq from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private sourceOf weight from AdaptiveWalshFreeMiddleExecution
open private addrPush inputChart from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 1024

abbrev Rows (k h : ℕ) := WalshFilmLabel k → Shift k → Addr (A k) h → Record k
abbrev Group (P : Parent) := Fin (PhysicalWalshNode.groups (W P.k) P.s)
variable {k h : ℕ} {P : Parent}

def read (x : P.Bank) (g : Group P) (t : Fin P.s.suff) : Rows P.k (H P.k P.s) :=
  fun v b z => x (slot (p := P) ((g,v),z,t) b)

def write (P : Parent) (f : Group P → Fin P.s.suff → Rows P.k (H P.k P.s)) : P.Bank := fun i =>
  let u := (physical P).symm i
  let a := (placeRank P).symm u.2
  f a.1.1 a.2.2 a.1.2 u.1 a.2.1

@[simp] theorem read_write (f : Group P → Fin P.s.suff → Rows P.k (H P.k P.s))
    (g : Group P) (t : Fin P.s.suff) : read (write P f) g t = f g t := by
  funext v b z
  simp only [read,write,← physical_slot,Equiv.symm_apply_apply]

theorem ext {x y : P.Bank} (h : ∀ g t, read x g t = read y g t) : x = y := by
  funext i
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical P).surjective i
  obtain ⟨⟨⟨g,v⟩,z,t⟩,rfl⟩ := (placeRank P).surjective j
  rw [physical_slot]
  exact congrFun (congrFun (congrFun (h g t) v) b) z

def front (f : Rect k) (x : Rows k h) : Rows k h := fun v b =>
  (source_split f v).wings.right.chart.act (x v b)

def back (f : Rect k) (x a : Rows k h) : Rows k h := fun v b z =>
  (target_split f v).wings.left.chart.act (x v b) z + a v b z

def sendOne (f : Rect k) (x : Rows k h) (r : Coord k h) (j : Fin (p k+1))
    (v : WalshFilmLabel k) (a : Record k) : Record k :=
  if hv : v ∈ bitSources f.val then
    let e := (j,(⟨v,hv⟩ : {w : WalshFilmLabel k // w ∈ bitSources f.val}))
    let u := sourceOf f e r
    walshGrainMulAdd (exactFraction (weight f (walshRectangleAtCoefficientWord k (.inr f)) e r))
      (x u.1 u.2.1 u.2.2) a
  else a

def distribute (f : Rect k) (x : Rows k h) : Rows k h := fun w b z =>
  (List.finRange (p k+1)).foldl (fun a j => (Gather.labels k).foldl
    (fun t v => sendOne f x (w,b,z) j v t) a) 0

def middle (f : Rect k) (x : Rows k h) : Rows k h :=
  let y : Rows k h := fun v b => (source_split f v).wings.left.chart.act (x v b)
  fun w b => (target_split f w).wings.right.chart.act (distribute f y w b)

def endpoint (j : Fin (p k+1)) (v : WalshFilmLabel k) (out : Bool) (z : Addr (A k) h) :=
  let un := Equiv.cast (congrArg (fun n => Addr n h) (axes_eq k))
  un (addrPush (if out then inputChart j v else (inputChart j v).symm) (un.symm z))

def collect (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) (x : Rows k h) : Rows k h :=
  let sum := fun z => ((Gather.destinations r).map fun v => x v s (endpoint j v false z)).sum
  fun w b z => if w = scratchLabel k ∧ b = s then (common_split k).wings.right.chart.act sum z else 0

def scatter (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) (y a : Rows k h) : Rows k h :=
  let out := (common_split k).wings.left.chart.act (y (scratchLabel k) s)
  fun w b z => if w ∈ chargedEndpoint r ∧ b = s then
    walshGrainMulAdd (Lookup.chargedWord r (j.cast (queries_eq k)) s)
      (out (endpoint j w true z)) (a w b z) else a w b z

def ops (P : Parent) : Ops P where
  gather i d s x := write P fun g t => if hi : i < (chargedList P.k).length then
    if hd : d < p P.k+1 then collect ((chargedList P.k)[i]) ⟨d,hd⟩ s (read x g t) else 0 else 0
  scatter i d s y a := write P fun g t => if hi : i < (chargedList P.k).length then
    if hd : d < p P.k+1 then scatter ((chargedList P.k)[i]) ⟨d,hd⟩ s (read y g t) (read a g t) else 0 else 0
  front f x := write P fun g t => front f (read x g t)
  middle f x := write P fun g t => middle f (read x g t)
  back f y a := write P fun g t => back f (read y g t) (read a g t)

theorem gather_slot (i : ℕ) (hi : i < chargedRectCount P.k) (j : Fin (p P.k+1))
    (s : Shift P.k) (x : P.Bank) (g : Group P) (t : Fin P.s.suff) :
    read ((ops P).gather i j.val s x) g t = collect ((chargedList P.k)[i]'hi) j s (read x g t) := by
  simp only [ops,read_write,dite_eq_left (show i < (chargedList P.k).length from hi),dite_eq_left j.isLt]
  rfl

theorem scatter_slot (i : ℕ) (hi : i < chargedRectCount P.k) (j : Fin (p P.k+1))
    (s : Shift P.k) (y a : P.Bank) (g : Group P) (t : Fin P.s.suff) :
    read ((ops P).scatter i j.val s y a) g t =
      scatter ((chargedList P.k)[i]'hi) j s (read y g t) (read a g t) := by
  simp only [ops,read_write,dite_eq_left (show i < (chargedList P.k).length from hi),dite_eq_left j.isLt]
  rfl

#print axioms gather_slot
#print axioms scatter_slot
#print axioms ops
#print axioms read_write
#print axioms ext
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
