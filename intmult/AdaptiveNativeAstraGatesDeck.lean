/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesRecipe

/-! Every route instruction acts on all private clocks in one physical row.
The selected source register is reused exactly as in `Recipe.walk`. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 85000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] prime

variable {A D : Type}

abbrev Fiber := AstraPivot.Vec (Mod (parameter := parameter) i) (B H i).C

def deck (u : Fin (pre (Jb H i))) (r : Fin (B H i).R) (X : A → Cell H i)
    (a : A) (t : Fin (T (Jb H i))) : Fiber H i := fun c =>
  (X a).atF (Mod (parameter := parameter) i) (site (sub H i u r c) t)

def route (src : D → A) (op : D → Instr H i) (X : A → Cell H i) (d : D) :=
  walk H i (X (src d)) (emit H i (op d))

def routeRows [Fintype D] (src : D → A) (op : D → Instr H i) (X : A → Cell H i) :=
  (Finset.univ : Finset D).toList.flatMap (fun d => entries H i (X (src d)) (emit H i (op d)))

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) [Fintype A] [Fintype D] (src : D → A) (op : D → Instr H i) (X : A → Cell H i)

abbrev instrRoute := StageScript.Program.route (E := Fiber H i) src op

include b v in
theorem route_deck {K : ℕ} (books : AstraPivot.Recipe.Books K (instrRoute H i src op)) :
    deck H i u r (route H i src op X) =
      AstraPivot.Recipe.walk (recipeAddress H i) (instrRoute H i src op) books (deck H i u r X) := by
  funext d t c
  exact read_recipe H i b u v r c (X (src d)) (op d) t (Mod (parameter := parameter) i)

theorem route_order : (routeRows H i src op X).flatMap EntryRow.ops =
    AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) (instrRoute H i src op) := by
  refine List.flatMap_assoc.trans ?_
  change _ = (Finset.univ : Finset D).toList.flatMap (fun d => AstraPivot.Gate.trace (emit H i (op d)))
  exact List.flatMap_congr (fun d _ => letters H i (X (src d)) (emit H i (op d)))

#print axioms route_deck
#print axioms route_order
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
