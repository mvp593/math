/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintNormalize

/-! Two physically aligned tapes, one record at a time. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

variable {X Y H Z I : Type} [Codec X] [Codec Y] [Codec H] [Codec Z] [Inhabited X] [Inhabited Y]
  {R N : I → ℕ} {h : I → H} {x : Across N → X} {y : Across N → Y} {z : Across N → Z}

def align (p : List X × List Y) := (cutLists (ruler p.1,zipSafe default default p)).1

theorem align_easy : Easy (align (X := X) (Y := Y)) :=
  (easy_cut (Easy.fst.ruler.pair (Easy.zipSafe default default))).fstCompose

omit [Codec X] [Codec Y] in
theorem align_eq (x : Across N → X) (y : Across N → Y) (i : I) :
    align (stream x i,stream y i) = stream (fun j => (x j,y j)) i := by
  have h : (stream x i).length = (stream y i).length := by simp [stream]
  have e : align (stream x i,stream y i) = (stream x i).zip (stream y i) := by
    simp only [align,cutLists,ruler_length,zipSafe]
    rw [List.zip_append h,← show ((stream x i).zip (stream y i)).length = (stream x i).length by simp [h]]
    simp
  rw [e]
  apply List.ext_getElem (by simp [stream]); intros; simp [stream]

theorem mapBoth (hh : Dom R (fun i => size (h i)))
    (hx : Dom (fun j : Across N => R j.1) (fun j => size (x j)))
    (hy : Dom (fun j : Across N => R j.1) (fun j => size (y j)))
    (call : (localRegime hh (domPair hx hy)).Has z) :
    Fast R N (fun i => (h i,stream x i,stream y i)) (stream z) := by
  have hxy := (record_price hx).pair (record_price hy)
  have t := ((Fast.easy hxy align_easy).eq (align_eq x y)).right
    (show Fits R N h from Cost.small N hh)
  exact t.thenDo (mapWith hh (domPair hx hy) call)

#print axioms mapBoth
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
