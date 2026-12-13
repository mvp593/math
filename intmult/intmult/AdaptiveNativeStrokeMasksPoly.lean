/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLabelPack
import AdaptiveNativeStrokeSupport
import AdaptiveNativePolyMul

/-! # Stroke masks polynomial: all binary words filtered by popcount

Per chapters 03 (§§1,3: elementary enumerations, polynomial in the
parameters) and 04 (§1: finite loops by construction) of
`intmult-handoff/completion-proof`.

For *arbitrary* `h p : ℕ` (no value hardcoded):

* take `StrokeLabelPack.wordsT` on `(tally 2, tally h, tally (2^h))`,
  the Poly pack of all `h`-digit binary words;
* convert each tally digit to `Bool` by nonemptiness;
* count the `true` digits as a tally (`popTally`) and keep exactly the
  words whose popcount tally equals `tally p`.

The resulting `masksPoly` is `Poly` on input
`(tally h, tally p, tally (2^h))` (the constant `tally 2` is generated
internally), and on that input it equals
`(supportList h p).map maskOfSupport`, via
`StrokeSupport.encodingBool_eq_map_maskOfSupport`.

Namespace `AdaptiveTape.StrokeMinor.MasksPoly34`. No downstream
imports, no `sorry`/`admit`/extra axioms/`native_decide`. -/

namespace AdaptiveTape.StrokeMinor.MasksPoly34

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.LabelPack30
open AdaptiveTape.StrokeMinor.SupportCover

/-! ## Tally digit to Bool by nonemptiness -/

/-- A tally digit read as a bit: nonempty is `true`. -/
def nonemptyTally (t : Tally) : Bool := !t.isEmpty

theorem nonemptyTally_easy : Easy nonemptyTally := by
  have h : Easy (List.casesOn (motive := fun _ : Tally => Bool) · false
      (fun _ _ => true)) :=
    Easy.listCase false (Easy.const true)
  have heq : (List.casesOn (motive := fun _ : Tally => Bool) · false
        (fun _ _ => true)) = nonemptyTally := by
    funext t
    cases t <;> rfl
  rw [heq] at h
  exact h

theorem nonemptyTally_poly : Poly nonemptyTally := nonemptyTally_easy.poly

theorem nonemptyTally_tally (n : ℕ) :
    nonemptyTally (tally n) = decide (0 < n) := by
  cases n <;> simp [nonemptyTally, tally]

/-- The Bool word read off a tally word, digitwise by nonemptiness. -/
def wordBool (w : List Tally) : List Bool := w.map nonemptyTally

theorem wordBool_poly : Poly wordBool :=
  Poly.maps nonemptyTally nonemptyTally_poly

theorem wordBool_tally_fin2 {h : ℕ} (i : Fin (2 ^ h)) :
    wordBool (List.ofFn fun j : Fin h =>
        tally (((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm i) j).val)
      = SupportCover.maskVec h i := by
  unfold wordBool SupportCover.maskVec
  rw [List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [nonemptyTally_tally]
  have hj := (((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm i) j).isLt
  apply decide_eq_decide.mpr
  constructor
  · intro hpos
    apply Fin.ext
    simp only [Fin.val_one]
    omega
  · intro h1
    have hv : (((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm i) j).val = 1 := by
      rw [h1]
      rfl
    omega

/-! ## Popcount as a tally -/

/-- Popcount of a tally word, as a tally: count nonempty digits. -/
def popTally (w : List Tally) : Tally :=
  ((wordBool w).filter id).map (fun _ => ())

theorem popTally_poly : Poly popTally := by
  have hfilter : Poly (List.filter (id : Bool → Bool)) :=
    Poly.filter id (by fun_prop)
  have hmark : Poly (fun l : List Bool => l.map (fun _ => ())) :=
    (Easy.ruler Easy.identity).poly
  exact (wordBool_poly.compose hfilter).compose hmark

theorem popTally_length (w : List Tally) :
    (popTally w).length = SupportCover.popcount (wordBool w) := by
  unfold popTally SupportCover.popcount
  rw [List.length_map, List.countP_eq_length_filter]
  rfl

/-! ## Tagged words: (Bool word, popcount test) -/

/-- Tag a tally word with its Bool reading and the popcount-equality
test against the target tally. -/
def tagged (q : Tally × List Tally) : List Bool × Bool :=
  (wordBool q.2, decide (popTally q.2 = q.1))

theorem tagged_poly : Poly tagged := by
  have h1 : Poly (fun q : Tally × List Tally => wordBool q.2) :=
    Easy.snd.poly.compose wordBool_poly
  have htest : Poly (fun q : Tally × List Tally =>
      decide (popTally q.2 = q.1)) := by
    have hlink : Poly (fun q : Tally × List Tally =>
        decide ((popTally q.2).length = q.1.length)) := by
      have hprep : Poly (fun q : Tally × List Tally => (popTally q.2, q.1)) :=
        (Easy.snd.poly.compose popTally_poly).pair Easy.fst.poly
      exact hprep.compose Iter.linked.poly
    have heq : (fun q : Tally × List Tally =>
          decide ((popTally q.2).length = q.1.length))
        = (fun q : Tally × List Tally => decide (popTally q.2 = q.1)) := by
      funext q
      congr 1
      apply propext
      constructor
      · intro hl
        exact tally_eq_of_length hl
      · intro he
        rw [he]
    rw [heq] at hlink
    exact hlink
  exact h1.pair htest

theorem tagged_snd_eq (p : ℕ) (w : List Tally) :
    (tagged (tally p, w)).2
      = decide (SupportCover.popcount (wordBool w) = p) := by
  show decide (popTally w = tally p) = decide (SupportCover.popcount (wordBool w) = p)
  apply decide_eq_decide.mpr
  constructor
  · intro he
    have hl := congrArg List.length he
    rw [popTally_length, tally_length] at hl
    exact hl
  · intro hp
    apply tally_eq_of_length
    rw [popTally_length, tally_length, hp]

/-! ## The masks polynomial -/

/-- `masksPoly (t_h, t_p, t_bound)`: enumerate all binary `h`-words via
`wordsT` at base `2`, tag each with its popcount test against `t_p`,
keep the accepted ones, and read them as Bool words. -/
def masksPoly (q : Tally × Tally × Tally) : List (List Bool) :=
  ((polyPush tagged (q.2.1, wordsT (tally 2, q.1, q.2.2))).filter Prod.snd).map
    Prod.fst

theorem masksPoly_poly : Poly masksPoly := by
  have hwords : Poly (fun q : Tally × Tally × Tally =>
      wordsT (tally 2, q.1, q.2.2)) := by
    have hprep : Poly (fun q : Tally × Tally × Tally =>
        (tally 2, q.1, q.2.2)) := by
      have he : Easy (fun q : Tally × Tally × Tally =>
          (tally 2, q.1, q.2.2)) := by fun_prop
      exact he.poly
    exact hprep.compose wordsT_poly
  have hfst : Poly (fun q : Tally × Tally × Tally => q.2.1) :=
    (by fun_prop : Easy (fun q : Tally × Tally × Tally => q.2.1)).poly
  have hpair : Poly (fun q : Tally × Tally × Tally =>
      (q.2.1, wordsT (tally 2, q.1, q.2.2))) :=
    hfst.pair hwords
  have hpush : Poly (polyPush tagged) :=
    Poly.push ([] : Tally) ([] : List Tally) tagged_poly
  have hfilter : Poly (List.filter (Prod.snd : List Bool × Bool → Bool)) :=
    Poly.filter Prod.snd (by fun_prop)
  have hmap : Poly (List.map (Prod.fst : List Bool × Bool → List Bool)) :=
    Poly.maps Prod.fst (by fun_prop)
  unfold masksPoly
  exact ((hpair.compose hpush).compose hfilter).compose hmap

/-! ## Extensional correctness -/

theorem filtered_tagged_eq (p : ℕ) (ws : List (List Tally)) :
    ((ws.map (fun w => tagged (tally p, w))).filter Prod.snd).map Prod.fst
      = (ws.map wordBool).filter
          (fun b => decide (SupportCover.popcount b = p)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.map_cons, List.filter_cons, List.map_cons]
      rw [tagged_snd_eq]
      by_cases hp : SupportCover.popcount (wordBool w) = p
      · have hfst : (tagged (tally p, w)).1 = wordBool w := rfl
        simp [hfst, hp, ih]
      · simp [hp, ih]

theorem wordBool_wordsT (h : ℕ) :
    (wordsT (tally 2, tally h, tally (2 ^ h))).map wordBool
      = SupportCover.allMasks h := by
  rw [wordsT_tally]
  unfold SupportCover.allMasks
  rw [List.map_ofFn]
  congr 1
  funext i
  exact wordBool_tally_fin2 i

/-- **Main theorem**: for all `h p`, `masksPoly` is `Poly` and on
`(tally h, tally p, tally (2^h))` it outputs exactly the masks of all
supports in `supportList h p`, in `packEquiv` order. -/
theorem masksPoly_tally (h p : ℕ) :
    masksPoly (tally h, tally p, tally (2 ^ h))
      = (supportList h p).map maskOfSupport := by
  unfold masksPoly polyPush
  simp only []
  rw [filtered_tagged_eq, wordBool_wordsT]
  exact encodingBool_eq_map_maskOfSupport h p

/-- Length of the mask list: `Nat.choose h p` masks. -/
theorem masksPoly_tally_length (h p : ℕ) :
    (masksPoly (tally h, tally p, tally (2 ^ h))).length = Nat.choose h p := by
  rw [masksPoly_tally, List.length_map, supportList_length]

/-- Headline: generation theorem, uniformly in all parameters. -/
theorem masks_generation_main (h p : ℕ) :
    Poly masksPoly ∧
    masksPoly (tally h, tally p, tally (2 ^ h))
      = (supportList h p).map maskOfSupport ∧
    (masksPoly (tally h, tally p, tally (2 ^ h))).length = Nat.choose h p := by
  exact ⟨masksPoly_poly, masksPoly_tally h p, masksPoly_tally_length h p⟩

#print axioms nonemptyTally_easy
#print axioms wordBool_poly
#print axioms popTally_poly
#print axioms popTally_length
#print axioms tagged_poly
#print axioms masksPoly_poly
#print axioms masksPoly_tally
#print axioms masksPoly_tally_length
#print axioms masks_generation_main

end AdaptiveTape.StrokeMinor.MasksPoly34
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
