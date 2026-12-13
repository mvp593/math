/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRowIndex

/-! Generate the field basis and node bank and evaluate a packed shift row. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

abbrev PackedWalshShiftIndex := Σ k : ℕ, Fin (walshShiftCount k)

private abbrev PackedShiftPayload := (Tally × Tally) × Word

private def packedShiftPayload (i : PackedWalshShiftIndex) : PackedShiftPayload :=
  let k := i.1
  ((tally (walshQueryCount k),tally (walshShiftMoment k)),
    phrase (walshShiftDegree k * walshShiftMoment k) i.2.val)

/-- The unary header gives the field degree, the trial divisor limit, the
node count and the coefficient count, followed by the packed row index. -/
def packedWalshShiftHeader (i : PackedWalshShiftIndex) : (Tally × Tally) × PackedShiftPayload :=
  ((tally (walshShiftDegree i.1),tally (walshShiftDegree i.1 / 2)),packedShiftPayload i)

private abbrev ShiftRowBank := List Word × (Word × (Tally × PackedShiftPayload))

private def evaluatePackedShift (p : ShiftRowBank) : Word :=
  let payload := p.2.2.2
  let nodes := (cutLists (payload.1.1,p.1)).1
  let coeffs := binaryCoefficientBlocks ((p.2.2.1,payload.1.2),payload.2)
  binaryWordShiftRow ((p.2.1,coeffs),nodes)

private theorem evaluatePackedShift_poly : Poly evaluatePackedShift := by
  have nodeInput : Easy (fun p : ShiftRowBank => (p.2.2.2.1.1,p.1)) := by fun_prop
  have nodes := (easy_cut nodeInput).compose Easy.fst
  have input : Easy (fun p : ShiftRowBank => ((p.2.2.1,p.2.2.2.1.2),p.2.2.2.2)) := by fun_prop
  have coeffs := input.poly.compose binaryCoefficientBlocks_poly
  have modulus : Easy (fun p : ShiftRowBank => p.2.1) := by fun_prop
  exact ((modulus.poly.pair coeffs).pair nodes.poly).compose binaryWordShiftRow_poly

private def generatedShiftBank (i : PackedWalshShiftIndex) : ShiftRowBank :=
  let k := i.1
  (scalingRunWords (walshShiftDegree k),
    (binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k),
      (tally (walshShiftDegree k),packedShiftPayload i)))

def generatedWalshShiftRow (i : PackedWalshShiftIndex) : Word :=
  evaluatePackedShift (generatedShiftBank i)

def packedWalshShiftScale (i : PackedWalshShiftIndex) : ℕ :=
  size (packedWalshShiftHeader i) + binarySearchScale (walshShiftDegree i.1)

private theorem taskOutputDom {I : Type*} {p t : I → ℕ} {x y : I → Tree}
    (h : Task t x y) (hx : Dom p (fun i => (x i).count)) (ht : Dom p t) :
    Dom p (fun i => (y i).count) := by
  obtain ⟨C, hc⟩ := h.sizeBound
  exact (hx.add ((Dom.const p C).mul (ht.add (Dom.const p 1)))).mono hc

private theorem generatedShiftBank_task :
    Task.BT packedWalshShiftScale (fun i => send (packedWalshShiftHeader i))
      (fun i => send (generatedShiftBank i)) := by
  let degree (i : PackedWalshShiftIndex) := tally (walshShiftDegree i.1)
  let park (i : PackedWalshShiftIndex) := (degree i,packedShiftPayload i)
  let q (i : PackedWalshShiftIndex) := binaryMonicWord (walshShiftDegree i.1) (walshShiftModulusWord i.1)
  let y (i : PackedWalshShiftIndex) := ((true,q i),park i)
  let dup (p : (Tally × Tally) × PackedShiftPayload) := (p.1,(p.1.1,p.2))
  let reorder (p : (Bool × Word) × (Tally × PackedShiftPayload)) := (p.2.1,(p.1.2,p.2))
  have hdup : Easy dup := by unfold dup; fun_prop
  have horder : Easy reorder := by unfold reorder; fun_prop
  obtain ⟨C₁, e₁, modulus⟩ := walshShiftModulusTape_task
  let t₁ (i : PackedWalshShiftIndex) := C₁ * (binarySearchScale (walshShiftDegree i.1) + 1) ^ e₁
  have select : Task t₁ (fun i => send (dup (packedWalshShiftHeader i))) (fun i => send (y i)) := by
    apply ((modulus.on (fun i : PackedWalshShiftIndex => i.1)).left (fun i => send (park i))).conform
    all_goals intro i; rfl
  let t₂ (i : PackedWalshShiftIndex) := 12 * binarySearchScale (walshShiftDegree i.1)
  have enumerate : Task t₂ (fun i => send (reorder (y i))) (fun i => send (generatedShiftBank i)) := by
    refine ((scalingRunWords_task.on degree).left (fun i => send (q i,park i))).conform ?_
      (fun _ => rfl) (fun i => by simp [generatedShiftBank, q, park, degree, tally_length])
    intro i
    simp [degree, t₂, binarySearchScale, tally_length, Nat.mul_assoc]
  have first := (hdup.on packedWalshShiftHeader).compose select
  have rest := (horder.on y).compose enumerate
  have prepare := first.compose rest
  have inputDom : Dom packedWalshShiftScale (fun i => size (packedWalshShiftHeader i)) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have fieldDom : Dom packedWalshShiftScale (fun i => binarySearchScale (walshShiftDegree i.1)) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have searchDom : Dom packedWalshShiftScale t₁ := (Dom.const _ C₁).mul ((fieldDom.add (Dom.const _ 1)).pow e₁)
  have firstDom := inputDom.add searchDom
  have middleDom : Dom packedWalshShiftScale (fun i => size (y i)) := taskOutputDom first inputDom firstDom
  have nodesDom : Dom packedWalshShiftScale t₂ := (Dom.const _ 12).mul fieldDom
  exact ⟨_, firstDom.add (middleDom.add nodesDom), prepare⟩

/-- A single machine takes the compact row index and generates its modulus,
nodes, coefficients and the resulting shift bits. -/
theorem generatedWalshShiftRow_bounded :
    ∃ C e : ℕ,
      let budget (i : PackedWalshShiftIndex) := C * (packedWalshShiftScale i + 1) ^ e
      BoundedTask budget (fun i => size (packedWalshShiftHeader i) + budget i)
        (fun i => send (packedWalshShiftHeader i)) (fun i => send (generatedWalshShiftRow i)) := by
  obtain ⟨_, prepDom, prepare⟩ := generatedShiftBank_task
  have inputDom : Dom packedWalshShiftScale (fun i => size (packedWalshShiftHeader i)) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have bankDom : Dom packedWalshShiftScale (fun i => size (generatedShiftBank i)) :=
    taskOutputDom prepare inputDom prepDom
  obtain ⟨t, ht, run⟩ := evaluatePackedShift_poly
  have finishDom := (ht.map generatedShiftBank).sub bankDom
  obtain ⟨e, C, bound⟩ := prepDom.add finishDom
  exact ⟨C, e, BoundedTask.of_time ((prepare.compose (run.on generatedShiftBank)).mono bound)⟩

theorem packedWalshShiftScale_le (i : PackedWalshShiftIndex) :
    packedWalshShiftScale i ≤ 64 * walshQueryCount i.1 ^ 2 := by
  let d := walshShiftDegree i.1
  let m := walshQueryCount i.1
  have hscale : binarySearchScale d ≤ 2 * m ^ 2 := walshShiftModulusTape_scale i.1
  have hd : d ≤ m := by
    change Nat.clog 2 (walshQueryCount i.1) ≤ walshQueryCount i.1
    rw [walshQueryCount_clog, walshQueryCount]
    have := Nat.lt_two_pow_self (n := walshQueryExponent i.1)
    omega
  have hm : 1 ≤ m := by simp [m, walshQueryCount]
  have hhalf := Nat.div_le_self d 2
  have hd2 := Nat.mul_self_le_mul_self hd
  have hm2 := Nat.le_mul_of_pos_right m hm
  simp only [packedWalshShiftScale, packedWalshShiftHeader, packedShiftPayload, size_prod,
    size_tally, tally_length, size_word, phrase_length, walshShiftMoment]
  change _ + binarySearchScale d ≤ 64 * m ^ 2
  nlinarith

/-- Both the row generation time and its private tape usage are polynomial
in the query count, uniformly in the row index. -/
theorem generatedWalshShiftRow_queryBudget :
    ∃ C e : ℕ,
      let budget (i : PackedWalshShiftIndex) := C * (walshQueryCount i.1 + 1) ^ e
      BoundedTask budget budget (fun i => send (packedWalshShiftHeader i))
        (fun i => send (generatedWalshShiftRow i)) := by
  let m (i : PackedWalshShiftIndex) := walshQueryCount i.1
  have scale : Dom m packedWalshShiftScale :=
    ((Dom.const m 64).mul ((Dom.base m).pow 2)).mono packedWalshShiftScale_le
  have header : Dom m (fun i => size (packedWalshShiftHeader i)) :=
    scale.mono (fun _ => Nat.le_add_right ..)
  obtain ⟨C₀, e₀, task⟩ := generatedWalshShiftRow_bounded
  have run : Dom m (fun i => C₀ * (packedWalshShiftScale i + 1) ^ e₀) :=
    (Dom.const m C₀).mul ((scale.add (Dom.const m 1)).pow e₀)
  obtain ⟨e, C, bound⟩ := header.add run
  exact ⟨C, e, task.mono (fun i => (Nat.le_add_left ..).trans (bound i)) bound⟩

private theorem shiftNodeBank_eq (d m : ℕ) (hm : m ≤ 2 ^ d) :
    (scalingRunWords d).take m = List.ofFn (fun j : Fin m => phrase d j.val) := by
  rw [scalingRunWords, ← List.map_take, List.take_range, min_eq_left hm]
  apply List.ext_getElem
  · simp
  · intro j hl hr
    simp

theorem generatedWalshShiftRow_correct (i : PackedWalshShiftIndex) :
    let k := i.1
    let g := walshShiftModulus k
    let hg : g.Monic := (walshShiftModulus_spec k).1
    letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
    ∀ (hpos : 0 < g.natDegree) (hm : walshQueryCount k ≤ 2 ^ g.natDegree)
      (hr : walshShiftCount k = (2 ^ g.natDegree) ^ walshShiftMoment k),
      generatedWalshShiftRow i = List.ofFn (fun j =>
        predictorShift (shiftFieldProject hg ⟨0,hpos⟩) (shiftFieldNodes hg hm)
          (shiftFieldRowOrder hg (walshShiftMoment k) (i.2.cast hr)) j == 1) := by
  intro k g hg hpos hm hr
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  have hd : g.natDegree = walshShiftDegree k := (walshShiftModulus_spec k).2.2
  have hn : walshQueryCount k ≤ 2 ^ walshShiftDegree k := by rw [← hd]; exact hm
  let r : Fin ((2 ^ walshShiftDegree k) ^ walshShiftMoment k) := i.2
  have h := binaryWordShiftRow_correct k hpos hm (i.2.cast hr)
  have hcoeff : List.ofFn (fun j : Fin (walshShiftMoment k) =>
      phrase g.natDegree (finFunctionFinEquiv.symm (i.2.cast hr) j).val) =
      List.ofFn (fun j : Fin (walshShiftMoment k) => phrase (walshShiftDegree k) (finFunctionFinEquiv.symm r j).val) := by
    apply congrArg List.ofFn
    funext j
    change phrase g.natDegree (i.2.val / (2 ^ g.natDegree) ^ j.val % 2 ^ g.natDegree) =
      phrase (walshShiftDegree k) (r.val / (2 ^ walshShiftDegree k) ^ j.val % 2 ^ walshShiftDegree k)
    rw [hd]
  dsimp only [generatedWalshShiftRow, evaluatePackedShift, generatedShiftBank, packedShiftPayload,
    cutLists, Prod.fst, Prod.snd]
  have hnodes : List.ofFn (fun j : Fin (walshQueryCount k) => phrase (walshShiftDegree k) j.val) =
      List.ofFn (fun j : Fin (walshQueryCount k) => phrase g.natDegree j.val) := by rw [hd]
  rw [tally_length, shiftNodeBank_eq _ _ hn,
    binaryCoefficientBlocks_correct (walshShiftDegree k) (walshShiftMoment k) r, ← hcoeff, hnodes]
  exact h

end AdaptiveTape

#print axioms AdaptiveTape.generatedWalshShiftRow_bounded
#print axioms AdaptiveTape.packedWalshShiftScale_le
#print axioms AdaptiveTape.generatedWalshShiftRow_queryBudget
#print axioms AdaptiveTape.generatedWalshShiftRow_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
