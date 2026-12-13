/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRepairSampleRead
import AdaptiveWalshTapeRepairPredictors

/-! Feed the selected live fractions to the generated Hermite correction solver. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
open private querySign from AdaptiveWalshHermite

/-- The check vectors carry the samples selected from the two live banks. -/
def walshLiveRepairChecks {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (a b : WalshSampleBank) : PackedWalshRepairChecks :=
  (tally (walshRepairChecks k), (walshRepairSampleRead sign a, walshRepairSampleRead sign b))

/-- The checked reader's padding and row order are the ones used by the
actual generated correction solver. -/
theorem generatedWalshCorrectionFromLiveBanks_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (a b : WalshSampleBank)
    (ha : a.length = walshShiftCount k) (hb : b.length = walshShiftCount k)
    (va : ∀ q ∈ a, hermiteFractionValid q) (vb : ∀ q ∈ b, hermiteFractionValid q) :
    let c₁ (i : Fin (walshRepairChecks k)) :=
      (walshRepairSampleRead sign a)[i.val]'(by rw [walshRepairSampleRead_length]; exact i.isLt)
    let c₂ (i : Fin (walshRepairChecks k)) :=
      (walshRepairSampleRead sign b)[i.val]'(by rw [walshRepairSampleRead_length]; exact i.isLt)
    let out := generatedWalshCorrectionFromChecks ((k, walshSignWord sign),
      walshLiveRepairChecks sign a b)
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn expected.1, List.ofFn expected.2) := by
  intro c₁ c₂ out expected
  have index (bank : WalshSampleBank) :
      (List.ofFn fun i : Fin (walshRepairChecks k) =>
        (walshRepairSampleRead sign bank)[i.val]'(by rw [walshRepairSampleRead_length]; exact i.isLt)) =
        walshRepairSampleRead sign bank := by
    apply List.ext_getElem
    · simp [walshRepairSampleRead_length]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
  have ok₁ (i : Fin (walshRepairChecks k)) : hermiteFractionValid (c₁ i) :=
    walshRepairSampleRead_valid sign a ha va _ (List.getElem_mem _)
  have ok₂ (i : Fin (walshRepairChecks k)) : hermiteFractionValid (c₂ i) :=
    walshRepairSampleRead_valid sign b hb vb _ (List.getElem_mem _)
  have e₁ : List.ofFn c₁ = walshRepairSampleRead sign a := index a
  have e₂ : List.ofFn c₂ = walshRepairSampleRead sign b := index b
  have h := generatedWalshCorrectionFromChecks_correct k sign c₁ c₂ ok₁ ok₂
  dsimp only at h
  rw [e₁, e₂] at h
  exact h

private abbrev CheckFamily := (k : ℕ) × (Fin (walshQueryCount k) → ZMod 2) ×
  (WalshSampleBank × WalshSampleBank)

private def liveCheckArgs (p : CheckFamily) := (p.1, walshSignWord p.2.1)

private def liveCheckInput (p : CheckFamily) :=
  (generatedWalshRepairHeader (liveCheckArgs p), (tally (walshRepairChecks p.1), p.2.2))

private abbrev CheckTape := PackedRepairHeader × (Tally × (WalshSampleBank × WalshSampleBank))

private def splitChecks (p : CheckTape) :
    (PackedRepairHeader × (Tally × WalshSampleBank)) ×
      ((PackedRepairHeader × (Tally × WalshSampleBank)) × (PackedRepairHeader × Tally)) :=
  ((p.1, (p.2.1, p.2.2.1)), ((p.1, (p.2.1, p.2.2.2)), (p.1, p.2.1)))

/-- Read the exceptional fractions from both banks, keeping the compact
header and count for the correction solver. The banks are actual inputs:
this does not assume the exceptional fractions have already been selected. -/
theorem walshLiveRepairChecks_bounded :
    let I := {p : CheckFamily // p.2.2.1.length = walshShiftCount p.1 ∧
      p.2.2.2.length = walshShiftCount p.1}
    ∃ t s : I → ℕ, BoundedTask t s
      (fun i => send (liveCheckInput i.val))
      (fun i => send (generatedWalshRepairHeader (liveCheckArgs i.val),
        walshLiveRepairChecks i.val.2.1 i.val.2.2.1 i.val.2.2.2)) := by
  intro I
  let p (i : I) := i.val
  let header (i : I) := (liveCheckInput (p i)).1
  let count (i : I) := (liveCheckInput (p i)).2.1
  let a (i : I) : WalshSampleReadInput := (liveCheckArgs (p i), (count i, (p i).2.2.1))
  let b (i : I) : WalshSampleReadInput := (liveCheckArgs (p i), (count i, (p i).2.2.2))
  let left (i : I) := generatedWalshRepairSampleRead (a i)
  let right (i : I) := generatedWalshRepairSampleRead (b i)
  let parked (i : I) := (header i,count i)
  let bx (i : I) := (header i,(b i).2)
  have split : Easy splitChecks := by unfold splitChecks; fun_prop
  have first := BoundedTask.of_time (split.on (fun i : I => liveCheckInput (p i)))
  obtain ⟨_,_,read⟩ := generatedWalshRepairSampleRead_bounded
  have readA := (read.on a).left (fun i => send (bx i,parked i))
  have readB := ((read.on b).left (fun i => send (parked i))).right (fun i => send (left i))
  let finish (x : (WalshSampleBank × (Tally × WalshSampleBank)) ×
      ((WalshSampleBank × (Tally × WalshSampleBank)) × (PackedRepairHeader × Tally))) :=
    (x.2.2.1, (x.2.2.2, (x.1.1,x.2.1.1)))
  have done : Easy finish := by unfold finish; fun_prop
  have run := ((first.compose readA).compose readB).compose
    (BoundedTask.of_time (done.on (fun i => (left i,right i,parked i))))
  refine ⟨_,_,run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  change send (header i, (count i, ((left i).1,(right i).1))) = _
  have ha := generatedWalshRepairSampleRead_correct i.val.2.1 i.val.2.2.1 i.property.1
  have hb := generatedWalshRepairSampleRead_correct i.val.2.1 i.val.2.2.2 i.property.2
  dsimp only [left,right,a,b,liveCheckArgs,p,count,liveCheckInput]
  rw [ha,hb]
  rfl

/-- Compose live selection with the actual Hermite correction solver. Both
banks enter unfiltered; the check vectors are produced on tape. -/
theorem walshLiveRepairSolve_bounded :
    let I := {p : CheckFamily // p.2.2.1.length = walshShiftCount p.1 ∧
      p.2.2.2.length = walshShiftCount p.1}
    ∃ t s : I → ℕ, BoundedTask t s
      (fun i => send (liveCheckInput i.val))
      (fun i => send (generatedWalshCorrectionFromChecks (liveCheckArgs i.val,
        walshLiveRepairChecks i.val.2.1 i.val.2.2.1 i.val.2.2.2))) := by
  intro I
  obtain ⟨_,_,read⟩ := walshLiveRepairChecks_bounded
  obtain ⟨_,_,solve⟩ := generatedWalshCorrectionFromChecks_bounded
  exact ⟨_,_,read.compose (solve.on (fun i : I => (liveCheckArgs i.val,
    walshLiveRepairChecks i.val.2.1 i.val.2.2.1 i.val.2.2.2)))⟩

end AdaptiveTape

#print axioms AdaptiveTape.generatedWalshCorrectionFromLiveBanks_correct
#print axioms AdaptiveTape.walshLiveRepairChecks_bounded
#print axioms AdaptiveTape.walshLiveRepairSolve_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
