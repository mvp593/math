/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledLift
import AdaptiveWalshGeneratedNodeNormalized
import AdaptiveWalshGeneratedPhysicalEndpoints

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private sh N State Wire from AdaptiveWalshScheduledChecks
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private predAxes from AdaptiveWalshFreeRectangleExecution
open private visitCommon from AdaptiveWalshChargedRectangleExecution
open private scaledBank slotScale numeratorCoeff bankMac scratchLabel from AdaptiveWalshScheduledDescriptorFilm

noncomputable section
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

private def packed (x : State (I := I) mask j) (i : I) := walshPieceProgBank (x i)
private abbrev W2 := Wire × Wire

private theorem frameLeft {α β γ : Type} [Codec α] [Codec β] [Codec γ]
    {t s : I → ℕ} {x : I → α} {y : I → β}
    (run : BoundedTask t s (fun i => send (x i)) (fun i => send (y i))) (z : I → γ) :
    ∃ T S, BoundedTask T S (fun i => send (x i,z i)) (fun i => send (y i,z i)) :=
  ⟨_,_, (run.left (fun i => send (z i))).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => send_prod (x i,z i)) (fun i => (send_prod (y i,z i)).symm)⟩

private def signedMac (q : ℚ) (acc src : State (I := I) mask j) : State (I := I) mask j :=
  fun i n => walshGrainMulAdd (exactFraction q) (acc i n) (src i n)

/-- One shared instruction schema for the exact and rounded signed tails.
`mac q a x` computes the accumulator `a` plus `q` times the source `x`. -/
def scheduledRepairTailWith {α : Type} (mac : ℚ → α → α → α) (px p3x pl l₂ : α) : α :=
  let d := mac (-1) p3x px
  let c := mac (-1) l₂ pl
  let r := mac (-(2 : ℚ)⁻¹) c d
  mac 1 r px

/-- The four signed MACs read the actual reached records. -/
def scheduledRepairTail (px p3x pl l₂ : State (I := I) mask j) : State (I := I) mask j :=
  scheduledRepairTailWith (signedMac mask j) px p3x pl l₂

theorem scheduledRepairTail_exact (px p3x pl l₂ : ℚ) :
    scheduledRepairTailWith (fun q a x => a + hermiteFractionValue (exactFraction q) * x) px p3x pl l₂ =
      px + (-(2 : ℚ)⁻¹ * (p3x + (-1 : ℚ) * px) + ((-1 : ℚ) * pl + l₂)) := by
  simp only [scheduledRepairTailWith, fun q => (exactFraction_spec q).1]
  ring

private theorem repairTail_run (px p3x pl l₂ : State (I := I) mask j) : ∃ T S,
    BoundedTask T S (fun i => send ((packed mask j p3x i,packed mask j px i),
      (packed mask j l₂ i,packed mask j pl i)))
      (fun i => send (packed mask j (scheduledRepairTail mask j px p3x pl l₂) i)) := by
  let b := packed (I := I) mask j
  let d := signedMac mask j (-1) p3x px
  let c := signedMac mask j (-1) l₂ pl
  let r := signedMac mask j (-(2 : ℚ)⁻¹) c d
  obtain ⟨_,_,dm⟩ := bankMac mask j (-1) p3x px
  obtain ⟨_,_,cm⟩ := bankMac mask j (-1) l₂ pl
  obtain ⟨_,_,rm⟩ := bankMac mask j (-(2 : ℚ)⁻¹) c d
  obtain ⟨_,_,out⟩ := bankMac mask j 1 r px
  let input i := ((b p3x i,b px i),(b l₂ i,b pl i))
  have e : Easy (fun z : W2 × W2 => (z.1,(z.2,z.1.2))) := by fun_prop
  obtain ⟨_,_,dm'⟩ := frameLeft dm (fun i => ((b l₂ i,b pl i),b px i))
  have f : Easy (fun z : Wire × W2 × Wire => (z.2.1,(z.1,z.2.2))) := by fun_prop
  obtain ⟨_,_,cm'⟩ := frameLeft cm (fun i => (b d i,b px i))
  have g : Easy (fun z : Wire × W2 => ((z.1,z.2.1),z.2.2)) := by fun_prop
  obtain ⟨_,_,rm'⟩ := frameLeft rm (b px)
  exact ⟨_,_, ((((((BoundedTask.of_time e).on input).compose dm').compose
    ((BoundedTask.of_time f).on (fun i => (b d i,(b l₂ i,b pl i),b px i)))).compose cm').compose
    ((BoundedTask.of_time g).on (fun i => (b c i,b d i,b px i)))).compose (rm'.compose out)⟩

private def weighted (hs : (sh mask j).level = 1) (num : State (I := I) mask j) :=
  scaledBank mask j (slotScale mask j hs) num

private abbrev Numerator (hs : (sh mask j).level = 1) (src num : State (I := I) mask j) :=
  ScheduledNumeratorFold mask j hs src (scheduledDescending (walshWindowDegree k))
    (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) src) num

variable (hs : (sh mask j).level = 1)
variable {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
variable (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
variable (routes : FlatXorRuns (predAxes k) (W k) scan arena)

include cost fit routes in
private theorem predictor_run (src : State (I := I) mask j) :
    ∃ (num : State mask j) (T S : I → ℕ), Numerator mask j hs src num ∧
      BoundedTask T S (fun i => send (packed mask j src i))
        (fun i => send (packed mask j (weighted mask j hs num) i)) := by
  obtain ⟨num,_,_,fold,run⟩ := scheduledRoundedPredictor mask j hs cost fit routes src
  exact ⟨num,_,_,fold,run.compose ((BoundedTask.of_time (Easy.fst : Easy (fun z : W2 => z.1))).on
    (fun i => (packed mask j (weighted mask j hs num) i,packed mask j src i)))⟩

private def checkOutput (src : State (I := I) mask j) : I → Wire :=
  fun i => walshPieceProgBank (((scheduledChecks mask j hs src).code.trajectory i).final)

private def columns (saved px : State (I := I) mask j) (i : I) :=
  scheduledSolvedColumns mask j hs (checkOutput mask j hs px i, checkOutput mask j hs saved i)

private def reachedLeg (second : Bool) (saved px : State (I := I) mask j) : State (I := I) mask j :=
  let inv := scheduledInverse mask j hs (scheduledInverseBank mask j hs second (columns mask j hs saved px))
  scheduledLift mask j hs (fun i => (inv.code.trajectory i).final)

/-- Output of a repaired core, indexed by its reached numerator states. -/
def scheduledCoreOutput (saved num num₃ numL : State (I := I) mask j) : State (I := I) mask j :=
  let px := weighted mask j hs num
  scheduledRepairTail mask j px (weighted mask j hs num₃) (weighted mask j hs numL)
    (reachedLeg mask j hs true saved px)

/-- Rank erasure of a predictor's descriptor-block order. -/
def scheduledPredictorChildLedger (k : ℕ) : List (ℕ × ℕ) :=
  ((scheduledPredictorLedger k).flatMap fun n => n.2.flatMap Prod.snd).map (fun _ => (1,0))

/-- Child extraction for a predictor's actual charged and free branch visits;
this can be instantiated independently at each of the four predictor sites. -/
theorem scheduledPredictorChildLedger_visits
    (src mid : ℕ → (WalshRectangleAt k × HermiteFraction) → State (I := I) mask j) :
    ((scheduledDescending (walshWindowDegree k)).flatMap fun n =>
      (walshRectangleDescriptorFilm k).flatMap fun d =>
        match d.1 with
        | .inl r => (scheduledChargedEntries k).flatMap
            (fun e => (visitCommon mask j hs r (scratchLabel k) e).code.calls)
        | .inr f => (emitScheduledFreeSources mask j hs f (src n d)).code.calls ++
          (emitScheduledFreeTargets mask j hs f (mid n d)).code.calls) = scheduledPredictorChildLedger k :=
  scheduledPredictorLedger_ranks mask j hs src mid

/-- Rank tags for the fixed chronological node schema. The solve, lifts,
signed tail and endpoint ASTs add no children. -/
def scheduledCoreChildLedger (k : ℕ) : List (ℕ × ℕ) :=
  let p := scheduledPredictorChildLedger k
  let c := (scheduledCheckLedger k).map (fun _ => (1,0))
  p ++ (c ++ c ++ c ++ c) ++ p ++ p ++ p

private def conversionCalls (saved px : State (I := I) mask j) :=
  let u := scheduledChecks mask j hs px
  let v := scheduledChecks mask j hs saved
  let p := scheduledInverse mask j hs (scheduledInverseBank mask j hs false (columns mask j hs saved px))
  let q := scheduledInverse mask j hs (scheduledInverseBank mask j hs true (columns mask j hs saved px))
  u.code.calls ++ v.code.calls ++ p.code.calls ++ q.code.calls

theorem scheduledCoreChildLedger_assemble (saved px : State (I := I) mask j)
    (before second third leg : List (ℕ × ℕ))
    (h₀ : before = scheduledPredictorChildLedger k) (h₁ : second = scheduledPredictorChildLedger k)
    (h₂ : third = scheduledPredictorChildLedger k) (h₃ : leg = scheduledPredictorChildLedger k) :
    before ++ conversionCalls mask j hs saved px ++ second ++ third ++ leg = scheduledCoreChildLedger k := by
  simp only [conversionCalls, scheduledCoreChildLedger, scheduledChecks_calls, scheduledInverse_calls, h₀,h₁,h₂,h₃]

include cost fit routes in
/-- All predictor witnesses are indexed by the exact rounded operands that reach
 them. The two lifts are definitions from the solved-column banks. -/
theorem scheduledRepairedCore_run (saved : State (I := I) mask j) :
    ∃ (num num₂ num₃ numL : State mask j) (T S : I → ℕ),
      Numerator mask j hs saved num ∧
      let px := weighted mask j hs num
      (let p := scheduledPredictorChildLedger k
       p ++ conversionCalls mask j hs saved px ++ p ++ p ++ p = scheduledCoreChildLedger k) ∧
      Numerator mask j hs px num₂ ∧
      Numerator mask j hs (weighted mask j hs num₂) num₃ ∧
      Numerator mask j hs (reachedLeg mask j hs false saved px) numL ∧
      BoundedTask T S (fun i => send (packed mask j saved i))
        (fun i => send (packed mask j (scheduledCoreOutput mask j hs saved num num₃ numL) i)) := by
  obtain ⟨num,_,_,fold,_,run⟩ := scheduledPredictor_liftAll mask j hs cost fit routes saved
  let px := weighted mask j hs num
  let l₁ := reachedLeg mask j hs false saved px
  let l₂ := reachedLeg mask j hs true saved px
  let b := packed (I := I) mask j
  obtain ⟨num₂,_,_,fold₂,m₂⟩ := predictor_run mask j hs cost fit routes px
  obtain ⟨num₃,_,_,fold₃,m₃⟩ := predictor_run mask j hs cost fit routes (weighted mask j hs num₂)
  obtain ⟨numL,_,_,foldL,mL⟩ := predictor_run mask j hs cost fit routes l₁
  let p3 := weighted mask j hs num₃
  let pl := weighted mask j hs numL
  have a : Easy (fun z : W2 × Wire => (z.2,z)) := Easy.snd.pair Easy.identity
  obtain ⟨_,_,cubic⟩ := frameLeft (m₂.compose m₃) (fun i => ((b l₁ i,b l₂ i),b px i))
  have f : Easy (fun z : Wire × W2 × Wire => (z.2.1.1,((z.1,z.2.2),z.2.1.2))) := by fun_prop
  obtain ⟨_,_,leg⟩ := frameLeft mL (fun i => ((b p3 i,b px i),b l₂ i))
  have g : Easy (fun z : Wire × W2 × Wire => (z.2.1,(z.2.2,z.1))) := by fun_prop
  obtain ⟨_,_,tail⟩ := repairTail_run mask j px p3 pl l₂
  have run' : BoundedTask _ _ (fun i => send (b saved i)) (fun i => send ((b l₁ i,b l₂ i),b px i)) := run
  have runCore := (((((run'.compose ((BoundedTask.of_time a).on (fun i => ((b l₁ i,b l₂ i),b px i)))).compose cubic).compose
        ((BoundedTask.of_time f).on (fun i => (b p3 i,(b l₁ i,b l₂ i),b px i)))).compose leg).compose
        ((BoundedTask.of_time g).on (fun i => (b pl i,(b p3 i,b px i),b l₂ i)))).compose tail
  exact ⟨num,num₂,num₃,numL,_,_,fold,scheduledCoreChildLedger_assemble mask j hs saved px _ _ _ _ rfl rfl rfl rfl,
    fold₂,fold₃,foldL,runCore⟩

/-- Exact live-row interpretation of the four predictor sites, two inverse
legs and signed tail. No equality to a rounded bank is asserted. -/
def scheduledIdealCore {h : ℕ} (x : WalshGeneratedRows k h) : WalshGeneratedRows k h :=
  let px := walshFilmPredictor x
  let p3 := walshFilmPredictor (walshFilmPredictor px)
  let l₁ := fun w => walshGeneratedInverseLegWithImage false (x w) (px w)
  let l₂ := fun w => walshGeneratedInverseLegWithImage true (x w) (px w)
  let pl := walshFilmPredictor l₁
  fun w b a => scheduledRepairTailWith (fun q acc src => acc + hermiteFractionValue (exactFraction q) * src)
    (px w b a) (p3 w b a) (pl w b a) (l₂ w b a)

theorem scheduledIdealCore_eq {h : ℕ} (x : WalshGeneratedRows k h) :
    scheduledIdealCore x = walshGeneratedFilmRepairedCore x := by
  funext w b a
  exact scheduledRepairTail_exact _ _ _ _

/-- Exact endpoint conjugation on live rows (independent of headroom). -/
theorem scheduledIdealNode_normalized (k : ℕ) :
    ∃ front back : Plan (WalshGeneratedAxes k) 1 1,
      front.calls = 0 ∧ back.calls = 0 ∧
      Implements front (BinaryQuery.chirp (walshQueryCount k)
        (2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)) ∧
      Implements back (pushAddress (BinaryQuery.swapHalves (walshQueryCount k)
        (2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)) *
        BinaryQuery.chirp (walshQueryCount k) (2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)) ∧
      ∀ (h : ℕ) (x : WalshGeneratedRows k h),
        walshGeneratedOuter back (scheduledIdealCore (walshGeneratedOuter front x)) =
          fun w => walshCheckSample (x w) := by
  simpa only [scheduledIdealCore_eq] using walshGeneratedFilmNode_normalized k

/-- Physical scatter of a reached output bank, not of an ideal output. -/
def scheduledRejoin (hl : 0 < (sh mask j).level) (src : Data (sh mask j))
    (out : Fin (N mask j) → Record k)
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff) : Data (sh mask j) :=
  rejoin hl src g t fun w b z =>
    cast (congrArg Dusk.Grain (geometry mask j).1.symm)
      (out ⟨ordinal hl g t w b z, ordinal_lt hl (geometry mask j).2.2 g t w b z⟩)

theorem scheduledRejoin_live (hl : 0 < (sh mask j).level) (src : Data (sh mask j))
    (out : Fin (N mask j) → Record k)
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k (sh mask j))) :
    scheduledRejoin mask j hl src out g t (ordinal hl g t w b z) =
      cast (congrArg Dusk.Grain (geometry mask j).1.symm)
        (out ⟨ordinal hl g t w b z, ordinal_lt hl (geometry mask j).2.2 g t w b z⟩) :=
  rejoin_live hl src g t _ w b z

include cost fit routes in
/-- Rounded node execution on the full reached physical bank, using the
actual front and back endpoint programs. `scheduledRejoin_live` applies to
its output bank for every legal slice. -/
theorem scheduledReachedNode_run (plan : planned k) :
    let hl : 0 < (sh mask j).level := hs.symm ▸ Nat.one_pos
    let src := bank mask plan j
    let front := frontReached mask plan j hl
    let pre (i : Fin (2^k) → Record k) := walshArrayRecords (front.segment i).2 (src i) (front.segment i).1
    ∃ (num num₂ num₃ numL : State mask j) (T S : (Fin (2^k) → Record k) → ℕ),
      Numerator mask j hs pre num ∧
      (let p := scheduledPredictorChildLedger k
       p ++ conversionCalls mask j hs pre (weighted mask j hs num) ++ p ++ p ++ p = scheduledCoreChildLedger k) ∧
      Numerator mask j hs (weighted mask j hs num) num₂ ∧
      Numerator mask j hs (weighted mask j hs num₂) num₃ ∧
      Numerator mask j hs (reachedLeg mask j hs false pre (weighted mask j hs num)) numL ∧
      let core := scheduledCoreOutput mask j hs pre num num₃ numL
      let back := backReached mask j hl core
      let out (i : Fin (2^k) → Record k) := walshArrayRecords (back.segment i).2 (core i) (back.segment i).1
      BoundedTask T S (fun i => send (packed mask j src i)) (fun i => send (packed mask j out i)) := by
  intro hl src front pre
  obtain ⟨num,num₂,num₃,numL,_,_,fold,ledger,fold₂,fold₃,foldL,run⟩ :=
    scheduledRepairedCore_run mask j hs cost fit routes pre
  let core := scheduledCoreOutput mask j hs pre num num₃ numL
  let back := backReached mask j hl core
  exact ⟨num,num₂,num₃,numL,_,_,fold,ledger,fold₂,fold₃,foldL,(front.compile.compose run).compose back.compile⟩

#print axioms scheduledRepairTail_exact
#print axioms scheduledPredictorChildLedger_visits
#print axioms scheduledCoreChildLedger_assemble
#print axioms scheduledIdealNode_normalized
#print axioms scheduledRejoin_live
#print axioms scheduledReachedNode_run
#print axioms scheduledRepairedCore_run

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
