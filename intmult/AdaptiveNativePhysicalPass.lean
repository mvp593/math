/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalInput

namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

namespace Plan
variable {c : Clock cutoff parameter} (l : (i : WidePacket cutoff) → Plan c i)
private theorem canonical {X : Type} [Codec X] (a : Stock cutoff parameter X)
    (x y : Stock cutoff parameter Buffer) (h : ∀ i, Batch.canonBuffer 2 (x.get i) = y.get i) :
    (a.pair x).Acts (a.pair y) := by
  refine Stock.route _ _ (fun q : X × Buffer => (q.1,Batch.canonBuffer 2 q.2))
    (Easy.fst.pair (Easy.snd.compose Batch.canonBuffer_easy)) ?_
  exact fun i => Prod.ext rfl (h i)

private theorem canonicalRight (a : Stock cutoff parameter Meta) (b x y : Stock cutoff parameter Buffer)
    (h : ∀ i, Batch.canonBuffer 2 (x.get i) = y.get i) :
    (a.pair (b.pair x)).Acts (a.pair (b.pair y)) := by
  refine Stock.route _ _ (fun q : Meta × Buffer × Buffer => (q.1,q.2.1,Batch.canonBuffer 2 q.2.2))
    (Easy.fst.pair ((Easy.snd.compose Easy.fst).pair
      ((Easy.snd.compose Easy.snd).compose Batch.canonBuffer_easy))) ?_
  exact fun i => Prod.ext rfl (Prod.ext rfl (h i))

/-- One canonicalization command for all packet moduli. -/
theorem normalize : (c.radices.metaStock.pair c.radices.xStock).Acts
    (c.radices.metaStock.pair (stored l (input l))) := by
  exact canonical _ _ _ (initial_read l)

def Predicts : Prop := ∀ x : Family c,
  (c.radices.metaStock.pair (stored l x)).Acts (stored l (predict l x))

def Solves : Prop :=
  (c.radices.metaStock.pair ((run l).px.pair (stored l (input l)))).Acts
    ((run l).params.pair ((run l).z.pair (run l).fz))

private theorem same {x y : Stock cutoff parameter Buffer} (h : ∀ i, x.get i = y.get i) : x = y := by
  rcases x with ⟨f,hf⟩; rcases y with ⟨g,hg⟩
  have e : f = g := funext h
  subst g; rfl

theorem px_read : (run l).px = stored l (predict l (input l)) := by
  apply same
  intro i
  simp only [run,Values.projectedRun,Values.runData,RunData.px,RunData.part,Values.banks,
    buildBanks,stored,Values.stored,values,Batch.values,Batch.six,predict,input]

theorem cube_read : (run l).cube = stored l (predict l (fun i => (l i).values.square)) := by
  apply same
  intro i
  simp only [run,Values.projectedRun,Values.runData,RunData.cube,RunData.part,Values.banks,
    buildBanks,stored,Values.stored,values,Batch.values,Batch.six,predict]

theorem pz_read : (run l).pz = stored l (predict l (fun i => (l i).values.z)) := by
  apply same
  intro i
  simp only [run,Values.projectedRun,Values.runData,RunData.pz,RunData.part,Values.banks,
    buildBanks,stored,Values.stored,values,Batch.values,Batch.six,predict]

theorem square_read : (run l).square = stored l (fun i => (l i).values.square) := by
  apply same; intro i
  simp only [run,Values.projectedRun,Values.runData,stored]

theorem square_eq : (fun i => (l i).values.square) = predict l (predict l (input l)) := by
  funext i
  simp only [values,Batch.values,Batch.six,predict,input]

theorem z_read : (run l).z = stored l (fun i => (l i).values.z) := by
  apply same; intro i
  simp only [run,Values.projectedRun,Values.runData,stored]

theorem passes (pred : Predicts l) (solve : Solves l) : (run l).Passes := by
  have start := (normalize l).thenDo (pred (input l))
  have h : (c.radices.metaStock.pair ((run l).px.pair c.radices.xStock)).Acts
      (c.radices.metaStock.pair ((run l).px.pair (stored l (input l)))) := by
    exact canonicalRight _ _ _ _ (initial_read l)
  refine ⟨?_,h.thenDo solve,?_,?_,?_⟩
  · rw [px_read]; exact start
  · rw [px_read,square_read,square_eq]; exact pred (predict l (input l))
  · rw [square_read,cube_read]; exact pred (fun i => (l i).values.square)
  · rw [z_read,pz_read]; exact pred (fun i => (l i).values.z)

#print axioms normalize
#print axioms passes
end Plan
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
