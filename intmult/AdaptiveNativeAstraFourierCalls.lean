/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPredict
import AdaptiveNativeStageResidue
import AdaptiveNativeStagePrime

/-! Each actual one-word predictor query feeds a canonical `ReadInput`.
We use the full program's output, not an assumed action on the clock. -/
namespace AdaptiveTape.NativeFourier.Batch
open NativeMatch NativePairLoop.Path NativeLiveFrame.Radices NativeSite
noncomputable section
set_option maxHeartbeats 1000000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)

/-- The bank copy input to query q. There is no routing for q = 0. -/
def queryBank (x : Fin n → ZMod p) : ℕ → Fin n → ZMod p
  | 0 => x
  | j+1 => if h : j < B.m then fun z => (x z - x (B.Q hn ⟨j,h⟩ z)) / 2 else 0

theorem queryBank_pull (x : Fin n → ZMod p) (q : ℕ) (i : Fin B.R) :
    B.pull hn (B.queryBank hn x q) i = Pencil.query (B.pencil p i) B.swaps q (B.pull hn x i) := by
  cases q with
  | zero => rfl
  | succ j =>
    rw [queryBank]
    split
    · exact (B.pull_query hn ⟨j,by assumption⟩ i x).symm
    · next hj => erw [Pencil.query,dite_eq_right hj]; rfl

/-- Singleton canonical words meet the **logarithmic** width actually
specified by Slice.limits, not merely the coarser bound p. -/
theorem pencil_full (i : Fin B.R) (y : B.Row (ZMod p)) :
    Full (B.pencil p i).limits (residueBuffer y) := by
  refine ⟨residueBuffer_length y,?_,fun _ hr => residueBuffer_record_length y hr⟩
  intro r hr
  refine ⟨(residueBuffer_record_length y hr).le,?_⟩
  intro z hz
  simp only [residueBuffer,List.mem_ofFn] at hr
  obtain ⟨d,rfl⟩ := hr
  rw [List.mem_singleton.mp hz]
  exact (AdaptiveNativeStagePrime.born_length_le_clog_add_one (y d).val).trans
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (ZMod.val_lt (y d)).le) _)

/-- Actual interpreter request for a physical stage input x. -/
def call (s q : ℕ) (x : Fin n → ZMod p) (i : Fin B.R) : ReadInput :=
  let y := B.pull hn (B.queryBank hn x q) i
  ⟨B.pencil p i,s,q,residueBuffer y,B.pencil_full i y⟩

/-- Uses `Program.out` and its proved rectangularity. -/
def response (s q : ℕ) (x : Fin n → ZMod p) (i : Fin B.R) : B.Row (ZMod p) :=
  (B.call hn s q x i).outRead (w := 0) (Nat.zero_lt_one)

theorem response_eq (s q : ℕ) (x : Fin n → ZMod p) (i : Fin B.R) :
    B.response hn s q x i = Pencil.coeff (B.pencil p i) 0 s q
      (Pencil.query (B.pencil p i) B.swaps q (B.pull hn x i)) := by
  let a := B.pencil p i
  let y := B.pull hn (B.queryBank hn x q) i
  let hx := B.pencil_full i y
  have h := a.read s q (residueBuffer y) hx (w := 0) Nat.zero_lt_one
  have he : readFlat a.p (residueBuffer y) hx.len 0 = y := funext (residueBuffer_read y)
  rw [he] at h
  rw [← queryBank_pull]
  exact h

/-- Summing these actual outputs yields one unpadded stage. -/
theorem responses_eq (s : ℕ) (x : Fin n → ZMod p) (i : Fin B.R) :
    ∑ q ∈ Finset.range (B.m+1), B.response hn s q x i =
      Pencil.stage (B.pencil p i) B.swaps 0 s (B.pull hn x i) := by
  erw [Pencil.stage,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun q _ => B.response_eq hn s q x i

#print axioms pencil_full
#print axioms queryBank_pull
#print axioms responses_eq
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
