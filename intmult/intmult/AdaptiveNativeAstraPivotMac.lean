/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotWords
import OAI.Computability.IntegerMultiplication.Code.FoldLeft

/-! # Linear-cost pivot stream pass on unzipped banks

The control and column are supplied *once*, not replicated per address.
The `Task` does the two list zips, broadcasts the coefficient words, then
performs the field scan. Its output uses the identical canonical bank ABI. -/
namespace AdaptiveTape.AstraPivot.Rows
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeFieldScan NativeLiveFieldStep NativeFieldRowRate NativeFieldCommon
noncomputable section
set_option maxHeartbeats 1600000

abbrev Packet := Word × Word × Stream × Stream

def shuffle (q : Packet × Stream) : LiveFieldStreamInput :=
  (q.1.1,q.1.2.1,q.2,q.1.2.2)

theorem shuffle_easy : Easy shuffle := by unfold shuffle; fun_prop

structure Pass where
  p : ℕ
  prime : p.Prime
  n : ℕ
  a : ZMod p
  dst : Data p n
  src : Data p n
  neg : Data p n

namespace Pass
instance (j : Pass) : Fact j.p.Prime := ⟨j.prime⟩
variable (j : Pass)

def front : Packet := (bitsOf j.p j.p,repr j.a,encode j.src,encode j.neg)
def input := (j.front,encode j.dst)
def output := encode (j.dst + j.a • j.src - j.neg)
def field := combine j.a j.dst j.src j.neg

def meter (d : ℕ) := (j.n+1)*(1 + width j.p + 2)^d

theorem field_size (C e : ℕ) :
    size j.field + scanTimeCommon C e j.field ≤ (200+2*(C*25^e))*j.meter (2*e+2) := by
  obtain ⟨i,hi⟩ := sized_input j.a j.dst j.src j.neg
  have he := threeBank_budget (C := C) (e := e) i
  rw [hi] at he
  simpa only [field,combine,len,meter,← Nat.mul_assoc] using he

theorem input_size : size j.input = size j.field := by
  simp only [input,front,field,combine,size_prod]; omega

theorem task : ∃ d : ℕ, 2 ≤ d ∧ Task (fun j : Pass => j.meter d)
    (fun j => Tree.fork (send j.front) (send (encode j.dst))) (fun j => send j.output) := by
  obtain ⟨_,C,e,_,_,ht,_,_⟩ := liveFieldStream_scan_bounded
  have he := (shuffle_easy.on input).compose (ht.on field)
  refine ⟨2*e+2,by omega,?_⟩
  have h : Task (fun j : Pass => size j.input + scanTimeCommon C e j.field)
      (fun j => Tree.fork (send j.front) (send (encode j.dst))) (fun j => send j.output) := by
    refine he.conform (fun _ => rfl) (fun j => send_prod _) (fun j => ?_)
    exact congrArg send (combine_eq j.a j.dst j.src j.neg)
  refine h.bound (200+2*(C*25^e)) (fun j => ?_)
  rw [input_size,Nat.mul_succ]
  have he := j.field_size C e
  omega
end Pass

variable {p n : ℕ} [Fact p.Prime]

theorem encode_size (x : Data p n) : size (encode x) ≤ n * (2 * (width p+1) + 2) + 1 := by
  simpa using streamListSize_le (k := 1) (w := width p)
    (fun r hr => (single x r hr).le) (short x)

theorem front_size (j : Pass) : size j.front ≤ 10*j.meter 1 := by
  have ha := encode_size j.src
  have hb := encode_size j.neg
  simp only [Pass.front,Pass.meter,size_prod,wordSize_eq,bits_len,repr_len,pow_one]
  nlinarith
end
#print axioms Pass.task
#print axioms front_size
end AdaptiveTape.AstraPivot.Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
