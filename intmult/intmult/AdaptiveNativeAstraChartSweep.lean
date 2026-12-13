/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRoute
import AdaptiveNativeFieldFlip

/-! A linear, signed scalar sweep over three physical streams. The `Poly`
work lies inside the one-record scan. Its logarithmic word exponent is
absorbed by the arity; no polynomial is applied to a label bank. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeLiveFieldStep NativeFieldZmod
noncomputable section
set_option maxHeartbeats 630000

def mintWidth (m : ℕ) := Nat.clog 2 (m+2)+2

structure Sweep where
  n : ℕ
  m : ℕ
  p : Word
  a : Word
  acc : Fin n → Word
  col : Fin n → Word
  rect : Fin n → Word
  pos : 0 < value p
  hp : p.length ≤ mintWidth m
  ha : a.length ≤ mintWidth m
  hacc : ∀ z, (acc z).length ≤ mintWidth m
  hcol : ∀ z, (col z).length ≤ mintWidth m
  hrect : ∀ z, (rect z).length ≤ mintWidth m

namespace Sweep
variable (s : Sweep)

theorem one {n : ℕ} (x : Fin n → Word) : ∀ r ∈ serialize x, r.length = 1 := by
  intro r h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; rfl

theorem short {n w : ℕ} {x : Fin n → Word} (h : ∀ z, (x z).length ≤ w) :
    ∀ r ∈ serialize x, ∀ a ∈ r, a.length ≤ w := by
  intro r hr a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  rw [List.mem_singleton] at ha; exact ha ▸ h i

theorem len {n : ℕ} (x : Fin n → Word) : (serialize x).length = n := List.length_ofFn

def wire : LiveFieldStreamInput := (s.p,s.a,serialize s.acc,serialize s.col,serialize s.rect)

def operand : Σ w : ℕ, ThreeFieldInput w :=
  ⟨mintWidth s.m,s.wire,(len _).trans (len _).symm,(len _).trans (len _).symm,
    one _,one _,one _,short s.hacc,short s.hcol,short s.hrect,s.hp,s.ha⟩

def out := liveFieldStream s.wire

theorem length : s.out.length = s.n := (liveFieldStream_length _).trans (len s.acc)

def E := (s.n+1)*(s.m+2)

theorem stage : Pass E wire out := by
  obtain ⟨_,d,_,h⟩ := threeBank_uniform_bounded
  obtain ⟨K,hK⟩ := NativePairLoop.Path.exists_pow_clog_add_le d
  have ht : NativeAstraChart.Fits E (fun s => flipMeter d s.operand) := by
    refine ⟨K,fun s => ?_⟩
    change ((serialize s.acc).length+1)*(1+mintWidth s.m+2)^d ≤ _
    rw [len]
    exact (Nat.mul_le_mul_left _ (hK s.m)).trans ((le_of_eq (by unfold E; ring :
      (s.n+1)*(K*(s.m+2)) = K*s.E)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  exact Pass.ofTask (h.on operand) ht ht

def read (p : ℕ) (b : TapeBuffer) (i : ℕ) : ZMod p :=
  wordValZ p (((b[i]?).getD [])[0]?.getD [])

theorem read_word {n : ℕ} (p : ℕ) (x : Fin n → Word) (i : Fin n) :
    read p (serialize x) i.val = wordValZ p (x i) := by
  have hi : i.val < (serialize x).length := by rw [len]; exact i.isLt
  unfold read; rw [List.getElem?_eq_getElem hi]; simp [serialize]

/-- Row-local arithmetic is in ZMod p. All three accesses use the same
index `i`, including if the word itself has length zero. -/
theorem result (i : Fin s.n) :
    read (value s.p) s.out i.val = wordValZ (value s.p) (s.acc i) +
      wordValZ (value s.p) s.a * wordValZ (value s.p) (s.col i) -
      wordValZ (value s.p) (s.rect i) := by
  have hi : i.val < s.out.length := by rw [length]; exact i.isLt
  have ha : i.val < (serialize s.acc).length := by rw [len]; exact i.isLt
  obtain ⟨hw,h⟩ := threeBank_sub_zmod s.pos (p := s.p) rfl s.a (serialize s.acc) (serialize s.col)
    (serialize s.rect) (one _) i.val ha hi
  rw [← read_word _ s.acc i,← read_word _ s.col i,← read_word _ s.rect i]
  unfold read; rw [List.getElem?_eq_getElem hi]; dsimp only [Option.getD_some]
  change 0 < s.out[i.val].length at hw
  rw [List.getElem?_eq_getElem hw]; exact h

/-- Output is already in the singleton record convention and respects the
same cap; no unpriced packing step precedes the next callback. -/
theorem reusable (i : Fin s.n) : ∃ w : Word, s.out[i.val]? = some [w] ∧ w.length ≤ mintWidth s.m := by
  have hi : i.val < s.out.length := by rw [length]; exact i.isLt
  have ha : i.val < (serialize s.acc).length := by rw [len]; exact i.isLt
  have he := stream_get_combine_three s.p s.a (serialize s.acc) (serialize s.col) (serialize s.rect)
    i.val ha hi
  have hc := liveFieldCombine_length (s.p,s.a,(serialize s.acc)[i.val],
    (serialize s.col)[i.val]?.getD [],(serialize s.rect)[i.val]?.getD [])
  have hl : (s.out[i.val]).length = 1 := he ▸ hc.1.trans (one s.acc _ (List.getElem_mem _))
  have hz : 0 < s.out[i.val].length := by omega
  refine ⟨s.out[i.val][0],?_,?_⟩
  · rw [List.getElem?_eq_getElem hi]; congr 1
    exact List.ext_getElem (by simp [hl]) (fun k hk hk' => by
      have : k = 0 := by omega
      subst k; rfl)
  · change (s.out[i.val][0]'hz).length ≤ _
    have hx : s.out[i.val] = _ := he
    simp only [hx]; exact (hc.2 _ _).le.trans s.hp

#print axioms stage
#print axioms result
#print axioms reusable
end Sweep
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
