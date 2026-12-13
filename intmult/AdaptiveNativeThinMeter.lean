/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinLoop

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeAstraChart OpenFold
noncomputable section
set_option maxHeartbeats 900000
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter} {b : Bool}

private theorem cover {I : Type} (l : List I) (f : I → ℕ) (n C : ℕ)
    (h : ∀ i ∈ l, n * f i ≤ C) : n * (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm _ C]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem peak {I : Type} (l : List I) (f : I → List Packet) (n C : ℝ)
    (h : ∀ i ∈ l, n * ((f i).map (fun q => (packetVolume q : ℝ))).sum ≤ C) :
    n * ((l.flatMap f).map (fun q => (packetVolume q : ℝ))).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,mul_add,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem empty_eq {a z : State} (h : Chain (@Edge.input _ _ H b) Edge.output a [] z) : a = z := by
  cases h; rfl

private theorem last {a z : State} {l : List (Edge H b)} (h : Chain Edge.input Edge.output a l z)
    (hne : l ≠ []) : ∃ e ∈ l, e.output = z := by
  induction h with
  | nil => contradiction
  | @cons i l z h ih =>
    by_cases h0 : l = []
    · subst l; exact ⟨i,List.mem_cons_self,empty_eq h⟩
    · obtain ⟨e,he,hout⟩ := ih h0
      exact ⟨e,List.mem_cons_of_mem _ he,hout⟩

variable {s : Gate H b} (pay : Paid s)
include pay

theorem Paid.local_bound : ∃ K : ℕ, ∀ i, (loop s).localCost i ≤ K * Entry.allowance parameter i := by
  obtain ⟨K,hK⟩ := pay.ordinary
  refine ⟨50*(K+K),fun i => ?_⟩
  let l := (path H i b).schedule
  let m := (B H i).m
  have hl : l.length = m := path_length H b i
  have hm : 0 < m := Nat.lt_of_succ_lt (B H i).arity
  have h (e : Edge H b) (he : e ∈ l) : m * (bill s e + 10 + size e.output) ≤ K * Entry.allowance parameter i := by
    have t := hK e; rw [parent_eq i e he] at t; exact t
  have hs : (l.map (bill s)).sum ≤ K * Entry.allowance parameter i := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← hl]
    exact cover _ _ _ _ fun e he => by rw [hl]; exact (Nat.mul_le_mul_left m (by omega : bill s e ≤ _ + 10 + size e.output)).trans (h e he)
  obtain ⟨e,he,eq⟩ := last (path H i b).valid (by intro h0; rw [show l = [] from h0] at hl; simp at hl; omega)
  have hz : 10 + size (finish H b i) ≤ K * Entry.allowance parameter i := by
    change 10 + size (path H i b).finish ≤ _
    rw [← eq]
    exact (Nat.le_mul_of_pos_left _ hm).trans ((Nat.mul_le_mul_left m (by omega : 10 + size e.output ≤ bill s e + 10 + size e.output)).trans (h e he))
  rw [cost_loop,Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hz hs)

theorem Paid.metered : Nonempty (FieldMeter (loop s) parameter) := by
  obtain ⟨K,hK,h⟩ := pay.volume
  have total (i : WidePacket cutoff) : (((loop s).calls i).map (fun q => (packetVolume q : ℝ))).sum ≤
      K * (packetVolume i.val : ℝ) := by
    have hm : 0 < ((B H i).m : ℝ) := by exact_mod_cast (show 0 < (B H i).m by have := (B H i).arity; omega)
    apply le_of_mul_le_mul_left _ hm
    rw [trace_loop]
    refine (peak _ _ _ (K * (packetVolume i.val : ℝ)) ?_).trans (by rw [path_length])
    intro e he
    have t := h e; rw [parent_eq i e he] at t; exact t
  have hk : 0 ≤ K := zero_le_one.trans hK
  refine ⟨⟨?_,0,K,hk,?_,K,hK,0,?_,pay.local_bound⟩⟩
  · intro i q hq
    rw [trace_loop] at hq
    obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
    have t := pay.contract e q hq
    rw [parent_eq i e he] at t; exact t
  · intro i; rw [pow_zero,mul_one]
    exact (total i).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hk (NativeLedger.one_le_frameTheta _ _)) (by positivity))
  · intro i q hq; rw [pow_zero,mul_one]
    apply le_trans _ (total i)
    apply List.single_le_sum _ _ (List.mem_map_of_mem (f := fun q => (packetVolume q : ℝ)) hq)
    intro a ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    positivity

#print axioms Paid.metered
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
