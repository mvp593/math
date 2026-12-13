/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCases
import AdaptiveNativeStrokeLoopPrice

namespace AdaptiveTape.StrokeRankPass
open NativeSite.AstraMint ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 500000
variable {cutoff parameter : ℕ} {I X Y U V : Type} [Codec X] [Codec Y] [Codec U] [Codec V]
  [Inhabited X] [Inhabited Y] (w : I → WidePacket cutoff)

private theorem selectPaid {E : I → ℕ} (c : I → List (Tally × X)) (s : I → List Y) (dflt : Y)
    (h : NativeAstraChart.Fits E (fun i => ((c i).length + 1) * size (c i,s i))) :
    NativeAstraChart.Pass E (fun i => (c i,s i)) (fun i => StrokeSelect.select dflt (c i,s i)) := by
  obtain ⟨K,hK⟩ := h
  have hc : Cost (fun _ => 0) E (fun i => ((c i).length + 1) * (size (c i) + size (s i) + 1)) := by
    refine ⟨K,0,fun i => ?_⟩
    simpa only [bill,pow_zero,mul_one,size_prod] using hK i
  obtain ⟨e,run⟩ := StrokeSelect.select_fast dflt hc
  have price : NativeAstraChart.Fits E (bill (fun _ => 0) E e) := ⟨1,fun i => by simp [bill]⟩
  exact NativeAstraChart.Pass.ofTask run price price

/-- Load every requested register by its physical ordinal. The repeated
source scan is charged to the polynomial destination count, not the number
of recursive calls or shifts. No selected bank is required as input. -/
theorem rankedPass {n : I → ℕ} {A D : I → Type} (rank : ∀ i, A i ≃ Fin (n i))
    (src : ∀ i, D i → A i) (tag : ∀ i, D i → X) (bank : ∀ i, A i → Y)
    (l : ∀ i, List (D i)) (dflt : Y) (u : I → U) (v : I → V) {K d e : ℕ}
    (len : ∀ i, (l i).length ≤ K * (W parameter (w i)+1)^d)
    (prep : NativeAstraChart.Pass (fun i => budget parameter e (w i)) u
      (fun i =>
        let keys := (l i).map (fun a => (tally (rank i (src i a)).val,tag i a))
        let rows := List.ofFn (fun j => bank i ((rank i).symm j))
        ((keys,rows),v i))) :
    NativeAstraChart.Pass (fun i => budget parameter (d+e) (w i)) u
      (fun i => ((l i).map (fun a => (tag i a,bank i (src i a))),v i)) := by
  let c := fun i => (l i).map fun a => (tally (rank i (src i a)).val,tag i a)
  let s := fun i => List.ofFn fun j => bank i ((rank i).symm j)
  let E := fun i => budget parameter (d+e) (w i)
  have load : NativeAstraChart.Fits E (fun i => ((c i).length + 1) * (budget parameter e (w i)+1)) := by
    apply loopPrice w (C := K+1) e
    intro i
    simp only [c,List.length_map,Nat.add_mul,one_mul]
    exact Nat.add_le_add (len i) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have fee : NativeAstraChart.Fits E (fun i => budget parameter e (w i)) :=
    load.mono fun i => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have paid := NativeAstraChart.Pass.ofTask prep fee fee
  have pay : NativeAstraChart.Fits E (fun i => ((c i).length + 1) * size (c i,s i)) := by
    obtain ⟨C,hC⟩ := (prep.post _ Easy.fst).counts.2
    apply (load.scale C).mono
    intro i
    rw [mul_left_comm C]
    exact Nat.mul_le_mul_left _ (hC i)
  have get := (paid.post _ Easy.fst).trans (selectPaid c s dflt pay)
  exact (get.eq (fun i => StrokeMinorCases.select_rank_eq (rank i) (src i) (tag i) (bank i) (l i) dflt)).pair
    (paid.post _ Easy.snd)

#print axioms rankedPass
end
end AdaptiveTape.StrokeRankPass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
