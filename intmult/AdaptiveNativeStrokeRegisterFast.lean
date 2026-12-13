/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCompactPower
import AdaptiveNativeStrokeExpandScan

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint NativeSite.AstraMint.StrokeMicro ShapeSize42
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512

abbrev Registers := Context × Tally × Tally

def registers (P N f G S : ℕ) : Registers := ((tally P,tally N,tally (2^f)),tally G,tally S)

variable {I : Type} {R N p k f m G S P : I → ℕ}

theorem header_fits (s : ∀ i, Scan (p i) (k i) (f i) (m i)) (hn : ∀ i, 2^f i ≤ N i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m) :
    Fits R N (fun i => encode (s i)) := by
  have h (i : I) : (encode (s i)).1.length ≤ 3 ∧ (encode (s i)).2.1.length ≤ N i := by
    have eq := expand_encode 1 1 (s i)
    have a := congrArg (fun t : Values => t.1.length) eq
    have b := congrArg (fun t : Values => t.2.1.length) eq
    change (encode (s i)).1.length = _ at a
    change (encode (s i)).2.1.length = _ at b
    rw [a,b]
    have ne : NeZero (2^f i) := ⟨by positivity⟩
    cases s i with
    | sign => simp [values]
    | feed t a c => simp [values,(ZMod.val_lt c).le.trans (hn i)]
    | pull u j a c => cases u <;> simp [values,(ZMod.val_lt c).le.trans (hn i)]
    | post u j a c => cases u <;> simp [values,(ZMod.val_lt c).le.trans (hn i)]
  apply ((((Cost.vol R N).times 2).add ((Cost.small N (hw.add hd)).times 12)).add
    (Cost.const R N 40)).mono
  intro i
  have a := h i
  have b := encode_recipe_lengths_le (s i)
  simp only [size_prod,size_tally,size_bit]
  omega

theorem limits {p k f m G S N : ℕ} (pos : 0 < N) (hm : 2 ≤ m) (cap : Capacity p k f m G S = N) :
    0 < G ∧ 0 < S ∧ G ≤ N ∧ S ≤ N ∧ 2^f ≤ N := by
  have dg : G ∣ N := by rw [← cap]; unfold Capacity NativeAstraChart.count; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _
  have ds : S ∣ N := by rw [← cap]; unfold Capacity NativeAstraChart.count; repeat' first | apply dvd_mul_of_dvd_right | exact dvd_refl _
  have db : 2^f ∣ N := by
    rw [← cap]; unfold Capacity NativeAstraChart.count
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : m ≠ 0)) _) _
  exact ⟨Nat.pos_of_dvd_of_pos dg pos,Nat.pos_of_dvd_of_pos ds pos,Nat.le_of_dvd pos dg,
    Nat.le_of_dvd pos ds,Nat.le_of_dvd pos db⟩

theorem registerFast (s : ∀ i, Scan (p i) (k i) (f i) (m i)) (hp : ∀ i, 0 < P i)
    (pos : ∀ i, 0 < N i) (hm : ∀ i, 2 ≤ m i)
    (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m) :
    Fast R (fun i => P i * N i)
      (fun i => (registers (P i) (N i) (f i) (G i) (S i),encode (s i)))
      (fun i => decode ((registers (P i) (N i) (f i) (G i) (S i)).1,
        tall (expand (f i) (G i) (S i) (encode (s i))))) := by
  have h (i : I) := limits (pos i) (hm i) (cap i)
  let z := fun i => ((tally (2^f i),tally (G i),tally (S i)),encode (s i))
  have vol := Cost.vol R N
  have fit : Fits R N z :=
    (((vol.mono (fun i => (h i).2.2.2.2)).unary).pair
      (((vol.mono (fun i => (h i).2.2.1)).unary).pair
        ((vol.mono (fun i => (h i).2.2.2.1)).unary))).pair
      (header_fits s (fun i => (h i).2.2.2.2) hw hd)
  have t := expandScan s (powers (R := R) (fun i => (h i).2.2.2.2))
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
    hm cap hw hd (Fast.easy fit Easy.fst.fstCompose) (Fast.easy fit Easy.fst.sndCompose.fstCompose)
    (Fast.easy fit Easy.fst.sndCompose.sndCompose) (Fast.easy fit Easy.snd)
  let M := fun i => P i * N i
  have le (i : I) : N i ≤ M i := Nat.le_mul_of_pos_left _ (hp i)
  obtain ⟨d,run⟩ := t
  have big : Fast R M z (fun i => tall (expand (f i) (G i) (S i) (encode (s i)))) := by
    have grow (i : I) : bill R N d i ≤ bill R M d i := Nat.mul_le_mul_right _ (Nat.succ_le_succ (le i))
    exact ⟨d,run.mono grow grow⟩
  have pt := ((Cost.vol R M).mono (fun i => Nat.le_mul_of_pos_right (P i) (pos i))).unary.pair
    (((Cost.vol R M).mono le).unary)
  have all := big.left pt
  let input := fun i => (registers (P i) (N i) (f i) (G i) (S i),encode (s i))
  have source : Fits R M input := by
    let rearrange := fun q : ((Tally × Tally × Tally) × Header) × Tally × Tally =>
      (((q.2.1,q.2.2,q.1.1.1),q.1.1.2),q.1.2)
    exact all.start.easy (show Easy rearrange by unfold rearrange; fun_prop)
  have shared : Fast R M input (fun i => (input i).1.1) := Fast.easy source Easy.fst.fstCompose
  have start : Fast R M input z := Fast.easy source
    (show Easy (fun q : Registers × Header => ((q.1.1.2.2,q.1.2),q.2)) by fun_prop)
  have pair := shared.pair (start.thenDo big)
  exact pair.thenDo (Fast.easy pair.finish decode_easy)

#print axioms registerFast
#print axioms header_fits
#print axioms limits
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
