/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalCellLive
import AdaptiveWalshPairedEmission
import OAI.Computability.NearSquareRoot.BoundedProductRight

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

abbrev WalshFinalEncodePair := WalshRecordEncodeInput × WalshRecordEncodeInput

def walshFinalEncode (k : ℕ) (p : WalshFinalEncodePair) : Dusk.Pair :=
  walshPairedMark (walshRecordPair k (walshRecordEncode p.1))
    (walshRecordPair k (walshRecordEncode p.2))

def walshFinalEncodeBudget (k : ℕ) (p : WalshFinalEncodePair) : ℕ :=
  262144 * ((size p.1 + 1) * (p.1.2.2.1.2.length + p.1.2.2.2.length + 1)) +
  262144 * ((size p.2 + 1) * (p.2.2.2.1.2.length + p.2.2.2.2.length + 1)) +
  size p.1 + size p.2 + 4*(384*k+23)+ 2

theorem walshFinalEncode_bounded (k : ℕ) : BoundedTask (walshFinalEncodeBudget k)
    (walshFinalEncodeBudget k) send (fun p => send (walshFinalEncode k p)) := by
  let r (p : WalshFinalEncodePair) := walshRecordPair k (walshRecordEncode p.1)
  let i (p : WalshFinalEncodePair) := walshRecordPair k (walshRecordEncode p.2)
  have a := ((walshRecordProgram_bounded₀ k).on (fun p : WalshFinalEncodePair => p.1)).left (fun p => send p.2)
  have b := ((walshRecordProgram_bounded₀ k).on (fun p : WalshFinalEncodePair => p.2)).right (fun p => send (r p))
  have c : Easy (fun p : Dusk.Pair × Dusk.Pair => walshPairedMark p.1 p.2) := by unfold walshPairedMark; fun_prop
  have d := (BoundedTask.of_time c).on (fun p : WalshFinalEncodePair => (r p,i p))
  refine ((a.compose b).compose d).mono ?_ ?_
  · intro p
    change _ + (size (r p) + _) + size (r p,i p) ≤ _
    have hr : size (r p) = 384*k+23 := by dsimp only [r]; rw [walshRecordPair_size, componentBits]; omega
    have hi : size (i p) = 384*k+23 := by dsimp only [i]; rw [walshRecordPair_size, componentBits]; omega
    have hp : size (r p,i p) = 2*(384*k+23)+1 := by rw [size_prod, hr, hi]; omega
    rw [hr, hp]
    unfold walshFinalEncodeBudget
    omega
  · intro p
    change max (max (_ + size p.2) (_ + size (r p))) (size (r p,i p) + size (r p,i p)) ≤ _
    have hr : size (r p) = 384*k+23 := by dsimp only [r]; rw [walshRecordPair_size, componentBits]; omega
    have hi : size (i p) = 384*k+23 := by dsimp only [i]; rw [walshRecordPair_size, componentBits]; omega
    have hp : size (r p,i p) = 2*(384*k+23)+1 := by rw [size_prod, hr, hi]; omega
    simp only [hr, hp, max_le_iff]
    unfold walshFinalEncodeBudget
    omega

def walshFinalEncodeAtInput (k : ℕ) (q : HermiteFraction × HermiteFraction) : WalshFinalEncodePair :=
  ((tally (componentBits k),tally (fractionBits k),q.1),
   (tally (componentBits k),tally (fractionBits k),q.2))

theorem walshFinalEncodeAt_mark (k : ℕ) (q : HermiteFraction × HermiteFraction)
    (hr : hermiteFractionValid q.1) (hi : hermiteFractionValid q.2)
    (fr : WalshRecordFitsAt k q.1) (fi : WalshRecordFitsAt k q.2) :
    walshFinalEncode k (walshFinalEncodeAtInput k q) =
      Dusk.mark (walshRecordWrapPair (walshFinalEncodeAtInput k q).1
        (walshFinalEncodeAtInput k q).2 (componentBits k)) := by
  unfold walshFinalEncode
  rw [walshPairedMark_eq_recordPair2]
  apply walshRecordPair2_mark _ _ hr fr hi fi <;> simp [walshFinalEncodeAtInput,tally_length]

theorem walshFinalEncodeAt_coordError (k : ℕ) (q : HermiteFraction × HermiteFraction)
    (hr : hermiteFractionValid q.1) (hi : hermiteFractionValid q.2)
    (fr : WalshRecordFitsAt k q.1) (fi : WalshRecordFitsAt k q.2) :
    let v := value k (walshPairedRecordOfMark (k := k) (walshFinalEncode k (walshFinalEncodeAtInput k q)))
    |v.re - (hermiteFractionValue q.1 : ℝ)| < 1 / (2:ℝ)^fractionBits k ∧
    |v.im - (hermiteFractionValue q.2 : ℝ)| < 1 / (2:ℝ)^fractionBits k := by
  dsimp only
  rw [walshFinalEncodeAt_mark k q hr hi fr fi, walshPairedRecordOfMark_mark]
  have h := walshRecordWrapPair_value (k := k) (walshFinalEncodeAtInput k q).1
    (walshFinalEncodeAtInput k q).2 hr fr hi fi (by simp [walshFinalEncodeAtInput]) (by simp [walshFinalEncodeAtInput])
  rw [h.1,h.2]
  constructor
  · have he := walshRecordEncode_error (walshFinalEncodeAtInput k q).1 hr fr
    have hc := (Rat.cast_lt (K := ℝ)).2 he
    push_cast at hc
    simp only [walshFinalEncodeAtInput,tally_length] at hc
    change |(Grid.whole (walshRecordEncode (walshFinalEncodeAtInput k q).1) : ℝ) / _ - _| < _
    rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^fractionBits k)]
    apply (div_lt_div_iff_of_pos_right (by positivity)).2
    simpa [walshFinalEncodeAtInput, mul_comm] using hc
  · have he := walshRecordEncode_error (walshFinalEncodeAtInput k q).2 hi fi
    have hc := (Rat.cast_lt (K := ℝ)).2 he
    push_cast at hc
    simp only [walshFinalEncodeAtInput,tally_length] at hc
    change |(Grid.whole (walshRecordEncode (walshFinalEncodeAtInput k q).2) : ℝ) / _ - _| < _
    rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^fractionBits k)]
    apply (div_lt_div_iff_of_pos_right (by positivity)).2
    simpa [walshFinalEncodeAtInput, mul_comm] using hc

theorem walshFinalEncodeAt_accuracy {k : ℕ} (hk : 2 ≤ k)
    (q : HermiteFraction × HermiteFraction)
    (hr : hermiteFractionValid q.1) (hi : hermiteFractionValid q.2)
    (v : ℂ) (hv : ‖v‖ ≤ (2:ℝ)^(16*k))
    (he : ‖complexRat (hermiteFractionValue q.1) (hermiteFractionValue q.2) - v‖ ≤ 1/(2:ℝ)^(51*k)) :
    ‖value k (walshPairedRecordOfMark (k := k) (walshFinalEncode k (walshFinalEncodeAtInput k q))) - v‖ ≤
      1/(2:ℝ)^(50*k) := by
  let z := complexRat (hermiteFractionValue q.1) (hermiteFractionValue q.2)
  have hu : 1/(2:ℝ)^(51*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hm : ‖z‖ ≤ (2:ℝ)^(17*k) := by
    calc
      _ = ‖(z-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1+2^(16*k) := add_le_add (he.trans hu) hv
      _ ≤ 2^(16*k+1) := by rw [pow_succ]; have h : (1:ℝ) ≤ 2^(16*k) := one_le_pow₀ (by norm_num); linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have fr : WalshRecordFitsAt k q.1 := by
    apply walshInverseFractionFits q.1 hr
    have h := (Complex.abs_re_le_norm z).trans hm
    change |(hermiteFractionValue q.1 : ℝ)| ≤ _ at h
    exact_mod_cast h
  have fi : WalshRecordFitsAt k q.2 := by
    apply walshInverseFractionFits q.2 hi
    have h := (Complex.abs_im_le_norm z).trans hm
    change |(hermiteFractionValue q.2 : ℝ)| ≤ _ at h
    exact_mod_cast h
  let y := value k (walshPairedRecordOfMark (k := k) (walshFinalEncode k (walshFinalEncodeAtInput k q)))
  have hcoord := walshFinalEncodeAt_coordError k q hr hi fr fi
  have hd : ‖y-z‖ ≤ 2/(2:ℝ)^fractionBits k := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |y.re-(hermiteFractionValue q.1 : ℝ)| + |y.im-(hermiteFractionValue q.2 : ℝ)| ≤ _
    calc
      _ ≤ 1/(2:ℝ)^fractionBits k + 1/(2:ℝ)^fractionBits k := add_le_add hcoord.1.le hcoord.2.le
      _ = _ := by ring
  have hpow : (2:ℝ)^(51*k+1) ≤ 2^fractionBits k := by
    apply pow_le_pow_right₀ (by norm_num)
    unfold fractionBits; omega
  have hround : 2/(2:ℝ)^fractionBits k ≤ 1/(2:ℝ)^(51*k) := by
    calc
      _ ≤ 2/(2:ℝ)^(51*k+1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ = _ := by rw [pow_succ]; ring
  change ‖y-v‖ ≤ _
  rw [show y-v = (y-z)+(z-v) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (hd.trans hround) he).trans ?_)
  calc
    _ = 2/(2:ℝ)^(51*k) := by ring
    _ ≤ (2:ℝ)^k / (2:ℝ)^(51*k) := div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega)) (by positivity)
    _ = _ := by rw [show 51*k = k+50*k by omega,pow_add]; field_simp

#print axioms walshFinalEncodeAt_accuracy
#print axioms walshFinalEncodeAt_coordError
#print axioms walshFinalEncode_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
