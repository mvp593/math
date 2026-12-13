/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAgenda
import AdaptiveNativeStagePrime

/-! Compress the two possibly long spectator counts. Total count and
stride determine the suffix without enumerating the contents of a cell. -/
namespace AdaptiveTape.NativeSite.AstraMint.Widths
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000

abbrev W := ℕ × ℕ × ℕ

def side (z : W) := z.2.1 / (z.1*z.2.2)

def volume (z : W) := z.1 + z.2.1 + z.2.2

def input (z : W) := (tally z.1,tally z.2.1,tally z.2.2)

def short (z : W) := (born z.1,born z.2.1,born z.2.2)

def output (z : W) := (binary z.1,binary (side z))

def scale := overhead (fun _ : W => 0) volume

theorem ceiling {f : W → ℕ} (hf : ∀ z, f z ≤ volume z) : Dom scale (fun z => size (born (f z))) := by
  apply domWord
  refine ((Dom.base _).add (Dom.const _ 1)).mono ?_
  intro z
  refine (AdaptiveNativeStagePrime.born_length_le_clog_add_one _).trans (Nat.add_le_add ?_ le_rfl)
  exact (Nat.clog_mono_right 2 ((hf z).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)

def data : Regime W where
  scale := scale
  header z := send (short z)
  gauge := domPair (ceiling (fun _ => by unfold volume; omega))
    (domPair (ceiling (fun _ => by unfold volume; omega)) (ceiling (fun _ => by unfold volume; omega)))

private theorem printed {x : W → ℕ} (h : Figure data x) : data.Has (fun z => binary (x z)) :=
  h.phrase_ (h.short_log.plus (Realizes.fix 1)) (fun z =>
    (Nat.le_pow_clog (by decide : 1 < 2) (x z)).trans_lt
      (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _)))

theorem result : data.Has output := by
  have h : data.Has short := Regime.self
  have p : Figure data (fun z => z.1) := ⟨_,fpart h,fun _ => birthValue _⟩
  have n : Figure data (fun z => z.2.1) := ⟨_,fpart (spart h),fun _ => birthValue _⟩
  have j : Figure data (fun z => z.2.2) := ⟨_,spart (spart h),fun _ => birthValue _⟩
  exact (printed p).pair (printed (n.quotients (p.multiplied j)))

theorem task : BoundedTask volume volume (fun z => send (input z)) (fun z => send (output z)) := by
  obtain ⟨e,h⟩ := setup_task (R := fun _ => 0) (n := volume) rfl result
  have sh : Easy (fun z : Tally × Tally × Tally => (born z.1.length,born z.2.1.length,born z.2.2.length)) :=
    (Easy.fst.compose easy_chart).pair ((Easy.snd.fstCompose.compose easy_chart).pair
      (Easy.snd.sndCompose.compose easy_chart))
  have prepare : Task (fun z => size (input z)) (fun z => send (input z)) data.header := by
    refine (sh.on input).conform (fun _ => rfl) (fun _ => rfl) ?_
    intro z; change _ = send (short z); simp only [short,input,tally_length]
  have size_in (z : W) : size (input z) = 2*volume z + 5 := by
    simp only [input,size_prod,size_tally,tally_length,volume]; omega
  refine ((BoundedTask.of_time prepare).compose h).bound 12 12 ?_ ?_
  · intro z; simp only [size_in,bill,Nat.zero_add,one_pow,Nat.mul_one]; omega
  intro z; change max (size (input z) + size (input z)) _ + 1 ≤ _
  simp only [size_in,bill,Nat.zero_add,one_pow,Nat.mul_one]; omega

#print axioms task
end AdaptiveTape.NativeSite.AstraMint.Widths
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
