/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativePairStage NativeDigitTile NativeTileBroadcast NativeTileSizes
open NativeLiveFieldStep AdaptiveTape.NativeTileClear
open AdaptiveTape.NativeFieldZmod AdaptiveNativeDigitOrdinal

noncomputable section

/-- Initial state: keep `(p, tiles)` and use a zeroed destination bank of
exactly the flattened source shape. -/
def init (q : Word × List Tile) : State :=
  (q, zeros q.2.flatten.flatten)

theorem init_easy : Easy init := by
  have hflat : Easy (fun q : Word × List Tile => q.2.flatten.flatten) :=
    (Easy.snd.compose Easy.flatten).compose Easy.flatten
  have hzeros : Easy (fun q : Word × List Tile => zeros q.2.flatten.flatten) :=
    hflat.compose zeros_easy
  show Easy (fun q : Word × List Tile => (q, zeros q.2.flatten.flatten))
  exact Easy.identity.pair hzeros

private theorem map_sum_const {α : Type*} {f : α → ℕ} (l : List α) {c : ℕ}
    (hc : ∀ x ∈ l, f x = c) : (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : f a = c := hc a (by simp)
    have ih' := ih (fun x hx => hc x (List.mem_cons_of_mem a hx))
    simp [ha, ih', Nat.succ_mul, Nat.add_comm]

/-- The flattened source bank has exactly `P*b*S` records. -/
theorem flatten_flatten_length_eq {i : Shape} {tiles : List Tile}
    (hP : tiles.length = i.P)
    (hdigits : ∀ t ∈ tiles, t.length = i.b)
    (hblocks : ∀ t ∈ tiles, ∀ d ∈ t, d.length = i.S) :
    tiles.flatten.flatten.length = i.P * i.b * i.S := by
  have h1 : tiles.flatten.length = i.P * i.b := by
    rw [List.length_flatten, map_sum_const tiles hdigits, hP]
  have hdigS : ∀ d ∈ tiles.flatten, d.length = i.S := by
    intro d hd
    rw [List.mem_flatten] at hd
    obtain ⟨t, ht, hd⟩ := hd
    exact hblocks t ht d hd
  rw [List.length_flatten, map_sum_const tiles.flatten hdigS, h1]

/-- **`Good` for the initial state.** The shape `i` already carries
`0 < b` and `0 < S`; the destination is the zeroed flattened source, so all
record lengths and bounds are inherited from the source bank. -/
theorem init_good {i : Shape} {p : Word} {tiles : List Tile}
    (hp : p.length ≤ i.w)
    (hbank : BankBound i.P i.b i.S i.k i.w tiles)
    (hP : tiles.length = i.P)
    (hdigits : ∀ t ∈ tiles, t.length = i.b)
    (hblocks : ∀ t ∈ tiles, ∀ d ∈ t, d.length = i.S)
    (hsrc : ∀ r ∈ tiles.flatten.flatten, r.length = i.k) :
    Good i (init (p, tiles)) := by
  refine ⟨hp, ?_, ?_, ?_, hbank, hP, hdigits, hblocks⟩
  · show (zeros tiles.flatten.flatten).length = i.P * i.b * i.S
    rw [zeros_length]
    exact flatten_flatten_length_eq hP hdigits hblocks
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact zerosRecord_recordBound (recordBound_of_mem_flatten_flatten hbank hr0)
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    rw [zerosRecord_length]
    exact hsrc r0 hr0

private theorem wordValZ_zeros_getD {M : ℕ} (src : List (List Word)) (j t : ℕ) :
    wordValZ M (((zeros src)[j]?.getD [])[t]?.getD []) = 0 := by
  rw [zeros_getElem?]
  cases h1 : src[j]? with
  | none => simp [wordValZ]
  | some rec =>
    simp only [Option.map_some, Option.getD_some]
    rw [zerosRecord_getElem?]
    cases h2 : rec[t]? with
    | none => simp [wordValZ]
    | some w =>
      simp only [Option.map_some, Option.getD_some]
      show wordValZ M (zeroWord w) = 0
      rw [show wordValZ M (zeroWord w) = (value (zeroWord w) : ZMod M) from rfl,
        zeroWord_value]
      simp

/-- The destination bank of the initial state is the zero bank over
`ZMod M` at every word coordinate `t` and every bank coordinate. -/
theorem init_dstBank_zero {i : Shape} {p : Word} {tiles : List Tile}
    (M t : ℕ) (pr : Fin i.P) (h : Fin i.b) (r : Fin i.S) :
    AdaptiveNativePairedValue.dstBank (Pd := i.P) (b := i.b) (S := i.S) (P := M)
        (init (p, tiles)).2 t pr h r = 0 :=
  wordValZ_zeros_getD tiles.flatten.flatten (idx pr h r).val t

/-- Function form of `init_dstBank_zero`. -/
theorem init_dstBank_eq_zero {i : Shape} {p : Word} {tiles : List Tile}
    (M t : ℕ) :
    AdaptiveNativePairedValue.dstBank (Pd := i.P) (b := i.b) (S := i.S) (P := M)
        (init (p, tiles)).2 t
      = fun _ _ _ => (0 : ZMod M) := by
  funext pr h r
  exact init_dstBank_zero M t pr h r

#print axioms init_easy
#print axioms init_good
#print axioms init_dstBank_zero
#print axioms init_dstBank_eq_zero

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
