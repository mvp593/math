/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldScan AdaptiveTape.NativeLiveFieldStep
  AdaptiveTape.NativeFieldZmod
open AdaptiveTape.NativePairLoop.Path (zeroLike zeroLike_length zeroLike_word_getD)
open AdaptiveTape.NativeLabelWire (threeBank_sub_zmod)

noncomputable section

theorem result_at (a : Data) (i : ℕ) (hi : i < a.px.length) :
    a.atZ a.result i = a.corrected i := by
  have hP : 0 < value a.p := a.prime.pos
  obtain ⟨hcube, hpz, hfz⟩ := a.len
  have hone_px : ∀ s ∈ a.px, s.length = 1 :=
    fun s hs => a.one a.px (by simp) s hs
  have hone_fz : ∀ s ∈ a.fz, s.length = 1 :=
    fun s hs => a.one a.fz (by simp) s hs
  -- `zeroLike a.px` preserves record length, hence length-one records.
  have hacc_zero : ∀ s ∈ zeroLike a.px, s.length = 1 := by
    intro s hs
    rw [show zeroLike a.px = a.px.map (fun r => r.map (fun _ => ([] : Word))) from rfl] at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simp only [List.length_map]
    exact hone_px r hr
  -- Exact scalars: `[true,true]` has value `3`, and `zeroLike` reads `0`.
  have hthree : wordValZ (value a.p) ([true, true] : Word) = 3 := by
    have hv : value ([true, true] : Word) = 3 := rfl
    show ((value ([true, true] : Word) : ℕ) : ZMod (value a.p)) = 3
    rw [hv]
    simp
  have hzero : wordValZ (value a.p)
      (((zeroLike a.px)[i]?.getD [])[0]?.getD []) = 0 := by
    rw [zeroLike_word_getD a.px i 0]
    simp [wordValZ]
  -- Bridge between `getD` (as in `atZ`) and `getElem` (as in `threeBank_sub_zmod`).
  have getD0 : ∀ (l : List (List Word)) (hl : i < l.length)
      (h0 : 0 < (l[i]'hl).length),
      wordValZ (value a.p) (((l[i]?.getD [])[0]?.getD []))
        = wordValZ (value a.p) ((l[i]'hl)[0]'h0) := by
    intro l hl h0
    have h1 : l[i]?.getD [] = l[i]'hl := by
      rw [List.getElem?_eq_getElem hl]; rfl
    have h2 : (l[i]'hl)[0]?.getD [] = (l[i]'hl)[0]'h0 := by
      rw [List.getElem?_eq_getElem h0]; rfl
    rw [h1, h2]
  -- First pass: `middle = 0 + 3*px - cube`.
  have hmid_len : (liveFieldStream
      (a.p, [true, true], zeroLike a.px, a.px, a.cube)).length = a.px.length := by
    rw [liveFieldStream_length]
    exact zeroLike_length a.px
  have hmi : i < (liveFieldStream
      (a.p, [true, true], zeroLike a.px, a.px, a.cube)).length := by
    rw [hmid_len]; exact hi
  obtain ⟨himid, hmid_eq⟩ := threeBank_sub_zmod (P := value a.p) hP rfl
    ([true, true] : Word) (zeroLike a.px) a.px a.cube hacc_zero i
    (by rw [zeroLike_length]; exact hi) hmi
  have hmid_val : a.atZ a.middle i
      = 3 * a.atZ a.px i - a.atZ a.cube i := by
    have hmiddle_eq : a.middle
        = liveFieldStream (a.p, [true, true], zeroLike a.px, a.px, a.cube) := rfl
    unfold atZ
    rw [hmiddle_eq, getD0 _ hmi himid, hmid_eq, hzero, hthree]
    simp [atZ]
  -- Second pass: `result = fz + half*middle - pz`.
  have hfz_i : i < a.fz.length := by rw [hfz]; exact hi
  have hres_len : (liveFieldStream
      (a.p, a.half, a.fz, a.middle, a.pz)).length = a.fz.length :=
    liveFieldStream_length _
  have hri : i < (liveFieldStream
      (a.p, a.half, a.fz, a.middle, a.pz)).length := by
    rw [hres_len]; exact hfz_i
  obtain ⟨hires, hres_eq⟩ := threeBank_sub_zmod (P := value a.p) hP rfl
    a.half a.fz a.middle a.pz hone_fz i hfz_i hri
  have hresult_eq : a.result
      = liveFieldStream (a.p, a.half, a.fz, a.middle, a.pz) := rfl
  unfold atZ corrected
  rw [hresult_eq, getD0 _ hri hires, hres_eq]
  -- The `middle` summand is exactly `a.atZ a.middle i` once unfolded.
  show wordValZ (value a.p) (((a.fz[i]?.getD [])[0]?.getD []))
      + wordValZ (value a.p) a.half
        * wordValZ (value a.p) (((a.middle[i]?.getD [])[0]?.getD []))
      - wordValZ (value a.p) (((a.pz[i]?.getD [])[0]?.getD []))
    = wordValZ (value a.p) (((a.fz[i]?.getD [])[0]?.getD []))
      + wordValZ (value a.p) a.half
        * (3 * wordValZ (value a.p) (((a.px[i]?.getD [])[0]?.getD []))
          - wordValZ (value a.p) (((a.cube[i]?.getD [])[0]?.getD [])))
      - wordValZ (value a.p) (((a.pz[i]?.getD [])[0]?.getD []))
  have hmid_val' : wordValZ (value a.p) (((a.middle[i]?.getD [])[0]?.getD []))
      = 3 * wordValZ (value a.p) (((a.px[i]?.getD [])[0]?.getD []))
        - wordValZ (value a.p) (((a.cube[i]?.getD [])[0]?.getD [])) := hmid_val
  rw [hmid_val']

#print axioms result_at

end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
