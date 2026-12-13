/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldScan AdaptiveTape.NativeLiveFieldStep AdaptiveTape.NativeFieldZmod
open AdaptiveTape.NativePairLoop.Path (zeroLike zeroLike_length mem_zeroLike_record)

noncomputable section

/-- The first-pass input `a.first = (a.p, [true,true], zeroLike a.px, a.px, a.cube)`
is a three-bank input at width `a.w`: the accumulator `zeroLike a.px` has the
record shape of `a.px` with empty words, the three banks are aligned by
`a.len`, every record is a single word by `a.one`, every word has length
`≤ a.w` by `a.short` (and `0 ≤ a.w` for the zero accumulator), and
`|a.p|, |[true,true]| ≤ a.w` by `a.hp`, `a.hw`. -/
def firstInput (a : Data) : ThreeFieldInput a.w :=
  ⟨a.first, by
    have hpx1 : ∀ r ∈ a.px, r.length = 1 := a.one a.px (by simp)
    have hcube1 : ∀ r ∈ a.cube, r.length = 1 := a.one a.cube (by simp)
    have hpxw : ∀ r ∈ a.px, ∀ z ∈ r, z.length ≤ a.w := a.short a.px (by simp)
    have hcubeW : ∀ r ∈ a.cube, ∀ z ∈ r, z.length ≤ a.w := a.short a.cube (by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show a.px.length = (zeroLike a.px).length
      exact (zeroLike_length a.px).symm
    · show a.cube.length = (zeroLike a.px).length
      rw [zeroLike_length]
      exact a.len.1
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      show (r.map (fun _ => ([] : Word))).length = 1
      rw [List.length_map]
      exact hpx1 r hr
    · show ∀ s ∈ a.px, s.length = 1
      exact hpx1
    · show ∀ s ∈ a.cube, s.length = 1
      exact hcube1
    · intro s hs x hx
      have hx0 : x = [] := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        exact mem_zeroLike_record hx
      rw [hx0]
      simp
    · show ∀ s ∈ a.px, ∀ x ∈ s, x.length ≤ a.w
      exact hpxw
    · show ∀ s ∈ a.cube, ∀ x ∈ s, x.length ≤ a.w
      exact hcubeW
    · show a.p.length ≤ a.w
      exact a.hp
    · show ([true, true] : Word).length ≤ a.w
      exact a.hw⟩

/-- Validity of the first pass: `a.first` (with its zero accumulator) is a
`ThreeFieldInput a.w`. -/
theorem firstValid (a : Data) : ∃ h : ThreeFieldInput a.w, h.val = a.first :=
  ⟨firstInput a, rfl⟩

/-- Payment for the first pass, uniformly over all `a : Data`: reindexing
`threeBank_uniform_bounded` along `a ↦ ⟨a.w, firstInput a⟩` and conforming
the meter `flipMeter d ⟨a.w, firstInput a⟩ = ((zeroLike a.px).length + 1) *
(1 + a.w + 2)^d` to `a.cost d` by `zeroLike_length`; input `send a.first`
and output `send (liveFieldStream a.first) = send a.middle` hold definitionally. -/
theorem firstPaid :
    ∃ d : ℕ, 2 ≤ d ∧
      BoundedTask (fun a : Data => a.cost d) (fun a : Data => a.cost d)
        (fun a : Data => send a.first) (fun a : Data => send a.middle) := by
  obtain ⟨_K, d, hd, htask⟩ := threeBank_uniform_bounded
  refine ⟨d, hd, (htask.on (fun a : Data => ⟨a.w, firstInput a⟩)).conform ?_ ?_ ?_ ?_⟩
  · intro a
    show flipMeter d ⟨a.w, firstInput a⟩ = a.cost d
    simp only [flipMeter, cost]
    rw [show (firstInput a).val.2.2.1 = zeroLike a.px from rfl, zeroLike_length]
  · intro a
    show flipMeter d ⟨a.w, firstInput a⟩ = a.cost d
    simp only [flipMeter, cost]
    rw [show (firstInput a).val.2.2.1 = zeroLike a.px from rfl, zeroLike_length]
  · intro a
    rfl
  · intro a
    rfl

#print axioms firstValid
#print axioms firstPaid

end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
