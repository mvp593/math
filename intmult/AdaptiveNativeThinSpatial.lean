/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeAstraMintOrdinal
import AdaptiveNativeAstraMintFlip

/-! Flat-to-spatial conversion for thin cases (chapters 03–04).

For every `v : Case`, the flat bank `List.ofFn (x v)` is converted to the
spatial bank `Narrow.outer (fun i u => x v (v.batch.addr rfl (i, u)))` and
back.  The route is `Ordinal.both` (flat ↔ shift rows, with the arbitrary
header kept as a spectator) composed with `Narrow.reversible`
(shift rows = `Narrow.inner` ↔ `Narrow.outer`); the tallies needed by
`Narrow.reversible` are extracted from the given `Rulers` certificate.
All parameters vary with `v`; nothing is specialised. -/
namespace AdaptiveTape.NativeFourier.ThinRun.Spatial
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512

/-- Both directions, flat ↔ spatial, for an arbitrary record bank whose
entries are bounded in the `Dom Case.R` width, under an arbitrary header
carrying the `Rulers` certificate at scale `(Case.R, Case.N)`. -/
theorem flat_spatial_both {Hdr : Type} [Codec Hdr]
    (hdr : Case → Hdr)
    (hr : Rulers Case.R Case.N (fun v => v.batch.P)
      (fun v => v.batch.C * v.batch.S) hdr)
    (x : (v : Case) → Fin v.batch.N → List Word)
    (width : Case → ℕ) (hw : Dom Case.R width)
    (hx : ∀ v j, size (x v j) ≤ width v) :
    Fast Case.R Case.N (fun v => (hdr v, List.ofFn (x v)))
        (fun v => Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v) ∧
    Fast Case.R Case.N
        (fun v => (hdr v, Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v))
        (fun v => List.ofFn (x v)) := by
  -- The shift rows are exactly `Narrow.inner` of the spatial family.
  have hshift : (fun v => Narrow.inner
      (fun v i u => x v (v.batch.addr rfl (i, u))) v)
      = Ordinal.shiftRows (fun v : Case => v.batch) x := by
    funext v
    simp only [Narrow.inner, Ordinal.shiftRows]
  obtain ⟨ord1, ord2⟩ := Ordinal.both (fun v : Case => v.batch) x hr hw hx
  have ord1i : Fast Case.R Case.N (fun v => (hdr v, List.ofFn (x v)))
      (fun v => Narrow.inner (fun v i u => x v (v.batch.addr rfl (i, u))) v) := by
    rw [hshift]; exact ord1
  have ord2i : Fast Case.R Case.N
      (fun v => (hdr v, Narrow.inner (fun v i u => x v (v.batch.addr rfl (i, u))) v))
      (fun v => List.ofFn (x v)) := by
    have h2 : Fast Case.R Case.N
        (fun v => (hdr v, Ordinal.shiftRows (fun v : Case => v.batch) x v))
        (fun v => List.ofFn (x v)) := ord2
    rwa [← hshift] at h2
  -- Cost of the narrow transpose, from the rulers and the width bound.
  have hCpos : ∀ v : Case, 0 < v.batch.C := by
    intro v
    have hpos : 0 < v.batch.C * v.batch.S := hr.tail v
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hcost := outer_cost (P := fun v : Case => v.batch.span * v.batch.S)
    (R := Case.R) (N := Case.N) (T := fun _ => 1) (B := width)
    (fun v => Nat.mul_pos (Nat.mul_pos (hr.pre v) (hCpos v)) v.batch.post)
    hr.positive (fun _ => Nat.zero_lt_one)
    (fun v => by
      have hs := hr.split v
      simp only [Nat.mul_one]
      calc (v.batch.span * v.batch.S) * v.batch.R
          = v.batch.P * v.batch.R * (v.batch.C * v.batch.S) := by ring
        _ = v.batch.N := hs)
    hw
  obtain ⟨rev1, rev2⟩ := Narrow.reversible
    (fun v i u => x v (v.batch.addr rfl (i, u)))
    (fun v i u => by
      show size (x v _) ≤ blockSize 1 (width v)
      unfold blockSize
      exact (hx v _).trans (by omega))
    hcost
  have hfitHdr : Fits Case.R Case.N hdr := hr.r.start
  -- Tally of `span * S`: replicate the `(C*S)`-tally `P` times, then flatten.
  have tallyQrep : Fast Case.R Case.N hdr
      (fun v => List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S))) := by
    have hcostPQ : Cost Case.R Case.N
        (fun v => v.batch.P * (v.batch.C * v.batch.S)) :=
      (Cost.vol Case.R Case.N).mono (fun v => by
        have hs := hr.split v
        calc v.batch.P * (v.batch.C * v.batch.S)
            = 1 * (v.batch.P * (v.batch.C * v.batch.S)) := (Nat.one_mul _).symm
          _ ≤ v.batch.R * (v.batch.P * (v.batch.C * v.batch.S)) :=
              Nat.mul_le_mul_right _ (hr.positive v)
          _ = v.batch.N := by
              have h2 : v.batch.R * (v.batch.P * (v.batch.C * v.batch.S))
                  = v.batch.P * v.batch.R * (v.batch.C * v.batch.S) := by ring
              rw [h2]; exact hs
        )
    exact Fast.lengths hr.p hr.t hcostPQ
  have tallyQ' : Fast Case.R Case.N hdr
      (fun v => tally (v.batch.span * v.batch.S)) := by
    refine (tallyQrep.thenDo (Fast.easy tallyQrep.finish Easy.flatten)).eq (fun v => ?_)
    have hlen : (List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S))).flatten.length
        = v.batch.span * v.batch.S := by
      have hall : ∀ t ∈ List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S)),
          t.length = v.batch.C * v.batch.S := by
        intro t ht
        obtain ⟨_, _, rfl⟩ := List.mem_replicate.mp ht
        rw [tally_length]
      have hf : (List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S))).flatten.length
          = (List.map List.length (List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S)))).sum :=
        List.length_flatten
      rw [hf]
      have hmap : (List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S)).length) = List.map List.length (List.replicate (v.batch.P) (tally (v.batch.C * v.batch.S))) := by
        rw [List.map_replicate]
      rw [← hmap, List.sum_replicate, tally_length]
      ring
    exact (recover_tally _).symm.trans (congrArg tally hlen)
  constructor
  · -- Flat → spatial: transpose with the header kept as a left spectator,
    -- then supply both tallies (from the preserved header) to `rev2`.
    have step0 := ord1i
    have toTallies : Fast Case.R Case.N
        (fun v => (hdr v, List.ofFn (x v)))
        (fun v => ((tally (Case.R v), tally (v.batch.span * v.batch.S)),
          Narrow.inner (fun v i u => x v (v.batch.addr rfl (i, u))) v)) := by
      have hR : Fast Case.R Case.N (fun v => (hdr v, List.ofFn (x v)))
          (fun v => tally (Case.R v)) :=
        (Fast.easy step0.start Easy.fst).thenDo hr.r
      have hQ : Fast Case.R Case.N (fun v => (hdr v, List.ofFn (x v)))
          (fun v => tally (v.batch.span * v.batch.S)) :=
        (Fast.easy step0.start Easy.fst).thenDo tallyQ'
      have hI : Fast Case.R Case.N (fun v => (hdr v, List.ofFn (x v)))
          (fun v => Narrow.inner (fun v i u => x v (v.batch.addr rfl (i, u))) v) :=
        step0.thenDo (Fast.easy step0.finish Easy.identity)
      exact (hR.pair hQ).pair hI
    exact toTallies.thenDo rev2
  · -- Spatial → flat: manufacture the `R` tally, transpose, restore the header.
    have fit0 : Fits Case.R Case.N
        (fun v => (hdr v, Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v)) :=
      hfitHdr.pair rev2.finish
    have eR : Fast Case.R Case.N
        (fun v => (hdr v, Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v))
        (fun v => tally (Case.R v)) :=
      (Fast.easy fit0 Easy.fst).thenDo hr.r
    have eOut : Fast Case.R Case.N
        (fun v => (hdr v, Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v))
        (fun v => Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v) :=
      Fast.easy fit0 Easy.snd
    have eHdr : Fast Case.R Case.N
        (fun v => (hdr v, Narrow.outer (fun v i u => x v (v.batch.addr rfl (i, u))) v))
        hdr :=
      Fast.easy fit0 Easy.fst
    exact ((eHdr.pair (eR.pair eOut)).thenDo (rev1.right hfitHdr)).thenDo ord2i

#print axioms flat_spatial_both
end
end AdaptiveTape.NativeFourier.ThinRun.Spatial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
