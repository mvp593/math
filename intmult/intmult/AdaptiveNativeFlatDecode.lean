/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction
import AdaptiveNativeTileInject

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeTileInject
open AdaptiveNativePairedValue AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeTileClear
open NativeTileStock

/-- **Flat decode of an `Action` output bank.**

For `a : Action`, prime modulus `M = value a.p`, and bit rows of the
expected flat shape (`P*b*S` rows, each of length `k`), if the destination
bank of `a.out` over `ZMod M` at every valid word coordinate `t` and every
flat ordinal `idx pr h r` is the `0`/`1` digit of the corresponding row
entry, then low-bit decoding (`decodeRows` from `AdaptiveNativeTileInject`)
of `a.out` returns exactly `rows`.

No further hypotheses on `a` are needed: the canonical bound
`< value a.p` for every word of `a.out` comes from `canonical_runStages`
started at the zeroed initializer (`canonical_zeros`), and the flat shape
of `a.out` comes from `runStages_good` applied to `a.good`/`a.valid`. -/
theorem Action.decodeRows_out (a : Action) (hM : Nat.Prime (value a.p))
    (rows : List (List Bool))
    (hlen : rows.length = a.i.P * a.i.b * a.i.S)
    (hrows : ∀ row ∈ rows, row.length = a.i.k)
    (hbank : ∀ (t : ℕ), t < a.i.k →
      ∀ (pr : Fin a.i.P) (h : Fin a.i.b) (r : Fin a.i.S),
        AdaptiveNativePairedValue.dstBank (P := value a.p) (Pd := a.i.P)
            (b := a.i.b) (S := a.i.S) a.out t pr h r
          = ((digit ((rows[(AdaptiveNativeDigitOrdinal.idx pr h r).val]?.getD [])[t]?.getD false)) : ZMod (value a.p))) :
    AdaptiveTape.NativeTileInject.decodeRows a.out = rows := by
  have hMpos : 0 < value a.p := hM.pos
  have hM1 : 1 < value a.p := hM.one_lt
  -- Canonicality of the initial (zeroed) bank.
  have hcanon0 : CanonicalWords (value a.start.1.1) a.start.2 := by
    show CanonicalWords (value a.p)
      (zeros (tileBank a.stock).flatten.flatten)
    exact canonical_zeros hMpos _
  -- Canonicality preserved along the whole stage run: every word of
  -- `a.out` has value `< value a.p`.
  have hcanon : CanonicalWords (value a.p) a.out :=
    canonical_runStages a.fs hMpos hcanon0
  -- Flat shape of the output bank from `Good` preservation.
  have hgood : Good a.i (runStages stepFun a.fs a.start) :=
    runStages_good a.i a.fs a.start a.valid a.good
  have houtlen : a.out.length = a.i.P * a.i.b * a.i.S := hgood.hd
  have houtfull : ∀ rec ∈ a.out, rec.length = a.i.k := hgood.full
  have hlenDec : (AdaptiveTape.NativeTileInject.decodeRows a.out).length
      = rows.length := by
    simp [AdaptiveTape.NativeTileInject.decodeRows, houtlen, hlen]
  apply List.ext_getElem hlenDec
  intro z hzD hzR
  have hzout : z < a.out.length := by
    have h : z < rows.length := hzR
    rw [hlen] at h
    rw [houtlen]
    exact h
  have hzP : z < a.i.P * a.i.b * a.i.S := houtlen ▸ hzout
  -- The output row and target row at ordinal `z`.
  have hrecLen : (a.out[z]'hzout).length = a.i.k :=
    houtfull _ (List.getElem_mem hzout)
  have hrowLen : (rows[z]'hzR).length = a.i.k :=
    hrows _ (List.getElem_mem hzR)
  -- Decompose the flat ordinal `z` as `idx pr h r`.
  obtain ⟨⟨⟨pr, h⟩, r⟩, hidx⟩ :=
    AdaptiveNativeDigitOrdinal.idx_surjective
      (⟨z, hzP⟩ : Fin (a.i.P * a.i.b * a.i.S))
  have hidxval : (AdaptiveNativeDigitOrdinal.idx pr h r).val = z := by
    have := congrArg Fin.val hidx
    simpa using this
  -- Pointwise on the row.
  have hrowEq : AdaptiveTape.NativeTileInject.decodeRow (a.out[z]'hzout)
      = rows[z]'hzR := by
    apply List.ext_getElem
    · simp [AdaptiveTape.NativeTileInject.decodeRow, hrecLen, hrowLen]
    · intro t htD htR
      have htD' : t < (a.out[z]'hzout).length := by
        simpa [AdaptiveTape.NativeTileInject.decodeRow] using htD
      have htk : t < a.i.k := hrecLen ▸ htD'
      -- The hypothesis at this flat coordinate.
      have hb := hbank t htk pr h r
      unfold AdaptiveNativePairedValue.dstBank at hb
      rw [hidxval] at hb
      simp only [List.getElem?_eq_getElem hzout, List.getElem?_eq_getElem hzR,
        List.getElem?_eq_getElem htD', List.getElem?_eq_getElem htR,
        Option.getD_some] at hb
      -- Canonical bound `< value a.p` for this output word.
      have hmem : ((a.out[z]'hzout)[t]'htD') ∈ a.out.flatten := by
        apply List.mem_flatten.mpr
        exact ⟨a.out[z]'hzout, List.getElem_mem hzout, List.getElem_mem htD'⟩
      have hlt : value ((a.out[z]'hzout)[t]'htD') < value a.p :=
        hcanon _ hmem
      -- Bounded residue determines the low bit.
      have hdec : AdaptiveTape.NativeTileInject.decodeWord
          ((a.out[z]'hzout)[t]'htD') = (rows[z]'hzR)[t]'htR :=
        AdaptiveTape.NativeTileInject.decodeWord_of_bounded_zmod hM1 _ hlt hb
      simpa [AdaptiveTape.NativeTileInject.decodeRow] using hdec
  simpa [AdaptiveTape.NativeTileInject.decodeRows] using hrowEq

#print axioms Action.decodeRows_out

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
