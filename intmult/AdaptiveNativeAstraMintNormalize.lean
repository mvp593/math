/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintLocal

/-! Canonicalize a raw coefficient output at the same physical addresses.
The modulus is a generated field (a tally projection), not a table. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativePairLoop.Path NativeFieldZmod
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable {I : Type} {R N p : I → ℕ}

def bornBank {p n : ℕ} (y : Fin n → ZMod p) : Buffer := List.ofFn fun i => [born (y i).val]

def headVal (p : ℕ) (a : List Word) : ZMod p := wordValZ p (a.headD [])

theorem reduceWords (x : (i : I) → Fin (N i) → List Word) (hp : ∀ i, 0 < p i) (dp : Dom R p)
    (hx : Dom (fun j : Across N => R j.1) (fun j => size (x j.1 j.2))) :
    Fast R N (fun i => (tally (p i),List.ofFn (x i)))
      (fun i => bornBank (fun k => headVal (p i) (x i k))) := by
  let src (j : Across N) := x j.1 j.2
  let dst (j : Across N) := [born (headVal (p j.1) (src j)).val]
  refine mapWith (x := src) (y := dst) (domTally dp) hx ?_
  let r := localRegime (x := src) (domTally dp) hx
  have inp : r.Has (fun j => (tally (p j.1),src j)) := Regime.self
  have hword := (spart inp).ez (Iter.leader [])
  have fig : Figure r (fun j => value ((src j).headD [])) := ⟨_,hword,fun _ => rfl⟩
  have h := (fig.modded (Figure.of_spoken (toNum (fpart inp)))).pay
    ((dp.map (Sigma.fst : Across N → I)).mono (fun j => (Nat.mod_lt _ (hp j.1)).le))
  have H := single ((cash h).ez easy_chart)
  convert H using 1
  funext j
  let : NeZero (p j.1) := ⟨(hp j.1).ne'⟩
  simp only [dst,headVal,wordValZ,ZMod.val_natCast,tally_length]

theorem readBank {p n : ℕ} [NeZero p] (x : Fin n → ZMod p) (h : (bornBank x).length = n) :
    readFlat p (bornBank x) h 0 = x := by
  funext i
  rw [readFlat_apply,List.getElem?_eq_getElem (l := bornBank x) (by rw [h]; exact i.isLt)]
  simp only [bornBank,List.getElem_ofFn,List.getElem?_cons_zero,Option.getD_some,wordValZ,birthValue]
  exact ZMod.natCast_zmod_val _

theorem readHead {p n : ℕ} (x : Buffer) (h : x.length = n) (i : Fin n) :
    headVal p (x.get (i.cast h.symm)) = readFlat p x h 0 i := by
  rw [readFlat_apply,List.getElem?_eq_getElem (l := x) (by rw [h]; exact i.isLt),Option.getD_some]
  change headVal p x[i.val] = _
  unfold headVal; cases x[i.val] <;> rfl

#print axioms reduceWords
#print axioms readBank
#print axioms readHead
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
