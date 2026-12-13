/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSumTokens
import AdaptiveNativeMatchStage
import AdaptiveNativeMatchSum

/-! Transport each child action through padding and the two spectator
embeddings. Combine them using the split of assembled query-bank actions. -/
namespace AdaptiveTape.NativeMatch.SumNode
open NativePairLoop.Path NativeCycle NativeSite NativeLarge NativeFieldZmod
open AdaptiveNativeTilePhase
noncomputable section
set_option maxHeartbeats 1200000

variable {p b d P S : ℕ} [Fact p.Prime] {l : Limits}
  (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)

/-- The operator used after the branch prefix, with identity padding. -/
def branch (f : Formula) (s : ℕ) : Module.End (ZMod p) (Vec p l.n) :=
  if s < f.stageLen then action a w m x f s else 1

theorem branch_apply (f : Formula) (s : ℕ) (y : Vec p l.n) :
    branch a w m x f s y =
      if _ : s < f.stageLen then action a w m x f s y else y := by
  unfold branch
  split <;> rfl

theorem branch_embed {f : Formula} {hf : f.valid}
    {hn : P * largeRadixProd (phaseRadixAt p) f * S = l.n}
    (H : Matches a w m x f hf hn) (i : ZMod b) (pre : Fin P) (post : Fin S)
    (y : Vec p (largeRadixProd (phaseRadixAt p) f)) :
    branch a w m x f i.val (embed hn pre post y) =
      embed hn pre post (stages (realize x f hf).ops i y) := by
  rw [branch_apply]
  split
  · rename_i h
    exact H _ h pre post y
  · rename_i h
    have hp : (realize x f hf).ops.length ≤ i.val := by
      rw [(realize x f hf).len]
      exact Nat.le_of_not_gt h
    rw [stages, List.getElem?_eq_none_iff.mpr hp]
    rfl

variable [NeZero b]

/-- Branch selection, mask support and the two actual token prefixes. -/
theorem branch_split {M N : ℕ} (id : ℕ) (u v : Formula) {s : ℕ} (hs : s < b)
    (hn : P * (b*b*d*M*N) * S = l.n)
    (hcoeff : ∀ q z, wordValZ p (a.coeff q z) = (z : ZMod p))
    (hdims : Dims a id P b d (M*N*S)) (A : Fin b → Fin d → Fin d → ZMod p)
    (haw : PhaseWords a id A)
    (pre : Fin P) (post : Fin S) (i j : ZMod b) (k : Fin d) (r : Fin M) (t : Fin N) :
    action a w m x (.sum id b u v) s (slot hn pre post i j k r t 1) =
      branch a w m x u i.val (slot hn pre post (i+1) j k r t 1) +
      ∑ k', A (digit i) k' k • branch a w m x v j.val (slot hn pre post i (j+1) k' r t 1) := by
  let clk := fun c : Bool => if c then j.val else i.val
  have hclk : ∀ c, clk c < b := by
    rintro (_|_)
    · exact i.val_lt
    · exact j.val_lt
  rw [action_sum_split a w m x id b s u v _ hs clk hclk
    (fun _ h => slot_support a id hn hdims pre post i j k r t h) hcoeff,
    ← branch_apply, ← branch_apply,
    left_prefix a w id hn hdims, right_prefix a w id hn hdims _ _ _ _ _ _ _ A haw,
    map_sum]
  simp only [map_smul]
  rfl

variable (u v : Formula) (hu : u.valid) (hv : v.valid)

local notation "U" => largeRadixProd (phaseRadixAt p) u
local notation "V" => largeRadixProd (phaseRadixAt p) v

theorem action_column (id : ℕ) {s : ℕ} (hs : s < b)
    (hn : P * (b*b*d*U*V) * S = l.n)
    (hcoeff : ∀ q z, wordValZ p (a.coeff q z) = (z : ZMod p))
    (hdims : Dims a id P b d (U*V*S)) (A : Fin b → Fin d → Fin d → ZMod p)
    (haw : PhaseWords a id A)
    (hL : ∀ hnL, Matches a w m x u hu (P := P * (b*b*d)) (S := V*S) hnL)
    (hR : ∀ hnR, Matches a w m x v hv (P := P * (b*b*d) * U) (S := S) hnR)
    (pre : Fin P) (post : Fin S) (i j : ZMod b) (k : Fin d) (r : Fin U) (t : Fin V) :
    action a w m x (.sum id b u v) s (slot hn pre post i j k r t 1) =
      (∑ r', stages (realize x u hu).ops i (Pi.single r 1) r' •
        slot hn pre post (i+1) j k r' t 1) +
      ∑ k', A (digit i) k' k •
        ∑ t', stages (realize x v hv).ops j (Pi.single t 1) t' •
          slot hn pre post i (j+1) k' r t' 1 := by
  have hnL : P*(b*b*d)*U*(V*S) = l.n := by rw [← hn]; ring
  have hnR : P*(b*b*d)*U*V*S = l.n := by rw [← hn]; ring
  rw [branch_split a w m x id u v hs hn hcoeff hdims A haw]
  apply congrArg₂ (· + ·)
  · rw [slot_childL hn pre post (i+1) j k r t _ hnL, ← embed_single,
      branch_embed a w m x (hL hnL) i, embed_childL hn]
  · apply Finset.sum_congr rfl
    intro k' _
    rw [slot_childR hn pre post i (j+1) k' r t _ hnR, ← embed_single,
      branch_embed a w m x (hR hnR) j, embed_childR hn]

#print axioms branch_embed
#print axioms branch_split
#print axioms action_column
end
end AdaptiveTape.NativeMatch.SumNode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
