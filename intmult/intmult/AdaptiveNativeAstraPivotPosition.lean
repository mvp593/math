/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotStage
import AdaptiveNativeAstraPivotDigits

/-! # Read the atlas at the physical packet ordinals

Only the early LEFT and late RIGHT reserve banks are used. The other two
banks, gap, suffix, padding and record bit are passed through unchanged.
This order puts the main slots between the triangular dependencies. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange NativeAstraChart Digits
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512

variable {p k f m G S N : ℕ}

def wordIndex (p k : ℕ) : Word p (2^k) ≃ Fin (Fintype.card (Word p (2^k))) :=
  (packEquiv _ _).trans (finCongr (card_word p (2^k)).symm)

def labelIndex (p k : ℕ) : Lbl p k ≃ Fin (Fintype.card (Lbl p k)) :=
  ((Equiv.piCongrRight fun _ => wordIndex p k).trans (packEquiv _ _)).trans
    (finCongr (by simp [Lbl,Label]))

def axisIndex (p k : ℕ) : Axis p k ≃ Fin (hammingReserve p k) :=
  (Equiv.prodCongr (Equiv.refl _) (wordIndex p k)).trans finProdFinEquiv

def bankIndex (p k f : ℕ) : Reserve p k (2^f) ≃ Fin ((2^f)^hammingReserve p k) :=
  (Equiv.arrowCongr (axisIndex p k) (ZMod.finEquiv (2^f)).symm.toEquiv).trans (packEquiv _ _)

abbrev Capacity (p k f m G S : ℕ) :=
  count ((2^f)^hammingReserve p k) ((2^f)^m) G (((2^f)^hammingReserve p k)*S)

variable (h : Capacity p k f m G S = N)

def loc (h : Capacity p k f m G S = N) (g : Fin G) (s : Fin S) (x : Addr p k (2^f) m) : Fin N :=
  let d := (ZMod.finEquiv (2^f)).symm
  pos h (bankIndex p k f x.1) g (NativeFourier.Axis.cat (bankIndex p k f x.2.2) s)
    (fun j => d (x.2.1 j).1) (fun j => d (x.2.1 j).2)

theorem loc_surj (z : Fin N) : ∃ g s x, z = loc h g s x := by
  obtain ⟨u,l,g,r,t,rfl⟩ := NativeFourier.Axis.atRow_surj h z
  obtain ⟨v,s,rfl⟩ := NativeFourier.Axis.cat_surj t
  obtain ⟨a,rfl⟩ := (bankIndex p k f).surjective u
  obtain ⟨b,rfl⟩ := (bankIndex p k f).surjective v
  obtain ⟨x,rfl⟩ := pack_surj _ _ l
  obtain ⟨y,rfl⟩ := pack_surj _ _ r
  refine ⟨g,s,(a,fun j => (ZMod.finEquiv _ (x j),ZMod.finEquiv _ (y j)),b),?_⟩
  simp only [loc,pos,RingEquiv.symm_apply_apply]

/-- A literal permutation of the suffix, not only an embedding. -/
def layout : (Fin G × Fin S × Addr p k (2^f) m) ≃ Fin N :=
  Equiv.ofBijective (fun z => loc h z.1 z.2.1 z.2.2) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨by intro z; obtain ⟨g,s,t,e⟩ := loc_surj h z; exact ⟨(g,s,t),e.symm⟩,
     by
       have hw := Fintype.card_congr (bankIndex p k f)
       rw [Fintype.card_fin] at hw
       change Fintype.card (Fin G × Fin S × Reserve p k (2^f) ×
         (Fin m → Pair (2^f)) × Reserve p k (2^f)) = _
       simp only [Fintype.card_prod,hw,Fintype.card_fun,Fintype.card_fin]
       rw [← h]
       simp only [ZMod.card,mul_pow,Capacity,count]; ring⟩)

theorem loc_Q (g : Fin G) (s : Fin S) (x : Addr p k (2^f) m) (j : Fin m) :
    (NativeFourier.Axis.band h).Q j (loc h g s x) = loc h g s (Q j x) := by
  unfold loc
  dsimp only [Q]
  rw [swap_digit]
  congr 1 <;> funext i <;> by_cases e : i = j <;> simp [e]

variable [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
open StageScript

theorem plan_physical (hp : 2 < p) (g : Fin G) (s : Fin S) (a : E →+ E) (b : Fin m → E →+ E)
    (X : Lbl p k → Fin N → E) (w : Lbl p k) (x : Addr p k (2^f) m) :
    eval (perm hp k m f) (plan p k a b) (fun v t => X v (loc h g s t)) w x =
      a (X w (loc h g s x)) + ∑ j, b j (X w ((NativeFourier.Axis.band h).Q j (loc h g s x))) := by
  rw [plan_eq]; simp only [loc_Q]
end
#print axioms layout
#print axioms loc_Q
#print axioms plan_physical
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
