/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplay
import AdaptiveNativeAstraMintBeat
import AdaptiveNativeMakeWidth

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

abbrev Grid := (Fin (pre (Jb H i)) × Fin (B H i).R × Fin (B H i).C) × Fin (T (Jb H i))

def grid : Grid H i ≃ Col (Jb H i) :=
  let joint : Fin (B H i).R × Fin (B H i).C ≃ Fin (J (Jb H i)) :=
    finProdFinEquiv.trans (finCongr (physicalStride H i).symm)
  let start : Fin (pre (Jb H i)) × Fin (B H i).R × Fin (B H i).C ≃ Fin (P (Jb H i)) :=
    (Equiv.prodCongr (Equiv.refl _) joint).trans finProdFinEquiv
  ((Equiv.prodCongr start (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (by unfold P T cells; ac_rfl))

abbrev Column := Fin (pre (Jb H i)) → Fin (B H i).R → Fin (T (Jb H i)) → Fiber H i

def readGrid (X : Column H i) (z : Col (Jb H i)) :=
  let q := (grid H i).symm z
  X q.1.1 q.1.2.1 q.2 q.1.2.2

/-- Canonical words, indexed by (private prefix, shift, clock, tail).
The definition is semantic; compiling a table still requires a `Pass`. -/
def register (X : Column H i) : Cell H i where
  x z := born (readGrid H i X z).val
  width z := by
    have hp : (score H).p i ≤ m (Jb H i) + 2 := by
      rw [Nat.add_comm]; exact (score H).small i
    let f : Col (Jb H i) → ZMod ((score H).p i) := readGrid H i X
    have hr : [born (f z).val] ∈ residueBuffer f := List.mem_ofFn.mpr ⟨z,rfl⟩
    exact residueBuffer_word_length_le f hp hr List.mem_cons_self

theorem register_at (X : Column H i) (u : Fin (pre (Jb H i))) (r : Fin (B H i).R)
    (t : Fin (T (Jb H i))) (c : Fin (B H i).C) :
    (register H i X).atF (Mod (parameter := parameter) i) (site (sub H i u r c) t) = X u r t c := by
  let z : Grid H i := ((u,r,c),t)
  change NativeFieldZmod.wordValZ _ (born (readGrid H i X (grid H i z)).val) = _
  rw [wordValZ_born_val,readGrid,Equiv.symm_apply_apply]

def tableHandler : Handler H i (Fiber H i) := fun {_ _} _ _ op X d =>
  register H i (fun u r t => op (fun a => deck H i u r X a t) d)

/-- Every recipe book is evaluated on exactly the current row, including
for tables following other tables and nontrivial routes. -/
theorem tableAgreement (u : Fin (pre (Jb H i))) (r : Fin (B H i).R)
    {A D : Type} {K : ℕ} (t : Script H i A D) (book : AstraPivot.Recipe.Books K t)
    (X : A → Cell H i) : AtTables H i u r (tableHandler H i) t book X := by
  induction t with
  | route => trivial
  | seq a b ia ib => exact ⟨ia book.1 X,ib book.2 _⟩
  | table op =>
    unfold AtTables Agrees
    funext d t c
    rw [AstraPivot.Recipe.walk]
    refine Eq.trans ?_ (congrFun (AstraPivot.Recipe.tableRun_eq (F := op) book (deck H i u r X) d t).symm c)
    exact register_at H i (fun u r t => op (fun a => deck H i u r X a t) d) u r t c

#print axioms register_at
#print axioms tableAgreement
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
