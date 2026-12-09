/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.LinearFreeProjectionGeometry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Source labels annihilate the Cartesian span of each emitted free target

Every coordinate of a Cartesian target word may come from a different
target row. All choices equal the source off the support and differ on
the support. The physical label pairing therefore vanishes on odd supports. -/
namespace AdaptiveDFT.LinearFreeSourceOrthogonality
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open AdaptiveLabelFrames (Bit Letter label gram dot)
open AdaptiveLabelFrames.Preparation (letterWord)
open AdaptiveProductChart (Anchors Ambient ProductSets targetSpan)
open LinearFreeProjectionGeometry (Round members member_entry opposite_entry)
open LinearCoverLiveSpectrumRAM (active)
open AdaptiveLinearCover (Bits)
open LinearChargedMembersRAM (selected fixedCount)
open LinearFreeProjectionRAM (entry target Words)
open ChargedFrameWordsRAM (anchors digit letterOf_exact)
open FlatLabelConvolutionRAM (pack)
noncomputable section
variable {s k L a : ℕ}

def decoded (a L : ℕ) (T : Words.T) (r : ℕ) := anchors a L (T.look r (0,Tape.empty _)).1
def product (L a : ℕ) (T : Words.T) : ProductSets L a := fun i => univ.filter fun z => letterWord z∈target T i.val

private theorem row_number {n i : ℕ} (hi : i<2^n) : ∃ u,pack n u=i := by
  obtain ⟨u,hu⟩ := (FlatLabelConvolutionRAM.packEquiv n).surjective ⟨i,hi⟩
  exact ⟨u,congrArg Fin.val hu⟩

/-- Each physical endpoint row is the decoded alphabet word of its global
label number, on both sides of the rectangle. -/
theorem decoded_entry (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ) (c : Bits (Fin s)) (dst : Bool)
    (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k)) (i : Fin L) :
    let T := members j hj L mask fixed c dst
    letterWord (decoded a L T r i)=entry T i.val r := by
  intro T
  obtain ⟨u,rfl⟩ := row_number hr
  have hh := LinearFreeMembersRAM.read_member j hj L mask fixed c u dst
  change _=(_,_) at hh
  change letterWord (ChargedFrameWordsRAM.letterOf a (digit (a+2) L (T.look (pack (s*k) u) (0,Tape.empty _)).1 i.val))=
    ((T.look (pack (s*k) u) (0,Tape.empty _)).2).look i.val 0
  have hlt : digit (a+2) L (T.look (pack (s*k) u) (0,Tape.empty _)).1 i.val<a+2 := Nat.mod_lt _ (by omega)
  rw [letterOf_exact hlt,hq]
  dsimp only [T,members]
  rw [hh,Tape.look_tab,ite_eq_left i.isLt]

/-- The stored label ID and letter tape jointly match the actual decoded
anchors accepted by the endpoint-bank compiler. -/
theorem decoded_record (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ) (c : Bits (Fin s)) (dst : Bool)
    (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k)) :
    let T := members j hj L mask fixed c dst
    T.look r (0,Tape.empty _) = ((T.look r (0,Tape.empty _)).1,AdaptiveLabelFrames.Preparation.letters (decoded a L T r)) := by
  intro T
  apply Prod.ext
  · rfl
  have hl : ((T.look r (0,Tape.empty _)).2).len=L := by
    obtain ⟨u,rfl⟩ := row_number hr
    dsimp only [T,members]
    rw [LinearFreeMembersRAM.read_member]; rfl
  apply Tape.ext_look hl 0
  intro i hi
  let j' : Fin L := ⟨i,by omega⟩
  rw [Tape.look_of_lt (AdaptiveLabelFrames.Preparation.letters (decoded a L T r)) 0 j'.isLt]
  exact (decoded_entry j hj mask fixed c dst hq r hr j').symm

private theorem word_injective : Function.Injective (@letterWord a) := by
  intro x y h
  rcases x with _|(_|i) <;> rcases y with _|(_|j) <;> simp_all [letterWord,Fin.ext_iff] <;> omega

/-- A Cartesian target differs from a fixed decoded source exactly at the
set bits of the actual physical descriptor mask. -/
theorem different (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ) (hm : fixedCount mask L=s)
    (c : Bits (Fin s)) (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k)) (w : Anchors L a)
    (hw : ∀ i, letterWord (w i)∈target (members j hj L mask fixed c true) i.val) (i : Fin L) :
    decoded a L (members j hj L mask fixed c false) r i≠w i ↔ selected mask i.val≠0 := by
  let S := members j hj L mask fixed c false
  obtain ⟨t,ht,he⟩ := mem_image.mp (hw i)
  have htn : t<2^(s*k) := mem_range.mp ht
  obtain ⟨v,rfl⟩ := row_number htn
  obtain ⟨u,rfl⟩ := row_number hr
  have hs := decoded_entry j hj mask fixed c false hq (pack (s*k) u) hr i
  change letterWord (decoded a L S (pack (s*k) u) i)=entry S i.val (pack (s*k) u) at hs
  by_cases hin : selected mask i.val=0
  · have h1 := member_entry j hj L mask fixed hm c u false i
    have h2 := member_entry j hj L mask fixed hm c v true i
    simp only [hin,dite_true] at h1 h2
    have eq := word_injective (hs.trans (h1.trans (h2.symm.trans he)))
    exact iff_of_false (fun hn => hn eq) (not_not_intro hin)
  · have hd := opposite_entry j hj L mask fixed hm c u v i hin
    refine iff_of_true ?_ hin
    intro heq
    exact hd (hs.symm.trans ((congrArg letterWord heq).trans he.symm))

private theorem count_sum (mask : ℕ) (n : ℕ) :
    (∑ i : Fin n, if selected mask i.val=0 then (0:Bit) else 1)=(fixedCount mask n:Bit) := by
  induction n with
  | zero => simp [fixedCount]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases he : selected mask n=0 <;> simp [fixedCount,he]

/-- The actual source label pairs to zero with every coordinatewise choice
from the projected target letters, including choices drawn from distinct rows. -/
theorem source_product (ha : Even a) (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ)
    (hm : fixedCount mask L=s) (hs : Odd s) (c : Bits (Fin s)) (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k))
    (w : Anchors L a) (hw : ∀ i, letterWord (w i)∈target (members j hj L mask fixed c true) i.val) :
    dot (gram (label (decoded a L (members j hj L mask fixed c false) r))) (label w)=0 := by
  let S := members j hj L mask fixed c false
  have h (i : Fin L) :
      (if decoded a L S r i=w i then (0:Bit) else 1)=(if selected mask i.val=0 then 0 else 1) := by
    have he := different j hj mask fixed hm c hq r hr w hw i
    by_cases hx : selected mask i.val=0
    · exact (ite_eq_left (of_not_not (fun hne => (he.mp hne) hx))).trans (ite_eq_left hx).symm
    · exact (ite_eq_right (he.mpr hx)).trans (ite_eq_right hx).symm
  rw [AdaptiveLabelFrames.label_gram ha,show (∑ i, if decoded a L S r i=w i then (0:Bit) else 1)=_ from sum_congr rfl (fun i _ => h i),
    count_sum,hm]
  obtain ⟨b,hb⟩ := hs
  rw [hb,Nat.cast_add,Nat.cast_mul]
  simp [show (2:Bit)=0 by decide,CharTwo.add_self_eq_zero]

/-- The entire target span lies in the kernel of the covector of the
decoded source member, as required by the numbered chart. -/
theorem source_span (ha : Even a) (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ)
    (hm : fixedCount mask L=s) (hs : Odd s) (c : Bits (Fin s)) (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k)) :
    targetSpan (product L a (members j hj L mask fixed c true)) ≤
      LinearMap.ker (LinearAdaptedPivot.pairing (gram (label (decoded a L (members j hj L mask fixed c false) r)))) := by
  apply Submodule.span_le.mpr
  rintro x ⟨w,hw,rfl⟩
  exact source_product ha j hj mask fixed hm hs c hq r hr w (fun i => (mem_filter.mp (hw i)).2)

/-- The actual decoded source annihilates every canonical prefix column,
including the base and each allowed one-letter replacement of its anchor. -/
theorem source_front (ha : Even a) (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ)
    (hm : fixedCount mask L=s) (hs : Odd s) (c : Bits (Fin s)) (hq : a+2=2^(k+1)) (r : ℕ) (hr : r<2^(s*k))
    (A o : Anchors L a) :
    let D := product L a (members j hj L mask fixed c true)
    ∀ (_hA : ∀ i, A i∈D i) (ho : ∀ i, o i∉D i) (t : AdaptiveProductChart.FrontIndex D A),
      dot (gram (label (decoded a L (members j hj L mask fixed c false) r)))
        (AdaptiveProductChart.physicalColumn A o (AdaptiveProductChart.frontTag D A o ho t))=0 := by
  intro D hA ho t
  apply source_span ha j hj mask fixed hm hs c hq r hr
  rw [AdaptiveProductChart.target_span D A o hA ho]
  exact Submodule.subset_span ⟨t,rfl⟩

/-- Read a physical descriptor support at its occupied grade position and
colour as its actual packed integer. The complete Cartesian target span is
annihilated for every occupied row of this emitted source bank. -/
theorem occupied_span (ha : Even a) (hs : Odd s) (hq : a+2=2^(k+1)) (g j fixed color r : ℕ)
    (hg : g<L.choose s) (hj : j<LinearFreeDescriptorsRAM.live s k) (hc : color<2^s) (hr : r<2^(s*k)) :
    let jr : Round s k := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hjr := (LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask fixed color (LinearFreeMembersRAM.Z jr hjr)
    targetSpan (product L a (E true)) ≤ LinearMap.ker (LinearAdaptedPivot.pairing (gram (label (decoded a L (E false) r)))) := by
  intro jr hjr mask E
  obtain ⟨c,hword⟩ := row_number hc
  have he (dst : Bool) : members jr hjr L mask fixed c dst=E dst := by simp [members,E,hword]
  rw [←he true,←he false]
  exact source_span ha jr hjr mask fixed (LinearFreeProjectionGeometry.mask_count L s g hg) hs c hq r hr

#print axioms source_front
#print axioms decoded_record
#print axioms occupied_span
#print axioms decoded_entry
#print axioms source_product
#print axioms source_span
end
end AdaptiveDFT.LinearFreeSourceOrthogonality
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
