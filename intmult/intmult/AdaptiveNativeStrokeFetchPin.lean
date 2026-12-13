/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFindKey
import AdaptiveNativeStrokeAtlasFeed
import AdaptiveNativeStrokeVisitKeys

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open FindKey39 PinWire NativeSite.AstraMint.StrokeAnchor VisitKeysSlim35
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

abbrev AtlasEntry := Incidence.Key × List Point × List Record

def testEntry (q : Incidence.Key × AtlasEntry) : List Record :=
  bif keyEq (q.1,q.2.1) then q.2.2.2 else []

def fetchPin := polyFlat testEntry

theorem fetchPin_poly : Poly fetchPin := by
  have a : Poly (fun q : Incidence.Key × AtlasEntry => (q.1,q.2.1)) := by fun_prop
  have b : Poly (fun q : Incidence.Key × AtlasEntry => q.2.2.2) := by fun_prop
  have t : Poly testEntry := (a.compose keyEq_poly).choose b (Easy.const []).poly
  exact polyFlat_poly default default t

variable {p k : ℕ} {hp : 0 < p}

def libraryRow (r : HammingRectangleKey p k hp) : AtlasEntry :=
  (Incidence.key r,points r,(pick r).toList.map (record r))

private theorem skipMissing (r : HammingRectangleKey p k hp) (rs : List (HammingRectangleKey p k hp))
    (hr : r ∉ rs) : fetchPin (Incidence.key r,rs.map libraryRow) = [] := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    simp only [List.mem_cons,not_or] at hr
    have hn := Bool.eq_false_iff.mpr (mt keyEq_labelKey_iff.mp hr.1)
    have hs : testEntry (Incidence.key r,libraryRow s) = [] := by simp [testEntry,libraryRow,hn]
    change testEntry (Incidence.key r,libraryRow s) ++ fetchPin (Incidence.key r,rs.map libraryRow) = []
    rw [hs,ih hr.2]; rfl

theorem fetchPin_eq (r : HammingRectangleKey p k hp) (rs : List (HammingRectangleKey p k hp))
    (hd : rs.Nodup) (hr : r ∈ rs) :
    fetchPin (Incidence.key r,rs.map libraryRow) = (pick r).toList.map (record r) := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    obtain ⟨hs,ht⟩ := List.nodup_cons.mp hd
    change testEntry (Incidence.key r,libraryRow s) ++ fetchPin (Incidence.key r,rs.map libraryRow) = _
    rcases List.mem_cons.mp hr with h | h
    · subst s
      rw [skipMissing r rs hs,List.append_nil]
      simp [testEntry,libraryRow,keyEq_labelKey_iff]
    · have hn : keyEq (Incidence.key r,Incidence.key s) = false :=
        Bool.eq_false_iff.mpr (fun he => hs (keyEq_labelKey_iff.mp he ▸ h))
      have hz : testEntry (Incidence.key r,libraryRow s) = [] := by simp [testEntry,libraryRow,hn]
      rw [hz,List.nil_append,ih ht h]

#print axioms fetchPin_poly
#print axioms fetchPin_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
