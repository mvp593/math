import Submission.CurveWitness
import Submission.CommonLineWitness
import Submission.UnitDistanceStatement

/-! Final algebraic step, with inputs stated at the interface of the generic
extraction and negligible-height transfer. No planar exponent is asserted. -/

namespace GridRefinement
open Polynomial OAI.PlanarUnitDistances.BivariateMaps

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

/-- The coordinates selected by the finite-grid transfer. -/
def LabelGrid.positions {n m : ℕ} [NeZero n] [NeZero m] (G : LabelGrid k F n m) :
    GridPositions F n m :=
  ⟨G.z, G.w, G.a, G.b⟩

omit [CharZero k] [CharZero F] [IsAlgClosed F] in
/-- Apply an obstruction on the same coordinates and labels produced by extraction. -/
theorem LabelGrid.false_of_obstruction {n m : ℕ} [NeZero n] [NeZero m]
    (G : LabelGrid k F n m) (h : GridObstruction (k := k) (F := F) n m)
    (B : Subfield F) (I : F) (hI : I^2 = -1) (hpos : GeneralPosition B G.positions) : False :=
  h B I hI G.positions hpos G.l G.trans G.dist G.rect

inductive GridBranch
  | general | lineAnchors | commonLine
  deriving DecidableEq

def GridBranch.rows : GridBranch → ℕ
  | .general => 8
  | .lineAnchors => 6
  | .commonLine => 4

def GridBranch.columns : GridBranch → ℕ
  | .general | .lineAnchors => 4
  | .commonLine => 3

instance (b : GridBranch) : NeZero b.rows := ⟨by cases b <;> decide⟩
instance (b : GridBranch) : NeZero b.columns := ⟨by cases b <;> decide⟩

/-- This counts indexed selected edges, not all edges in the source graph. -/
def GridBranch.selectedEdges (b : GridBranch) := Fintype.card (Fin b.rows × Fin b.columns)

@[simp] theorem selected_edges_exact : ∀ b : GridBranch, b.selectedEdges =
    match b with | .general => 32 | .lineAnchors => 24 | .commonLine => 12 := by
  intro b; cases b <;> decide

def AffineAnchors {n : ℕ} (B : Subfield F) (a b : Fin n → F) : Prop :=
  ∃ e c : B, e ≠ 0 ∧ ∀ j, b j = (e : F)*a j+c

/-- Data supplied by extraction (joint independence and locus information),
separated from the edge label conditions in `LabelGrid`. With a single line,
the grid is oriented with that line on the anchor side. -/
inductive Extracted (B : Subfield F) : (b : GridBranch) →
    LabelGrid k F b.rows b.columns → Prop
  | planeCurve (b : GridBranch) (G : LabelGrid k F b.rows 4)
      (hsize : b = .general ∨ b = .lineAnchors)
      (g : B[X][X]) (hg : g ≠ 0) (hr : OnCurve B g G.a G.b)
      (hjoint : AlgebraicIndependent B (Sum.elim (PlaneParameters G.z G.w) G.a))
      (hb : Function.Injective G.b) (hline : b = .lineAnchors → AffineAnchors B G.a G.b) :
      Extracted B b (cast (by rcases hsize with rfl | rfl <;> rfl) G)
  | curvePlane (G : LabelGrid k F 8 4)
      (f : B[X][X]) (hf : Irreducible (bimap (algebraMap B F) f)) (hfd : f.natDegree ≠ 0)
      (hl : OnCurve B f G.z G.w)
      (hjoint : AlgebraicIndependent B (Sum.elim (CurveParameters G.z) (PlaneParameters G.a G.b))) :
      Extracted B .general G
  | curveCurve (b : GridBranch) (G : LabelGrid k F b.rows 4)
      (hsize : b = .general ∨ b = .lineAnchors)
      (f g : B[X][X]) (hf : Irreducible (bimap (algebraMap B F) f))
      (hg : Irreducible (bimap (algebraMap B F) g))
      (hfd : f.natDegree ≠ 0) (hgd : g.natDegree ≠ 0)
      (hfs : (Bivariate.swap f).natDegree = f.natDegree) (hgs : (Bivariate.swap g).natDegree ≠ 0)
      (hl : OnCurve B f G.z G.w) (hr : OnCurve B g G.a G.b)
      (hjoint : AlgebraicIndependent B (Sum.elim (CurveParameters G.z) G.a))
      (hb : Function.Injective G.b) (hline : b = .lineAnchors → AffineAnchors B G.a G.b)
      (hunit : g ∣ f → ∀ u v : B, ∃ z w : F, f.eval₂ (aeval z).toRingHom w=0 ∧
        (z-(u : F))*(w-(v : F))≠1) :
      Extracted B b (cast (by rcases hsize with rfl | rfl <;> rfl) G)
  | common (G : LabelGrid k F 4 3) (e c : B) (he : e ≠ 0)
      (hb : ∀ j, G.b j = (e : F)*G.a j+c) (hw : ∀ i, G.w i = (e : F)*G.z i+c)
      (hjoint : AlgebraicIndependent B (Sum.elim (CurveParameters G.z) G.a)) :
      Extracted B .commonLine G

/-- The three local final contradictions. The generic joint data do not
assume a surviving point or any normalized coefficient fields. -/
theorem no_extracted_grid (B : Subfield F) (I : F) (hI : I^2 = -1)
    (b : GridBranch) (G : LabelGrid k F b.rows b.columns) (h : Extracted B b G) : False := by
  cases h with
  | planeCurve b G hs g hg hr hj hb hl =>
    apply plane_curve_witness G B I hI g hg hr hj hb
    rcases hs with h | h
    · exact Or.inl (congrArg GridBranch.rows h)
    · exact Or.inr ⟨congrArg GridBranch.rows h, hl h⟩
  | curvePlane G f hf hfd hl hj => exact eight_four_curve_plane G B I hI f hf hfd hl hj
  | curveCurve b G hs f g hf hg hfd hgd hfs hgs hl hr hj hb hline hu =>
    apply curve_curve_witness G B I hI f g hf hg hfd hgd hfs hgs hl hr hj hb _ hu
    rcases hs with h | h
    · exact Or.inl (congrArg GridBranch.rows h)
    · exact Or.inr ⟨congrArg GridBranch.rows h, hline h⟩
  | common G e c he hb hw hj => exact four_three_common_line G B I hI e c he hb hw hj

end GridRefinement
