/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDeck

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 900000

private theorem gradeLe (f : Formula) : f.grade ≤ f.treeSize := by
  induction f <;> simp only [Formula.grade,treeSize] <;> omega

private theorem stageLe (f : Formula) (h : f.valid) : f.stageLen ≤ f.treeSize :=
  (f.stageLen_eq_grade_of_valid h).trans_le (gradeLe f)

private theorem tilesLe (f : Formula) : (tiles f).length ≤ f.treeSize := by
  induction f <;> simp only [tiles,List.length_append,List.length_cons,List.length_nil,treeSize] <;> omega

def opBudget (p B : ℕ) := 20 + 6*B + 2*p

theorem resLe {p : ℕ} (hp : 0 < p) (z : ℤ) : res p z < p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _

private def OK (p B n : ℕ) (x : Clause) :=
  x.lo ≤ n ∧ x.hi ≤ n ∧ ∀ t ∈ x.ops, size (op p 0 t) ≤ opBudget p B

private theorem okCoeff {p : ℕ} (hp : 0 < p) (B q : ℕ) (z : ℤ) :
    size (op p 0 (.coeff q z)) ≤ opBudget p B := by
  simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]
  have := resLe hp z; omega

private theorem okSide {p n b B k q : ℕ} (hp : 0 < p) (hn : n ≤ b) (hb : b ≤ B)
    (hk : k ≤ B) (r : Bool) {l : List Clause} (h : ∀ x ∈ l, OK p B n x)
    (x : Clause) (hx : x ∈ (l ++ pad n b q).map (decorate k b r)) : OK p B b x := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have he : OK p B b y := by
    rcases List.mem_append.mp hy with hy|hy
    · exact ⟨(h y hy).1.trans hn,(h y hy).2.1.trans hn,(h y hy).2.2⟩
    · unfold pad at hy; split at hy
      · obtain rfl := List.mem_singleton.mp hy
        exact ⟨hn,le_rfl,fun _ ht => List.mem_singleton.mp ht ▸ okCoeff hp B 0 1⟩
      · contradiction
  refine ⟨Nat.zero_le _,le_rfl,?_⟩
  intro t ht
  have hlo := he.1; have hhi := he.2.1
  cases r <;> simp [decorate] at ht
  · rcases ht with rfl|rfl|ht
    · simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]; omega
    · simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]; omega
    · exact he.2.2 _ ht
  · rcases ht with rfl|rfl|rfl|ht
    · simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]; omega
    · simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]; omega
    · simp only [op,opBudget,size_prod,size_bit,size_tally,tally_length]; omega
    · exact he.2.2 _ ht

private theorem okLines {p B : ℕ} (hp : 0 < p) (q : ℕ) (f : Formula) (hf : f.valid)
    (k : ℕ) (hk : k + f.treeSize ≤ B) :
    ∀ x ∈ (renumber k f).clauses q, OK p B f.stageLen x := by
  induction f generalizing k with
  | leaf cs =>
    intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    intro t ht; obtain rfl := List.mem_singleton.mp ht; exact okCoeff hp _ _ _
  | prod u v hu hv =>
    simp only [treeSize] at hk
    simp only [renumber,clauses,stageLen_renumber,stageLen]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨a,b,h⟩ := hu hf.1 k (by omega) x hx
      exact ⟨by omega,by omega,h⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,b,h⟩ := hv hf.2 _ (by omega) y hy
      exact ⟨Nat.add_le_add_left a _,Nat.add_le_add_left b _,h⟩
  | sum id b u v hu hv =>
    obtain ⟨hu',hv',hb⟩ := hf
    have b' : b ≤ B := by
      have := stageLe u hu'; have := stageLe v hv'; simp only [treeSize] at hk; omega
    simp only [treeSize] at hk
    simp only [renumber,clauses,stageLen_renumber,stageLen]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact okSide hp (by omega) b' (by omega) false (hu hu' _ (by omega)) _ hx
    · exact okSide hp (by omega) b' (by omega) true (hv hv' _ (by omega)) _ hx

def lineBudget (p B : ℕ) := 4*B + 4 + (1 + 3*B * (opBudget p B+1))
def deckBudget (p B : ℕ) := 4*B + 5 + (1 + B * (4*B+3+1)) +
  (1 + 2*B * (lineBudget p B+1))

theorem sizeDeck {p B : ℕ} (hp : 0 < p) (q : ℕ) (f : Formula) (hf : f.valid)
    (hB : f.treeSize ≤ B) : size (deck p q f) ≤ deckBudget p B := by
  have h := valid_renumber 0 f hf
  have hsize : (renumber 0 f).treeSize ≤ B := by rw [treeSize_renumber]; exact hB
  have hs := (stageLe _ h).trans hsize
  have ht : size ((tiles (renumber 0 f)).map (tile 0)) ≤ 1 + B * (4*B+3+1) := by
    apply (sizeList _ (B := 4*B+3) ?_).trans
    · rw [List.length_map]; gcongr; exact (tilesLe _).trans hsize
    intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have hi : y.1 ∈ touchedIds 0 f := by
      rw [touchedIds,← tiles_fst]; exact List.mem_map_of_mem hy
    have := (touchedIds_mem_bounds hi).2
    have := (tiles_snd_le_grade h hy).trans ((gradeLe _).trans hsize)
    simp only [tile,size_prod,size_tally,tally_length]; omega
  have hl : size (((renumber 0 f).clauses q).map (line p 0)) ≤ 1 + 2*B * (lineBudget p B+1) := by
    apply (sizeList _ (B := lineBudget p B) ?_).trans
    · rw [List.length_map]; gcongr; exact (clauses_le _ _).trans (Nat.mul_le_mul_left _ hsize)
    intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lo,hi,ops⟩ := okLines hp q f hf 0 (B := B) (by omega) c hc
    have hs' := (stageLe _ hf).trans hB
    have ho : size (c.ops.map (op p 0)) ≤ 1 + 3*B * (opBudget p B+1) := by
      apply (sizeList _ (B := opBudget p B) ?_).trans
      · rw [List.length_map]; gcongr
        exact (clauses_coeffLast_length _ _ _ hc).2.trans (Nat.mul_le_mul_left _ hsize)
      intro y hy; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy; exact ops t ht
    simp only [line,lineBudget,size_prod,size_tally,tally_length]; omega
  simp only [deck,view,deckBudget,size_prod,size_tally,tally_length]; omega

variable {I : Type} {a p b : I → ℕ}
theorem domDeck (hp : Dom a p) (hb : Dom a b) : Dom a (fun i => deckBudget (p i) (b i)) := by
  have opB := ((Dom.const a 20).add ((Dom.const _ 6).mul hb)).add ((Dom.const _ 2).mul hp)
  have four := (Dom.const a 4).mul hb
  have lineB := (four.add (Dom.const _ 4)).add ((Dom.const _ 1).add
    (((Dom.const _ 3).mul hb).mul (opB.add (Dom.const _ 1))))
  exact ((four.add (Dom.const _ 5)).add ((Dom.const _ 1).add
    (hb.mul ((four.add (Dom.const _ 3)).add (Dom.const _ 1))))).add
    ((Dom.const _ 1).add (((Dom.const _ 2).mul hb).mul (lineB.add (Dom.const _ 1))))

#print axioms sizeDeck
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
