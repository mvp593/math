/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedCertificate
import AdaptiveWalshVisitRootTrajectory

/-! Genuine agenda states built by feeding each reached record bank to
its segment. The selected segment may depend on that input bank. This
construction is independent of any particular route or clock. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
noncomputable section
set_option maxHeartbeats 460000
set_option maxRecDepth 4096

variable {k σ m : ℕ}

abbrev Stream (k : ℕ) := ℕ → Record k
abbrev Bank (k m : ℕ) := Fin m → Record k
abbrev Pos (k σ : ℕ) := Fin (agenda k σ).length

def window (m : ℕ) (x : Stream k) : Bank k m := fun i => x i.val

def stretch (x : Bank k m) : Stream k := fun i => if hi : i < m then x ⟨i,hi⟩ else 0

theorem window_stretch (x : Bank k m) : window m (stretch x) = x := by
  funext i; simp [window,stretch]

def useSeg (t : WalshTrajectorySegment m) (x : Bank k m) : Bank k m :=
  walshArrayRecords t.2 x t.1

def item (j : Pos k σ) := (agenda k σ).get j

theorem belongs (j : Pos k σ) : item j ∈ agenda k σ := List.get_mem _ _

abbrev M (j : Pos k σ) := count (A k) (item j)

theorem span_eq (j : Pos k σ) : M j = span k σ :=
  (agenda_root_count_eq_extent_and_width (belongs j)).1

structure Script (k σ : ℕ) where
  seg : (j : Pos k σ) → Bank k (M j) → WalshTrajectorySegment (M j)
  valid : ∀ j x t, t < (seg j x).1 → ∀ i, ((seg j x).2 t i).Valid

namespace Script
variable (g : Script k σ)

def next (j : Pos k σ) (x : Bank k (M j)) : Bank k (M j) := useSeg (g.seg j x) x

def node (j : Pos k σ) (x : Bank k (M j)) : Node :=
  ⟨k,item j,root_dvd (belongs j),x,g.next j x⟩

def state (x : Stream k) : ℕ → Stream k
  | 0 => Pieces.zeroAfter (2^k) x
  | n+1 => if h : n < (agenda k σ).length then
      stretch (g.next ⟨n,h⟩ (window _ (state x n))) else state x n

def before (x : Stream k) (j : Pos k σ) := window (M j) (g.state x j.val)

theorem step (x : Stream k) (j : Pos k σ) :
    window (M j) (g.state x (j.val+1)) = g.next j (g.before x j) := by
  rw [state,dif_pos j.isLt,window_stretch]; rfl

theorem step_node (x : Stream k) (j : Pos k σ) :
    (⟨k,σ,g.state x,j⟩ : Occurrence).node = g.node j (g.before x j) := by
  unfold Occurrence.node node; rw [← step]; rfl

def move {m l : ℕ} (h : m = l) (t : WalshTrajectorySegment m) : WalshTrajectorySegment l :=
  h ▸ t

theorem move_valid {m l : ℕ} (h : m = l) (t : WalshTrajectorySegment m)
    (hv : ∀ n, n < t.1 → ∀ i, (t.2 n i).Valid) :
    ∀ n, n < (move h t).1 → ∀ i, ((move h t).2 n i).Valid := by subst l; exact hv

theorem move_next {m l : ℕ} (h : m = l) (t : WalshTrajectorySegment m)
    (x y : Stream k) (he : window m y = useSeg t (window m x)) :
    window l y = useSeg (move h t) (window l x) := by subst l; exact he

def history (x : Stream k) : AgendaTrajectoryData (k := k) (σ := σ) where
  state := g.state x
  x := x
  seg j := move (span_eq j) (g.seg j (g.before x j))
  seg_valid j := move_valid _ _ (g.valid _ _)
  seg_records j r := congrFun (move_next (span_eq j) (g.seg j (g.before x j))
    (g.state x j.val) (g.state x (j.val+1)) (g.step x j)) r
  hstart _ := rfl

/-- Per-reached-node boundary for propagation. `pass` is checked on the
same record-valued response; `act` only concerns the exact linear map.
The `w B d` triple may vary by position and even by actual operand. -/
structure Works (ok : Node → Prop) : Prop where
  pass : ∀ j x, ‖recordArray x‖ ≤ (2:ℝ)^(14*k) → ok (g.node j x)
  cert : ∀ j x, ‖recordArray x‖ ≤ (2:ℝ)^(14*k) →
    ∃ w B d, Budget k w B d ∧ Certified (g.seg j x) w B d
  act : ∀ j x, ‖recordArray x‖ ≤ (2:ℝ)^(14*k) →
    ∀ (z : EuclideanSpace ℂ (Fin (M j))) (y : ℕ → ℂ), (∀ i, y i.val = z i) →
      ∀ i, op (g.seg j x) z i = FlatWalshNode.idealRow (A k) (item j) y i.val

#print axioms step_node
#print axioms history
end Script
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
