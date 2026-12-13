/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitActionRec
import AdaptiveWalshVisitRootABI
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeIdeal

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical FlatWalshNode
noncomputable section
set_option maxHeartbeats 380000
variable {k σ : ℕ} (f : BranchRule)

/-- Execute the reached bank at each agenda position. Outside its active
window the stream is zero, including on output of a scratch-bank branch. -/
def state (σ : ℕ) (x : ℕ → Record k) : ℕ → ℕ → Record k
  | 0 => Pieces.zeroAfter (2^k) x
  | n+1 => if h : n < (agenda k σ).length then
      let s := (agenda k σ).get ⟨n,h⟩
      let y := f.compute k s (root_dvd (List.get_mem _ _)) (fun i => state σ x n i.val)
      fun j => if hj : j < count (A k) s then y ⟨j,hj⟩ else 0
    else state σ x n

variable (x : ℕ → Record k)

theorem realized (j : Fin (agenda k σ).length) :
    f.Realized (⟨k,σ,state f σ x,j⟩ : Occurrence).node := by
  unfold BranchRule.Realized Occurrence.node
  funext i
  change state f σ x (j.val+1) i.val = _
  rw [state.eq_2,dite_eq_left j.isLt]
  dsimp only
  split
  · rfl
  · exact False.elim (by rename_i h; exact h i.isLt)

/-- A norm allowance per agenda piece; even the coarse schedule bound
`2^k` leaves another bit per address bit before the grouped target. -/
def allowance (k : ℕ) := 1 / (2:ℝ)^(52*k)

def Accurate (n : Node) := ‖recordArray n.y - nodeIsometry (A n.k) n.s (recordArray n.x)‖ ≤ allowance n.k

def Covers (ok : Node → Prop) (k σ : ℕ) := ∀ s ∈ agenda k σ,
  ∀ (hd : W k ^ s.level ∣ s.pref) (z : Fin (count (A k) s) → Record k),
  ‖recordArray z‖ ≤ (2:ℝ)^(14*k) →
  let n : Node := ⟨k,s,hd,z,f.compute k s hd z⟩
  ok n ∧ Accurate n

variable {f x} {ok : Node → Prop}

theorem Covers.pass (h : Covers f ok k σ) (n : Node) (hk : n.k = k)
    (hs : n.s ∈ agenda k σ) (hr : f.Realized n) (hn : ‖recordArray n.x‖ ≤ (2:ℝ)^(14*k)) :
    ok n ∧ Accurate n := by
  obtain ⟨k',s,hd,z,y⟩ := n
  change k' = k at hk
  subst k'
  change y = f.compute k s hd z at hr
  subst y
  exact h s hs hd z hn

theorem Covers.reached (h : Covers f ok k σ) (j : Fin (agenda k σ).length)
    (hn : ‖recordArray (fun i : Fin (span k σ) => state f σ x j.val i.val)‖ ≤ (2:ℝ)^(14*k)) :
    let n := (⟨k,σ,state f σ x,j⟩ : Occurrence).node
    ok n ∧ Accurate n := by
  let o : Occurrence := ⟨k,σ,state f σ x,j⟩
  rw [← o.count_eq] at hn
  exact h.pass o.node rfl o.mem (realized f x j) hn

theorem Accurate.bounds {n : Node} (h : Accurate n) (y : ℕ → ℂ) :
    ‖recordArray n.y‖ ≤ ‖recordArray n.x‖ + allowance n.k ∧
    ‖recordArray n.y - WithLp.toLp 2 (fun i => idealRow (A n.k) n.s y i.val)‖ ≤
      ‖recordArray n.x - WithLp.toLp 2 (fun i => y i.val)‖ + allowance n.k := by
  let u := nodeIsometry (A n.k) n.s
  constructor
  · rw [add_comm,← u.norm_map (recordArray n.x)]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h le_rfl)
  · rw [idealRow_isometry,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u (recordArray n.x)) _).trans (add_le_add h ?_)
    rw [← map_sub,LinearIsometryEquiv.norm_map]

#print axioms Covers.reached
#print axioms Accurate.bounds
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
