/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedPrepare

/-! The real postpass from the two returned arrays and saved compact
wire to the two components of both solved Hermite lists, for every site. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

abbrev Post := (Marks × Marks) × Wire
abbrev Inputs := Rulers × Marks × Marks

def toSign (q : Inputs) := (q.1.2.2,q)
def toColumn (r : Rulers) (x : Marks) := (r.1.1.1,r.1.2.2.1,toGather r x)
def toBatch (q : List Word × Inputs) :=
  let r := q.2.1
  ((r.1.1.1,r.1.2.1),q.1,toColumn r q.2.2.1,toColumn r q.2.2.2)

theorem toSign_easy : Easy toSign := by unfold toSign; fun_prop
theorem toBatch_easy : Easy toBatch := by unfold toBatch toColumn toGather; fun_prop

variable {p : Parent}

abbrev post (u v : p.Bank) : Post := ((p.words u,p.words v),wire p)
abbrev inputs (u v : p.Bank) : Inputs := (rulers p,p.words u,p.words v)
abbrev prepared (u v : p.Bank) := batchInput (nodeSigns p) u v
abbrev result (part : Bool) (u v : p.Bank) := replies part (nodeSigns p) u v
abbrev results (u v : p.Bank) := (result true u v,result false u v)

def charge (z : Price) (u v : p.Bank) := peakPay z (requests (nodeSigns p) u v)

structure ActiveRate where
  a : ℕ
  d : ℕ
  b : ℕ

def ActiveRate.budget (z : ActiveRate) (p : Parent) := activePrice z.a z.d z.b p

variable {I : Type} {cut : ℕ} (m : Minted cut) (P : I → Parent)
    (hP : ∀ i, WireReady cut (P i)) (u v : (i : I) → (P i).Bank)

include m hP in
theorem post_setup : ∃ z : ActiveRate,
    let cost i := z.budget (P i)+(P i).volume
    BoundedTask cost cost (fun i => send (post (u i) (v i))) (fun i => send (prepared (u i) (v i))) := by
  obtain ⟨C,d,K,signs⟩ := signs_task
  refine ⟨⟨C,d,K⟩,?_⟩
  intro cost
  have swap := (BoundedTask.of_time (Easy.exchange (X := Marks × Marks) (Y := Wire))).on
    (fun i => post (u i) (v i))
  have ctl := m.apply P hP (fun i => ((P i).words (u i),(P i).words (v i))) (fun i => by
    have a := (P i).words_le (u i)
    have b := (P i).words_le (v i)
    have c := (vol_dims (P i)).2.1
    simp only [size_prod]; omega) toSign toSign_easy
  have mid := (signs.on P).left (fun i => send (inputs (u i) (v i)))
  have last := (BoundedTask.of_time toBatch_easy).on
    (fun i => (signList (nodeSigns (P i)),inputs (u i) (v i)))
  refine (((swap.compose ctl).compose mid).compose last).bound 72 125 ?_ ?_
  all_goals
    intro i
    have hp : size (post (u i) (v i)) ≤ 5*(P i).volume := by
      have h := pair_size m P hP u v i
      simp only [post,pair,size_prod] at *; omega
    have hx : size (inputs (u i) (v i)) ≤ 54*(P i).volume := by
      have h := (m.sizes _ (hP i)).2
      have a := (P i).words_le (u i)
      have b := (P i).words_le (v i)
      have c := (vol_dims (P i)).2.1
      have e : size (inputs (u i) (v i)) = size (rulers (P i))+
          (size ((P i).words (u i))+size ((P i).words (v i))+1)+1 := by simp only [inputs,size_prod]
      omega
    have hy : size (signList (nodeSigns (P i)),inputs (u i) (v i)) ≤ 60*(P i).volume := by
      have h := sign_size (nodeSigns (P i))
      have c := (vol_dims (P i)).2.1
      have e : size (signList (nodeSigns (P i)),inputs (u i) (v i)) =
          size (signList (nodeSigns (P i)))+size (inputs (u i) (v i))+1 := size_prod _
      omega
    have hc : (P i).volume ≤ cost i := Nat.le_add_left ..
  · change size (post (u i) (v i)) + (P i).volume + cost i +
      size (signList (nodeSigns (P i)),inputs (u i) (v i))+1 ≤ _; omega
  · change max (max (max (size (post (u i) (v i))+size (post (u i) (v i))) (P i).volume)
      (cost i + size (inputs (u i) (v i)))) (size (signList (nodeSigns (P i)),inputs (u i) (v i))+
      size (signList (nodeSigns (P i)),inputs (u i) (v i)))+1 ≤ _; omega

structure SolveRate where
  active : ActiveRate
  real : Price
  imag : Price

def costs (z : SolveRate) (u v : p.Bank) :=
  let both := charge z.real u v + charge z.imag u v
  let live := z.active.budget p + size (results u v)
  (routePrice p+live+sites p*both, p.volume+live+both)

include m hP in
theorem extract : ∃ z : SolveRate,
    BoundedTask (fun i => (costs z (u i) (v i)).1) (fun i => (costs z (u i) (v i)).2)
      (fun i => send (post (u i) (v i))) (fun i => send (results (u i) (v i))) := by
  obtain ⟨A,setup⟩ := post_setup m P hP u v
  obtain ⟨R,r⟩ := batch_task P (fun i => nodeSigns (P i)) u v true
  obtain ⟨J,j⟩ := batch_task P (fun i => nodeSigns (P i)) u v false
  refine ⟨⟨A,R,J⟩,?_⟩
  have dup := BoundedTask.of_time (Task.copy (fun i => send (prepared (u i) (v i))))
  have a := r.left (fun i => send (prepared (u i) (v i)))
  have b := j.right (fun i => send (result true (u i) (v i)))
  refine (((setup.compose dup).compose a).compose b).bound 90 160 ?_ ?_
  all_goals
    intro i
    let ar := A.budget (P i)
    let sz := size (prepared (u i) (v i))
    let sr := size (result true (u i) (v i))
    let sj := size (result false (u i) (v i))
    let pr := charge R (u i) (v i)
    let pj := charge J (u i) (v i)
    have hs : sz ≤ 72*(P i).volume := batch_input_size _ _ _
    have hp := (seed_controls (P i)).2.2.2
  · change ar+(P i).volume + sz + (routePrice (P i)+sr+sites (P i)*pr) +
      (sr + (routePrice (P i)+sj+sites (P i)*pj))+1 ≤
      90*(routePrice (P i)+(ar+(sr+sj+1))+sites (P i)*(pr+pj)+1)
    rw [Nat.mul_add (sites (P i)) pr pj]; omega
  · change max (max (max (ar+(P i).volume) (sz+sz))
      ((P i).volume+sr+pr+sz)) ((P i).volume+sj+pj+sr)+1 ≤
      160*((P i).volume+(ar+(sr+sj+1))+(pr+pj)+1)
    omega

#print axioms post_setup
#print axioms extract
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
