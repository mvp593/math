/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentSweep

/-! Initialize a moment accumulator directly from the live shape counters.
A zero slice does not require a source row, which matters on the transpose
side when the check count is zero. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code hiding volume
open OAI.Computability.IntegerMultiplication.Bits (Word phrase size_word)
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open Matrix
open private markSlice exactTerm marked_size from AdaptiveWalshMomentFold
open private momentRow packedBank shTime shRoom shState shLocal shVol shScale shR shS from AdaptiveWalshMomentSweep
open private volume ticks room from AdaptiveWalshMomentFold
open private constantCells from AdaptiveWalshMomentScan

private def seedWord (w : Tally) : Word := fill false w
private def seedPair (w : Tally) : Dusk.Pair := (seedWord w,seedWord w)

def walshZeroSlice (p : Tally × Tally) : WalshMomentSlice :=
  fill (seedPair p.2) p.1

private theorem seedWord_eq (w : ℕ) : seedWord (tally w) = phrase w 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e : seedWord (tally (w+1)) = false :: seedWord (tally w) := by
      simp only [seedWord,fill_eq,tally_length,List.replicate_succ]
    rw [e,ih]
    rfl

theorem walshZeroSlice_eq (k m : ℕ) :
    walshZeroSlice (tally m,tally (FixedPoint.componentBits k+1)) =
      markSlice (fun _ : Fin m => (0 : FixedPoint.Record k)) := by
  rw [walshZeroSlice,fill_eq,tally_length,markSlice,List.ofFn_const]
  congr 1
  simp only [seedPair,seedWord_eq,Dusk.mark,Dusk.trip]
  simp

/-- Generate the zero slice in work and workspace linear in its encoded
volume. The input contains only unary extent and component width. -/
theorem walshZeroSlice_bounded :
    let V (p : Tally × Tally) := (p.1.length+1)*(p.2.length+1)
    BoundedTask (fun p => 12*V p) (fun p => 12*V p)
      (send : Tally × Tally → Tree) (fun p => send (walshZeroSlice p)) := by
  intro V
  have word : Easy seedWord := easy_fill false Easy.identity
  have prep : Easy (fun p : Tally × Tally => (p.1,seedPair p.2)) :=
    Easy.fst.pair (Easy.snd.compose (word.pair word))
  have run := (Task.compose prep (generate.on (fun p : Tally × Tally => (p.1,seedPair p.2))))
  refine ((BoundedTask.of_time run).mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by rw [walshZeroSlice,fill_eq])
  all_goals
    intro p
    have hp : size (seedPair p.2) = 4*p.2.length+3 := by
      rw [size_prod (seedPair p.2)]
      change size (seedWord p.2) + size (seedWord p.2) + 1 = _
      simp only [seedWord,size_word,fill_eq,List.length_replicate]
      omega
    have src : size p = 2*p.1.length + 2*p.2.length + 3 := by
      rw [size_prod p, size_tally,size_tally]; omega
    have ts : (send p).count = size p := rfl
    simp only [ts,src,hp,V]
    ring_nf
    omega

/-- Generate the seed beside a live bank and carry the other header data
through unchanged. The record bank is not read to determine the word width. -/
theorem walshMomentSeed_bounded {I Header : Type} [Codec Header]
    (k m : I → ℕ) (header : I → Header) (bank : I → List WalshMomentSlice) :
    let p (i : I) := (tally (m i),tally (FixedPoint.componentBits (k i)+1))
    let V (i : I) := 12*( (m i+1)*(FixedPoint.componentBits (k i)+2) )
    let a (i : I) := markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))
    BoundedTask (fun i => V i + size (a i,(header i,bank i)))
      (fun i => max (V i+size (header i,bank i)) (2*size (a i,(header i,bank i))))
      (fun i => send (p i,(header i,bank i)))
      (fun i => send (header i,(bank i,a i))) := by
  intro p V a
  have gen := (walshZeroSlice_bounded.on p).left (fun i => send (header i,bank i))
  have rearrange : Easy (fun p : WalshMomentSlice × (Header × List WalshMomentSlice) =>
    (p.2.1,(p.2.2,p.1))) := by fun_prop
  have ready : BoundedTask V (fun i => V i+size (header i,bank i))
      (fun i => send (p i,(header i,bank i))) (fun i => send (a i,(header i,bank i))) := by
    refine gen.conform ?_ ?_ (fun _ => rfl) ?_
    · intro i; simp only [p,V,tally_length]
    · intro i; simp only [p,V,tally_length]; rfl
    · intro i; rw [walshZeroSlice_eq]; rfl
  exact (ready.compose (BoundedTask.of_time (rearrange.on (fun i => (a i,(header i,bank i)))))).conform
    (fun _ => rfl) (fun i => by rw [Nat.two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

private theorem gridZero_value (k : ℕ) : FixedPoint.value k (0 : FixedPoint.Record k) = 0 := by
  unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
  simp

/-- Each emitted row approximates the corresponding matrix product on the
actual source values. This applies both to forward moments and to the
transposed lift with the same per-visit rounding charge. -/
theorem walshZeroMomentRow_accuracy {k m r : ℕ}
    (q : Fin r → HermiteFraction) (x : Fin r → Fin m → FixedPoint.Record k)
    (valid : ∀ j, hermiteFractionValid (q j))
    (budget : ∀ c, (∑ j, ‖((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j c)‖) +
      r * (1 / (2 : ℝ)^(70*k)) ≤ (2 : ℝ)^(24*k)) (c : Fin m) :
    ‖FixedPoint.value k (momentRow q x (fun _ => 0) c) -
      ∑ j, ((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j c)‖ ≤
        r * (1 / (2 : ℝ)^(70*k)) := by
  let rows := List.ofFn (fun j => (q j,x j))
  let a : Fin m → FixedPoint.Record k := fun _ => 0
  have hv : ∀ t ∈ rows, hermiteFractionValid t.1 := by
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact valid j
  have guard : WalshMomentHeadroom rows a := by
    apply walshMomentHeadroom_of_budget rows a hv
    intro j
    simp only [rows,a,gridZero_value,norm_zero,zero_add,List.map_ofFn,Function.comp_apply,
      exactTerm,List.sum_ofFn,List.length_ofFn]
    exact budget j
  have h := walshMomentTrajectory_accuracy rows a guard c
  simpa only [momentRow,rows,a,gridZero_value,zero_add,List.map_ofFn,Function.comp_apply,
    exactTerm,List.sum_ofFn,List.length_ofFn] using h

/-- Specialize the zero-seeded row bound to the width-generated forward
moment matrix, with the same shift ordinal as the solver's Vandermonde
nodes. -/
theorem walshForwardMomentRow_accuracy {k m : ℕ}
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c, (∑ j, ‖((j.val : ℂ)^l.val) * FixedPoint.value k (x j c)‖) +
      walshShiftCount k * (1 / (2 : ℝ)^(70*k)) ≤ (2 : ℝ)^(24*k)) (c : Fin m) :
    let q (j : Fin (walshShiftCount k)) := walshMomentWeight (tally l.val,walshPackedRowTag k j)
    ‖FixedPoint.value k (momentRow q x (fun _ => 0) c) -
      ∑ j, (j.val : ℂ)^l.val * FixedPoint.value k (x j c)‖ ≤
        walshShiftCount k * (1 / (2 : ℝ)^(70*k)) := by
  intro q
  have value (j : Fin (walshShiftCount k)) : ((hermiteFractionValue (q j) : ℝ) : ℂ) = (j.val : ℂ)^l.val := by
    dsimp only [q]
    rw [(walshMomentWeight_spec _ _).2, walshPackedRowTag_value, tally_length]
    push_cast
    rfl
  have h := walshZeroMomentRow_accuracy q x (fun j => (walshMomentWeight_spec _ _).1)
    (fun c => by simp only [value]; exact budget c) c
  simpa only [value] using h

/-- Resource ledger for a zero-seeded sweep. The coefficient setup and
scan have separate costs; parking the source is charged only to cells
until the seed and bank are rearranged. -/
def walshSeededSweepBudget (k m b r n setup qSize bankSize : ℕ) : ℕ × ℕ :=
  let g : SweepShape := (k,m,b,r,n)
  let seed := m*(384*k+24)+1
  let V := 12*((m+1)*(FixedPoint.componentBits k+2))
  let paired := seed + (2*k+1+bankSize+1) + 1
  (V + paired + (setup + ((shTime g+1)*n + 2*qSize + 4*shState g)),
    max (max (V+(2*k+1+bankSize+1)) (2*paired))
      (max (setup+(bankSize+seed+1)) (shRoom g+2*qSize+4*shState g)))

/-- The encoded source bank has a size determined by its dimensions, not
by the values in its records. -/
theorem walshMomentPackedBank_size {k m r : ℕ} (x : Fin r → Fin m → FixedPoint.Record k) :
    size (packedBank x) = r*(m*(384*k+24)+2)+1 := by
  unfold packedBank
  rw [constantCells _ (m*(384*k+24)+1),List.length_ofFn]
  intro y hy
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact marked_size ⟨x j,rfl⟩

/-- Per-record charge sufficient for both resources of the seeded sweep.
Only the single extent factor depends on the number of physical records. -/
def walshSeededSweepRate (k b r n setup qSize : ℕ) : ℕ :=
  let v := 768*k+2*b+52
  let state := (r+n+5)*v
  let localV := (r+2)*v
  let bank := r*(384*k+26)+1
  let seed := 384*k+25
  let prep := 12*(FixedPoint.componentBits k+2)
  let header := 2*k+2
  let paired := seed+header+bank+1
  prep + 2*paired + setup +
    (4*state+4*localV+((16384*b+12)*v+1)*r+1)*n +
    16400*v + 8*state + 4*localV + 2*qSize + bank + seed + 1

set_option maxHeartbeats 600000 in
theorem walshSeededSweepBudget_le (k m b r n setup qSize bank : ℕ)
    (bankCap : bank ≤ r*(m*(384*k+24)+2)+1) :
    let B := walshSeededSweepBudget k m b r n setup qSize bank
    let cap := (m+1)*walshSeededSweepRate k b r n setup qSize
    B.1 ≤ cap ∧ B.2 ≤ cap := by
  intro B cap
  let M := m+1
  let v := 768*k+2*b+52
  let st := (r+n+5)*v
  let loc := (r+2)*v
  let R := r*(384*k+26)+1
  let A := 384*k+25
  let P := 12*(FixedPoint.componentBits k+2)
  let H := 2*k+2
  let F := A+H+R+1
  let G := 4*st+4*loc+((16384*b+12)*v+1)*r+1
  have fund (z : ℕ) : z ≤ M*z := by exact Nat.le_mul_of_pos_left _ (by dsimp [M]; omega)
  have linear (x c : ℕ) : m*x+c ≤ M*(x+c) := by
    dsimp only [M]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  have bank' : bank ≤ M*R := by
    refine bankCap.trans ?_
    have h := Nat.mul_le_mul_left r (linear (384*k+24) 2)
    rw [← Nat.mul_assoc, Nat.mul_comm r M, Nat.mul_assoc] at h
    have h' : r*(m*(384*k+24)+2) ≤ M*(r*(384*k+26)) := h
    exact (Nat.add_le_add h' (fund 1)).trans_eq (by dsimp only [R]; exact (Nat.mul_add _ _ _).symm)
  have seed : m*(384*k+24)+1 ≤ M*A := (linear _ _).trans (Nat.mul_le_mul_left _ (by dsimp [A]; omega))
  have pairCap : (m*(384*k+24)+1)+(2*k+1+bank+1)+1 ≤ M*F := by
    calc
      _ = (m*(384*k+24)+1)+H+bank+1 := by dsimp only [H]; omega
      _ ≤ M*A+M*H+M*R+M*1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add seed (fund H)) bank') (fund 1)
      _ = _ := by simp only [F,Nat.mul_add]
  have ht : shTime (k,m,b,r,n)+1 ≤ M*G := by
    simp only [shTime,shState,shLocal,shR,shS,shVol,shScale,ticks,volume]
    change 4*((r+n+5)*(M*v))+4*((r+2)*(M*v))+((16384*b+12)*(M*v)+1)*r+1 ≤ M*G
    have f := fund 1
    have h := Nat.mul_le_mul_right r (Nat.add_le_add_left f ((16384*b+12)*(M*v)))
    dsimp only [G,st,loc]
    simp only [Nat.mul_add]
    calc
      _ ≤ 4*((r+n+5)*(M*v))+4*((r+2)*(M*v))+((16384*b+12)*(M*v)+M*1)*r+M*1 := by omega
      _ = _ := by ring
  have ht' := Nat.mul_le_mul_right n ht
  rw [Nat.mul_assoc] at ht'
  have hs : shState (k,m,b,r,n) = M*st := by
    change (r+n+5)*(M*v) = M*((r+n+5)*v)
    ac_rfl
  have hr : shRoom (k,m,b,r,n) = M*(4*st+4*loc+16400*v) := by
    change 4*((r+n+5)*(M*v))+4*((r+2)*(M*v))+16400*(M*v) = _
    dsimp only [st,loc]; ring
  have hp : 12*((m+1)*(FixedPoint.componentBits k+2)) = M*P := by
    change 12*(M*(FixedPoint.componentBits k+2)) = _
    dsimp only [P]; ac_rfl
  have h2 := Nat.mul_le_mul_left 2 pairCap
  rw [← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_assoc,
    show M*(2*F) = 2*(M*F) by ac_rfl] at h2
  have hH := fund H; have hsetup := fund setup; have hq := fund (2*qSize); have h1 := fund 1
  dsimp only [B,walshSeededSweepBudget]
  rw [hp,hr,hs]
  have goalCap : cap = M*P+2*(M*F)+M*setup+M*(G*n)+M*(16400*v)+
      8*(M*st)+4*(M*loc)+M*(2*qSize)+M*R+M*A+M := by
    dsimp only [cap,walshSeededSweepRate,P,F,A,H,R,G,st,loc,v,M]; ring
  rw [goalCap, show M*(4*st+4*loc+16400*v) = 4*(M*st)+4*(M*loc)+M*(16400*v) by ring]
  simp only [max_le_iff]
  have headBank : 2*k+1+bank+1 ≤ M*H+M*R := by
    calc
      _ = H+bank := by dsimp only [H]; omega
      _ ≤ _ := Nat.add_le_add hH bank'
  have hb : 2*k+1+bank+1 ≤ M*F := by
    refine headBank.trans ?_
    dsimp only [F]; simp only [Nat.mul_add]; omega
  have hf' : M*F ≤ 2*(M*F) := by omega
  exact ⟨by omega, ⟨⟨by omega,by omega⟩, ⟨by omega,by omega⟩⟩⟩

set_option maxHeartbeats 600000 in
/-- The forward tape sweep takes only the live source slices and shape
counters: neither coefficient rows nor an accumulator is supplied. -/
theorem walshForwardMoments_zero_bounded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let a (i : I) : Fin (m i) → FixedPoint.Record (k i) := fun _ => 0
      let B (i : I) := walshSeededSweepBudget (k i) (m i) (D*(walshWireScale (k i)+1)^e)
        (walshShiftCount (k i)) (walshRepairChecks (k i)) (C*(walshWireScale (k i)+1)^d)
        (size (walshGeneratedMomentWeights (k i))) (size (packedBank (x i)))
      BoundedTask (fun i => (B i).1) (fun i => (B i).2)
        (fun i => send ((tally (m i),tally (FixedPoint.componentBits (k i)+1)),(tally (k i),packedBank (x i))))
        (fun i => send (List.ofFn fun l : Fin (walshRepairChecks (k i)) => markSlice (momentRow
          (fun j => walshMomentWeight (tally l.val,walshPackedRowTag (k i) j)) (x i) (a i)))) := by
  let a (i : I) : Fin (m i) → FixedPoint.Record (k i) := fun _ => 0
  obtain ⟨C,d,D,e,run⟩ := walshGeneratedMomentSweep_bounded k m x a
  refine ⟨C,d,D,e,((walshMomentSeed_bounded k m (tally ∘ k) (fun i => packedBank (x i))).compose run).conform
    ?_ ?_ (fun _ => rfl) (fun _ => rfl)⟩
  all_goals
    intro i
    have seed : size (markSlice (a i)) = m i*(384*k i+24)+1 :=
      (by exact marked_size ⟨a i,rfl⟩)
    have zero := seed
    dsimp only [a] at zero
    simp only [walshSeededSweepBudget,size_prod,Function.comp_apply,size_tally,tally_length,seed,zero]

/-- The lift has the same width-driven initialization. It is also defined
for the empty input check bank, in which case all output slices are zero. -/
theorem walshLiftMoments_zero_bounded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshRepairChecks (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    let a (i : I) : Fin (m i) → FixedPoint.Record (k i) := fun _ => 0
    ∃ T S : I → ℕ, BoundedTask T S
      (fun i => send ((tally (m i),tally (FixedPoint.componentBits (k i)+1)),(tally (k i),packedBank (x i))))
      (fun i => send (List.ofFn fun l : Fin (walshShiftCount (k i)) => markSlice (momentRow
        (fun j => walshMomentWeight (tally j.val,walshPackedRowTag (k i) l)) (x i) (a i)))) := by
  intro a
  obtain ⟨C,d,D,e,run⟩ := walshGeneratedLiftSweep_bounded k m x a
  exact ⟨_,_,(walshMomentSeed_bounded k m (tally ∘ k) (fun i => packedBank (x i))).compose run⟩

end AdaptiveTape

#print axioms AdaptiveTape.walshForwardMoments_zero_bounded
#print axioms AdaptiveTape.walshLiftMoments_zero_bounded
#print axioms AdaptiveTape.walshForwardMomentRow_accuracy
#print axioms AdaptiveTape.walshZeroMomentRow_accuracy
#print axioms AdaptiveTape.walshMomentSeed_bounded
#print axioms AdaptiveTape.walshZeroSlice_bounded
#print axioms AdaptiveTape.walshZeroSlice_eq
#print axioms AdaptiveTape.walshSeededSweepBudget_le
#print axioms AdaptiveTape.walshMomentPackedBank_size
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
