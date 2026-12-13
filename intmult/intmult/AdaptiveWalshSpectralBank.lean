/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralAddress
import ScalingRunWords
import ChartBatch

/-! Generate one sign per active frequency, in ordinal order. Spectators do
not enter the sign computation and can be copied after the active scan. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.KernelPass
open scoped BigOperators

abbrev WalshSpectralBankIndex := {m : ℕ // 0 < m} × ℕ × ℕ × Unit

def walshSpectralBankArity (i : WalshSpectralBankIndex) : ℕ := BinaryQuery.Arity i.1.val i.2.1

def walshSpectralBankBits (i : WalshSpectralBankIndex) : ℕ := walshSpectralBankArity i * (2*i.2.2.1)

def walshSpectralBankHeader (i : WalshSpectralBankIndex) :=
  (tally (walshSpectralBankBits i), ((tally (walshSpectralBankArity i), tally (2*i.2.2.1)),
    (tally (i.1.val+i.2.1),tally i.1.val)))

def walshSpectralOrdinal (i : WalshSpectralBankIndex) (n : ℕ) : Addr (walshSpectralBankArity i) i.2.2.1 :=
  fun c j => KernelScaleLayout.address (walshSpectralBankArity i-1) i.2.2.1 n c
    (Fin.cast (by have := i.1.property; dsimp [walshSpectralBankArity,BinaryQuery.Arity]; omega) j)

def walshSpectralOrdinalWord (i : WalshSpectralBankIndex) (n : ℕ) : Word :=
  List.ofFn fun j : Fin i.1.val => (∑ c, BinaryQuery.test _ _ (walshSpectralOrdinal i n c) j) == 1

def walshSpectralActiveBank (i : WalshSpectralBankIndex) : List Word :=
  (List.range (2^walshSpectralBankBits i)).map (walshSpectralOrdinalWord i)

private theorem activeRowSize {X : Type} [Codec X] (xs : List X) (B : ℕ)
    (H : ∀ x ∈ xs, size x ≤ B) : size xs ≤ xs.length * (B+1)+1 := by
  induction xs with
  | nil => simp [size_nil]
  | cons x xs ih =>
    rw [size_cons,List.length_cons,Nat.succ_mul]
    have hx := H x (by simp)
    have ht := ih (fun y hy => H y (by simp [hy]))
    omega

private abbrev SpectralBankHeader := Tally × ((Tally × Tally) × (Tally × Tally))

private def activeRow (p : SpectralBankHeader × Word) := ((p.1.2.1,p.2.reverse),p.1.2.2)

private theorem activeRow_easy : Easy activeRow := by unfold activeRow; fun_prop

set_option maxHeartbeats 1000000 in
/-- The active table is generated, not supplied on the tape. The bound is
linear in the number of active addresses, with one flat-address charge per
address. -/
theorem walshSpectralActiveBank_bounded :
    ∃ C d K : ℕ,
      let B (i : WalshSpectralBankIndex) :=
        2^walshSpectralBankBits i * (walshSpectralFlatBudget C d (walshSpectralBankArity i)
          (2*i.2.2.1) + K*(size (walshSpectralBankHeader i)+1))
      BoundedTask B B (fun i => send (walshSpectralBankHeader i))
        (fun i => send (walshSpectralActiveBank i)) := by
  obtain ⟨C,d,scan⟩ := walshSpectralFlatWord_bounded
  let hd := walshSpectralBankHeader
  let bits := walshSpectralBankBits
  let n (i : WalshSpectralBankIndex) := 2^bits i
  let fee (i : WalshSpectralBankIndex) := walshSpectralFlatBudget C d (walshSpectralBankArity i) (2*i.2.2.1)
  let rows (i : WalshSpectralBankIndex) := (List.range (n i)).map fun j => (i,j)
  let R (p : WalshSpectralBankIndex × ℕ) := (hd p.1,phrase (bits p.1) p.2)
  let F (p : WalshSpectralBankIndex × ℕ) := walshSpectralOrdinalWord p.1 p.2
  let time (p : WalshSpectralBankIndex × ℕ) := size (R p) + fee p.1
  let room (p : WalshSpectralBankIndex × ℕ) := max (2*size (R p)) (fee p.1)
  have get (i : WalshSpectralBankIndex) (j : Fin (rows i).length) : (rows i)[j.val] = (i,j.val) := by
    simp [rows]
  let ix (p : (i : WalshSpectralBankIndex) × Fin (rows i).length) :
      (m : {m : ℕ // 0 < m}) × (u h : ℕ) × Fin (2 ^ (BinaryQuery.Arity m.val u * (2*h))) :=
    ⟨p.1.1,p.1.2.1,p.1.2.2.1,⟨p.2.val,by simpa [rows,n,bits,walshSpectralBankBits,walshSpectralBankArity] using p.2.isLt⟩⟩
  have step : BoundedTask (fun p : (i : WalshSpectralBankIndex) × Fin (rows i).length => time (rows p.1)[p.2.val])
      (fun p => room (rows p.1)[p.2.val]) (fun p => send (R (rows p.1)[p.2.val]))
      (fun p => send (F (rows p.1)[p.2.val])) := by
    have prep := (BoundedTask.of_time activeRow_easy).on (fun p : (i : WalshSpectralBankIndex) × Fin (rows i).length => R (p.1,p.2.val))
    exact (prep.compose (scan.on ix)).conform
      (fun p => by rw [get]; rfl)
      (fun p => by rw [get]; exact congrArg (fun x => max x (fee p.1)) (Nat.two_mul _).symm)
      (fun p => by rw [get])
      (fun p => by rw [get]; rfl)
  have rowSize (i : WalshSpectralBankIndex) (j : ℕ) : size (R (i,j)) ≤ 2*size (hd i)+1 := by
    change size (hd i,phrase (bits i) j) ≤ _
    rw [size_prod]
    have h : size (phrase (bits i) j) = size (hd i).1 := by rw [size_word,size_tally,phrase_length]; simp [hd,bits,walshSpectralBankHeader]
    change size (hd i) + size (phrase (bits i) j) + 1 ≤ _
    rw [h]
    have hs : size (hd i).1 ≤ size (hd i) := by rw [size_prod (hd i)]; omega
    omega
  let W (i : WalshSpectralBankIndex) := fee i+5*(size (hd i)+1)
  have fits (i : WalshSpectralBankIndex) (p : WalshSpectralBankIndex × ℕ) (hp : p ∈ rows i) : room p ≤ W i := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    have h := rowSize i j
    dsimp only [room,W]
    rw [max_le_iff]
    omega
  have loop := boundedRowMapEncoded rows R F time room W step fits
  -- Generate the little-endian ordinals and duplicate just the compact
  -- per-address header; the individual command reverses its own ordinal.
  have make := BoundedTask.of_time (rowInputs_task (Prod.fst : SpectralBankHeader → Tally) Easy.fst
    (fun p => by rw [size_prod]; omega) ([],(([],[]),([],[]))))
  have inp (i : WalshSpectralBankIndex) : rowInputs Prod.fst (hd i) = (rows i).map R := by
    simp [rowInputs,scalingRunWords,rows,R,hd,n,bits,walshSpectralBankHeader,List.map_map,Function.comp_def]
  have out (i : WalshSpectralBankIndex) : (rows i).map F = walshSpectralActiveBank i := by
    simp [rows,F,walshSpectralActiveBank,n,bits,List.map_map,Function.comp_def]
  have run := (make.on hd).compose (loop.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (inp i).symm) (fun i => congrArg send (out i)))
  have ins (i : WalshSpectralBankIndex) : size ((rows i).map R) ≤ n i*(2*size (hd i)+2)+1 := by
    have q := activeRowSize ((rows i).map R) (2*size (hd i)+1) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact rowSize i j)
    simpa [rows] using q
  have outs (i : WalshSpectralBankIndex) : size ((rows i).map F) ≤ n i*(2*size (hd i)+2)+1 := by
    have hm : 2*i.1.val+1 ≤ size (hd i) := by
      change 2*i.1.val+1 ≤ size (tally (bits i), ((tally (walshSpectralBankArity i), tally (2*i.2.2.1)),
        (tally (i.1.val+i.2.1),tally i.1.val)))
      simp only [size_prod,size_tally,tally_length]
      omega
    have q := activeRowSize ((rows i).map F) (2*size (hd i)+1) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      change size (walshSpectralOrdinalWord i j) ≤ _
      rw [size_word,walshSpectralOrdinalWord,List.length_ofFn]
      omega)
    simpa [rows] using q
  have genCost (i : WalshSpectralBankIndex) : rowInputBudget Prod.fst (hd i) = n i*(size (hd i)+1) := by
    simp [rowInputBudget,hd,n,bits,walshSpectralBankHeader]
  refine ⟨C,d,20,run.mono ?_ ?_⟩
  · intro i
    have ht (j : ℕ) (hj : j ∈ Finset.range (rows i).length) :
        ((rows i)[j]?.map time).getD 0 ≤ fee i + (2*size (hd i)+1) := by
      have hj' := Finset.mem_range.mp hj
      rw [List.getElem?_eq_getElem hj', Option.map_some,Option.getD_some,get i ⟨j,hj'⟩]
      have h := rowSize i j
      dsimp only [time]
      omega
    have sum := Finset.sum_le_sum ht
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at sum
    have len : (rows i).length = n i := by simp [rows]
    have hn : 1 ≤ n i := Nat.two_pow_pos _
    have hi := ins i
    have ho := outs i
    rw [genCost]
    change n i*(size (hd i)+1) + (size ((rows i).map R) + size ((rows i).map F) + _) ≤
      n i*(fee i+20*(size (hd i)+1))
    rw [len]
    rw [len] at sum
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (size (hd i)),
      Nat.mul_comm 20 (size (hd i)),Nat.mul_comm (n i) 2,Nat.mul_comm (n i) 20] at *
    ring_nf at sum hi ho ⊢
    omega
  · intro i
    have hn : 1 ≤ n i := Nat.two_pow_pos _
    have hi := ins i
    have ho := outs i
    have theFee := Nat.le_mul_of_pos_left (fee i) hn
    have hd' := Nat.le_mul_of_pos_left (size (hd i)) hn
    rw [genCost]
    change max (size (hd i)+n i*(size (hd i)+1)) (size ((rows i).map R)+size ((rows i).map F)+W i) ≤
      n i*(fee i+20*(size (hd i)+1))
    simp only [W,max_le_iff]
    constructor <;> (ring_nf at hi ho theFee hd' ⊢; omega)

open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication.Strip

/-- The active bank header is recovered from the scheduled shape using the
same setup as the single-ordinal evaluator. -/
theorem walshSpectralPieceActiveBank_bounded {I : Type} {k s : I → ℕ} :
    let J := {z : WalshPieceIdx k s // 0 < (walshSpectralPieceShape z).level}
    let ix (z : J) : WalshSpectralBankIndex :=
      (⟨walshQueryCount (k z.val.1), by unfold walshQueryCount; positivity⟩,
        2*walshHalfLabels (k z.val.1)*2^walshAlphabetExponent (k z.val.1),
        walshArity (k z.val.1)^((walshSpectralPieceShape z.val).level-1),())
    ∃ C d D e K : ℕ,
      let B (z : J) := C*(walshWireScale (k z.val.1)+size (walshPieceWire z.val)+1)^d +
        2^walshSpectralBankBits (ix z) * (walshSpectralFlatBudget D e (walshSpectralBankArity (ix z))
          (2*(ix z).2.2.1) + K*(size (walshSpectralBankHeader (ix z))+1))
      BoundedTask B B (fun z => send (tally (k z.val.1),walshPieceWire z.val))
        (fun z => send (walshSpectralActiveBank (ix z))) := by
  intro J ix
  let p (z : J) := (k z.val.1,walshSpectralPieceShape z.val)
  let scale (v : ℕ × Shape) := walshWireScale v.1 + Header.scale (walshArity v.1) v.2
  let inp (v : ℕ × Shape) := (tally v.1, Header.wire (walshArity v.1) v.2)
  let g (v : ℕ × Shape) := walshSpectralGeometry v.1 v.2
  have tg : Task.BT scale (fun v => send (inp v)) (fun v => send (g v)) := walshSpectralGeometry_task
  have gauge : Dom scale (fun v => size (inp v)) := by
    refine ⟨1,4,fun v => ?_⟩
    change size (tally v.1) + Header.scale (walshArity v.1) v.2 + 1 ≤ _
    simp only [scale,walshWireScale,size_tally,tally_length,pow_one]
    omega
  have gg := tg.length gauge
  obtain ⟨T,ht,tape⟩ := tg
  let pick (q : WalshSpectralGeometry) : SpectralBankHeader := (q.2.1.1,q.1,q.2.2)
  have reorder : Easy pick := by unfold pick; fun_prop
  have start := (BoundedTask.of_time (tape.on p)).compose ((BoundedTask.of_time reorder).on (g ∘ p))
  have eq (z : J) : pick (g (p z)) = walshSpectralBankHeader (ix z) := by
    have aw : walshSpectralBankArity (ix z) = walshArity (p z).1 := by
      change (_+_)+(_+_) = 2*(_+_)
      rw [two_mul]
    have hw := walshSpectralPiece_slotWidth (p z).1 (p z).2 z.property
    have ab : walshSpectralBankBits (ix z) = grow (walshArity (p z).1) (p z).2.level := by
      unfold walshSpectralBankBits
      rw [aw]
      exact hw.2
    simp only [pick,g,walshSpectralGeometry,walshSpectralBankHeader,aw,ab,hw.1]
    rfl
  have setup := start.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => congrArg send (eq z))
  obtain ⟨D,e,K,run⟩ := walshSpectralActiveBank_bounded
  obtain ⟨d,C,hc⟩ := ht
  obtain ⟨f,F,hf⟩ := gg
  obtain ⟨j,G,hg⟩ := gauge
  let q := d+f+j
  let M := C+2*F+G
  have pay (z : J) : T (p z) + 2*size (g (p z)) + size (inp (p z)) ≤ M*(scale (p z)+1)^q := by
    let L := scale (p z)+1
    have lift (n : ℕ) (hn : n ≤ q) := Nat.pow_le_pow_right (show 0 < L by dsimp [L]; omega) hn
    have a := (hc (p z)).trans (Nat.mul_le_mul_left C (lift d (by dsimp [q]; omega)))
    have b := (hf (p z)).trans (Nat.mul_le_mul_left F (lift f (by dsimp [q]; omega)))
    have c := (hg (p z)).trans (Nat.mul_le_mul_left G (lift j (by dsimp [q]; omega)))
    change size (g (p z)) ≤ F*L^q at b
    change size (inp (p z)) ≤ G*L^q at c
    change _ ≤ (C+2*F+G)*L^q
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  refine ⟨M,q,D,e,K,?_⟩
  have init : BoundedTask (fun z => M*(scale (p z)+1)^q) (fun z => M*(scale (p z)+1)^q)
      (fun z => send (inp (p z))) (fun z => send (walshSpectralBankHeader (ix z))) := by
    apply setup.mono
    · intro z
      have hz := pay z
      change T (p z) + size (g (p z)) ≤ _
      omega
    · intro z
      have hz := pay z
      change max (size (inp (p z)) + T (p z)) (size (g (p z))+size (g (p z))) ≤ _
      rw [max_le_iff]
      omega
  exact (init.compose (run.on ix)).mono (fun _ => le_rfl)
    (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

/-- Restore the full ordering without reevaluating any query signs. -/
theorem walshSpectralActiveBank_expand (i : WalshSpectralBankIndex) (p b : ℕ) (hb : 0 < b) :
    KernelScaleSpectator.expand p b (walshSpectralActiveBank i) =
      (List.range (p*(2^walshSpectralBankBits i*b))).map
        (fun n => walshSpectralOrdinalWord i (n/b % 2^walshSpectralBankBits i)) := by
  let m := 2^walshSpectralBankBits i
  have hm : 0 < m := Nat.two_pow_pos _
  have len : (walshSpectralActiveBank i).length = m := by simp [walshSpectralActiveBank,m]
  apply List.ext_getElem?
  intro n
  by_cases hn : n < p*(m*b)
  · rw [List.getElem?_map,List.getElem?_range hn,Option.map_some]
    have hp : n/b/m < p := (Nat.div_lt_iff_lt_mul hm).mpr <|
      (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_assoc])
    have row : (walshSpectralActiveBank i)[n/b%m]? = some (walshSpectralOrdinalWord i (n/b%m)) := by
      rw [walshSpectralActiveBank,List.getElem?_map,List.getElem?_range (Nat.mod_lt _ hm),Option.map_some]
    have get := KernelScaleSpectator.expand_get hp row (Nat.mod_lt n hb)
    have ix : (n/b/m)*(m*b) + (n/b%m)*b + n%b = n := by
      calc
        _ = (m*(n/b/m)+n/b%m)*b + n%b := by ring
        _ = (n/b)*b+n%b := by rw [Nat.div_add_mod]
        _ = n := by rw [Nat.mul_comm (n/b),Nat.div_add_mod]
    rw [len,ix] at get
    exact get
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hn
    · simpa only [KernelScaleSpectator.length_expand,len] using Nat.le_of_not_gt hn

/-- Expansion uses the pinned positive-spectator copy command, with the
charge proportional to the expanded volume. The two unary spectator rulers
are inputs to this last copy stage. -/
theorem walshSpectralActiveBank_expand_bounded :
    let J := WalshSpectralBankIndex × {p : ℕ // 0 < p} × {b : ℕ // 0 < b}
    let A (i : J) := walshSpectralActiveBank i.1
    let B (i : J) := i.2.1.val*i.2.2.val*size (A i)
    BoundedTask B
      (fun i => size ((tally i.2.1.val,tally i.2.2.val),A i) + B i)
      (fun i => send ((tally i.2.1.val,tally i.2.2.val),A i))
      (fun i => send ((List.range (i.2.1.val*(2^walshSpectralBankBits i.1*i.2.2.val))).map
        (fun n => walshSpectralOrdinalWord i.1 (n/i.2.2.val%2^walshSpectralBankBits i.1)))) := by
  intro J A B
  have t := KernelScaleSpectator.expandPositive
    (fun i : J => i.2.1.val) (fun i : J => i.2.2.val) A (fun i => i.2.1.property) (fun i => i.2.2.property)
  exact (BoundedTask.of_time t).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (walshSpectralActiveBank_expand i.1 i.2.1.val i.2.2.val i.2.2.property))

set_option maxHeartbeats 600000 in
/-- The expanded active bank gives exactly the pinned signature at each
physical ordinal. The prefix count can be the whole piece or one lane. -/
theorem walshSpectralPieceActiveBank_expand {I : Type} {k s : I → ℕ}
    (z : WalshPieceIdx k s) (positive : 0 < (walshSpectralPieceShape z).level) (p : ℕ) :
    let t := walshSpectralPieceShape z
    let i : WalshSpectralBankIndex :=
      (⟨walshQueryCount (k z.1), by unfold walshQueryCount; positivity⟩,
        2*walshHalfLabels (k z.1)*2^walshAlphabetExponent (k z.1),
        walshArity (k z.1)^(t.level-1),())
    KernelScaleSpectator.expand p t.suff (walshSpectralActiveBank i) =
      (List.range (p*inner (walshArity (k z.1)) t)).map (fun n =>
        List.ofFn fun j : Fin (walshQueryCount (k z.1)) =>
          (∑ c, BinaryQuery.test _ _ (walshSpectralPieceCoord z n c) j) == 1) := by
  intro t i
  let A := walshArity (k z.1)
  have ar : walshSpectralBankArity i = A := by
    change (_+_)+(_+_) = 2*(_+_)
    rw [two_mul]
  have width : walshSpectralBankBits i = grow A t.level := by
    unfold walshSpectralBankBits
    rw [ar]
    exact (walshSpectralPiece_slotWidth (k z.1) t positive).2
  rw [walshSpectralActiveBank_expand i p t.suff t.suff_pos]
  have ec : p*(2^walshSpectralBankBits i*t.suff) = p*inner A t := by rw [width]; rfl
  rw [ec]
  apply List.map_congr_left
  intro n _
  have hp : A-1+1 = A := by have := walshArity_ge_two (k z.1); dsimp [A]; omega
  have exp : (A-1+1)*(2*i.2.2.1) = walshSpectralBankBits i := by
    rw [hp,← ar]; rfl
  have same : walshSpectralOrdinal i (n/t.suff%2^walshSpectralBankBits i) = walshSpectralPieceCoord z n := by
    funext c j
    change KernelScaleLayout.address (walshSpectralBankArity i-1) i.2.2.1
      (n/t.suff%2^walshSpectralBankBits i) c (Fin.cast _ j) =
        KernelScaleLayout.address (A-1) i.2.2.1 (n/t.suff%2^((A-1+1)*(2*i.2.2.1))) c (Fin.cast _ j)
    rw [exp]
    have transport {a a' H n L : ℕ} (ea : a+1 = L) (eb : a'+1 = L) (e : a = a')
        (c : Fin H) (l : Fin L) :
        KernelScaleLayout.address a H n c (Fin.cast ea.symm l) =
          KernelScaleLayout.address a' H n c (Fin.cast eb.symm l) := by cases e; rfl
    exact transport (by rw [ar]; exact hp) (hp.trans ar.symm) (congrArg (·-1) ar) c j
  change (List.ofFn fun j : Fin i.1.val => (∑ c,
    BinaryQuery.test _ _ (walshSpectralOrdinal i (n/t.suff%2^walshSpectralBankBits i) c) j) == 1) = _
  rw [same]

#print axioms walshSpectralPieceActiveBank_expand
#print axioms walshSpectralActiveBank_expand
#print axioms walshSpectralActiveBank_expand_bounded
#print axioms walshSpectralPieceActiveBank_bounded
#print axioms walshSpectralActiveBank_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
