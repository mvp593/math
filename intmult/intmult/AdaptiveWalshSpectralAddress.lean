/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralSign
import AdaptiveWalshWireGeometry

/-! Read the geometry needed to decode a frequency address from the compact
scheduled piece header. The suffix is a power of two, so its packed field
length gives a cut ruler without expanding the suffix itself. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

private theorem suffix_binary_length (n : ℕ) : (Header.binary (2^n)).length = n+1 := by
  rw [Header.binary,phrase_length]
  apply Nat.le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.two_pow_pos n
    omega
  · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_succ_self _))

/-- Read the unary suffix bit count, not the unary suffix extent. -/
def walshSuffixRuler (w : Header.Wire) : Tally := (ruler w.2.2).drop 1

theorem walshSuffixRuler_easy : Easy walshSuffixRuler := by
  have input : Easy (fun w : Header.Wire => ([()],ruler w.2.2)) := by fun_prop
  exact (easy_cut input).compose Easy.snd

theorem walshSuffixRuler_wire (A : ℕ) (s : Shape) (b : ℕ) (hs : s.suff = 2^b) :
    walshSuffixRuler (Header.wire A s) = tally b := by
  apply List.ext_getElem
  · simp [walshSuffixRuler,Header.wire,hs,ruler_length,suffix_binary_length]
  · intros; rfl

/-- The order on the tape is little endian on full ordinals and big endian
on the active ordinal supplied to the Walsh signature evaluator. -/
def walshCutActiveWord (p : (Tally × Tally) × Word) : Word :=
  ((cutLists (p.1.1,(cutLists (p.1.2,p.2)).2)).1).reverse

theorem walshCutActiveWord_easy : Easy walshCutActiveWord := by
  have first : Easy (fun p : (Tally × Tally) × Word => (p.1.2,p.2)) := by fun_prop
  have second : Easy (fun p : (Tally × Tally) × Word => p.1.1) := by fun_prop
  exact ((easy_cut (second.pair ((easy_cut first).compose Easy.snd))).compose Easy.fst).compose Easy.reverse

theorem walshCutActiveWord_eq (a b w n : ℕ) (hw : b+a ≤ w) :
    walshCutActiveWord ((tally a,tally b),phrase w n) =
      (phrase a (n / 2^b % 2^a)).reverse := by
  have drop (b w n : ℕ) : (phrase w n).drop b = phrase (w-b) (n/2^b) := by
    induction b generalizing n w with
    | zero => simp
    | succ b ih =>
      cases w with
      | zero => simp [phrase]
      | succ w =>
        rw [phrase,List.drop_succ_cons,ih]
        congr 1
        · omega
        · rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
  simp only [walshCutActiveWord,cutLists,tally_length,drop]
  congr 1
  have take (a v n : ℕ) (hv : a ≤ v) : (phrase v n).take a = phrase a n := by
    induction a generalizing v n with
    | zero => simp [phrase]
    | succ a ih =>
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
      change ( _ :: phrase v (n/2)).take (a+1) = _ :: phrase a (n/2)
      rw [List.take_succ_cons,ih _ _ (by omega)]
  have spelling (a n : ℕ) : phrase a n = phrase a (n % 2^a) := by
    induction a generalizing n with
    | zero => rfl
    | succ a ih =>
      rw [phrase,phrase,pow_succ]
      have lo : n % (2^a * 2) % 2 = n % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_left ..)
      have hi : n % (2^a * 2) / 2 = n / 2 % 2^a := by rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      rw [lo,hi,← ih]
  rw [take _ _ _ (by omega),spelling]

/-- Half the pinned arity and the number of distinguished query slots. -/
def walshSpectralHalf (k : ℕ) : ℕ :=
  walshQueryCount k + 2 * walshHalfLabels k * 2^walshAlphabetExponent k

theorem walshSpectralHalf_arity (k : ℕ) : 2*walshSpectralHalf k = walshArity k := rfl

open private repairCounters_task RepairCounters from AdaptiveWalshRepairHeaderSetup

private theorem spectralArity_task :
    Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (tally (walshArity k), (tally (walshSpectralHalf k),tally (walshQueryCount k)))) := by
  let r : Regime ℕ := ⟨walshWireScale, fun k => send (tally k), by
    refine ⟨1,2,fun k => ?_⟩
    change size (tally k) ≤ _
    simp only [size_tally,tally_length,walshWireScale,pow_one]
    omega⟩
  have rp : r.Has walshWireParamsAt := walshWireParamsSetup_task
  have rc : r.Has _ := repairCounters_task
  have m : Realizes r walshQueryCount := rc.ez
    (show Easy (fun p : RepairCounters => p.2.2.1) by fun_prop)
  have l : Realizes r (fun k => 2 * walshHalfLabels k) := rp.ez
    (show Easy (fun p : WalshChargedHeader × Tally => p.1.1) by fun_prop)
  have b : Realizes r walshAlphabetExponent := rp.ez
    (show Easy (fun p : WalshChargedHeader × Tally => p.1.2.1) by fun_prop)
  have p : Realizes r (fun k => 2^walshAlphabetExponent k) := by
    apply ((Figure.natural 2).repeated b).pay
    refine ⟨1,5,fun k => ?_⟩
    have he := walshArity_le_four_mul_batch k
    have hl : 1 ≤ 2*walshHalfLabels k := by
      have hm : 1 ≤ walshHalfLabels k := le_max_left ..
      omega
    have hp := Nat.le_mul_of_pos_left (2^walshAlphabetExponent k) hl
    unfold walshArity at he
    change 2^walshAlphabetExponent k ≤ 5*(walshBatchWidth k+k+1)^1
    simp only [pow_one]
    omega
  have half : Realizes r walshSpectralHalf := m.plus (l.times p)
  have arity : Realizes r walshArity := (Realizes.fix 2).times half
  exact arity.pair (half.pair m)

/-- Rulers read from a piece header: arity and paired slot width for the
transpose, active and suffix bit counts for the cut, and half-arity and
query count for the spectral update. -/
abbrev WalshSpectralGeometry := (Tally × Tally) × (Tally × Tally) × (Tally × Tally)

def walshSpectralGeometry (k : ℕ) (s : Shape) : WalshSpectralGeometry :=
  let A := walshArity k
  ((tally A,tally (grow A s.level / A)),
    (tally (grow A s.level),walshSuffixRuler (Header.wire A s)),
    (tally (walshSpectralHalf k),tally (walshQueryCount k)))

/-- The clock for header-only work does not include any record extent. -/
theorem walshSpectralGeometry_task :
    let V := ℕ × Shape
    let scale (v : V) := walshWireScale v.1 + Header.scale (walshArity v.1) v.2
    Task.BT scale (fun v => send (tally v.1,Header.wire (walshArity v.1) v.2))
      (fun v => send (walshSpectralGeometry v.1 v.2)) := by
  intro V scale
  let header (v : V) := Header.wire (walshArity v.1) v.2
  let r : Regime V := ⟨scale,fun v => send (tally v.1,header v),by
    refine ⟨1,4,fun v => ?_⟩
    change size (tally v.1,header v) ≤ _
    rw [size_prod]
    change size (tally v.1) + Header.scale (walshArity v.1) v.2 + 1 ≤ _
    simp only [size_tally,tally_length,scale,walshWireScale,pow_one]; omega⟩
  have key : r.Has (fun v => (tally v.1,header v)) := r.self
  have wire : r.Has header := key.ez Easy.snd
  have width : r.Has (fun v => tally v.1) := key.ez Easy.fst
  obtain ⟨T,hd,run⟩ := spectralArity_task
  have build : r.Has (fun v => (tally (walshArity v.1),
      (tally (walshSpectralHalf v.1),tally (walshQueryCount v.1)))) := by
    apply width.chain
    refine ⟨T ∘ Prod.fst,?_,run.on Prod.fst⟩
    obtain ⟨d,C,hc⟩ := hd
    refine ⟨d,C,fun v => (hc v.1).trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [r,scale]; omega) _)
  have arity : Realizes r (fun v => walshArity v.1) := build.ez Easy.fst
  have active : Realizes r (fun v => grow (walshArity v.1) v.2.level) :=
    wire.ez (show Easy (fun w : Header.Wire => w.1.2.1) by fun_prop)
  have suffix := wire.ez walshSuffixRuler_easy
  exact (arity.pair (active.dividing arity)).pair ((active.pair suffix).pair (build.ez Easy.snd))

/-- The scheduled shape is the one actually serialized on the tape. -/
abbrev walshSpectralPieceShape {I : Type} {k s : I → ℕ} (z : WalshPieceIdx k s) : Shape :=
  (schedule (walshArity (k z.1)) (walshBatchWidth (k z.1)) (walshBatchWidth_pos (k z.1))
    (k z.1) (s z.1) (OAI.Computability.NearSquareRoot.FixedPoint.componentBits (k z.1))).get z.2

/-- The suffix and active fields really fit in the original address. This is
about the unpadded address width; adding leading spectator bits is harmless. -/
theorem walshSpectralPiece_suffix {I : Type} {k s : I → ℕ} (z : WalshPieceIdx k s)
    (sel : s z.1 ≤ k z.1) :
    let t := walshSpectralPieceShape z
    let b := (walshSuffixRuler (walshPieceWire z)).length
    t.suff = 2^b ∧ b + grow (walshArity (k z.1)) t.level ≤ k z.1 := by
  intro t b
  obtain ⟨j,l,hl⟩ := (mem_schedule (walshBatchWidth_pos (k z.1)) _ _ _ t).mp (List.get_mem _ z.2)
  let A := walshArity (k z.1)
  let B := s z.1 - offset A (s z.1) j l - grow A j
  have hs : t.suff = 2^B := by rw [← hl]; rfl
  have hg : t.level = j.val := by rw [← hl]; rfl
  have hb : b = B := by
    change (walshSuffixRuler (Header.wire A t)).length = B
    rw [walshSuffixRuler_wire A t B hs,tally_length]
  rw [hb,hg]
  refine ⟨hs,?_⟩
  have fit : offset A (s z.1) j l + grow A j ≤ s z.1 := offset_add_grow_le l.isLt
  change B + grow A j ≤ k z.1
  dsimp only [B]
  omega

/-- On positive levels the child slot width accounts for every active bit.
At level zero the packed binary-query decoder is not used. -/
theorem walshSpectralPiece_slotWidth (k : ℕ) (t : Shape) (h : 0 < t.level) :
    grow (walshArity k) t.level / walshArity k = 2 * walshArity k^(t.level-1) ∧
    walshArity k * (2 * walshArity k^(t.level-1)) = grow (walshArity k) t.level := by
  have hp : 0 < walshArity k := (by have := walshArity_ge_two k; omega)
  have hg : grow (walshArity k) t.level = (2 * walshArity k^(t.level-1))*walshArity k := by
    conv_lhs => unfold grow; rw [show t.level = (t.level-1)+1 by omega, pow_succ]
    rw [Nat.mul_assoc]
  rw [hg, Nat.mul_div_cancel _ hp, Nat.mul_comm (walshArity k)]
  exact ⟨rfl,rfl⟩

/-- Read the positive-level decoder input from a scheduled header and an
actual packed full ordinal. No address bits or width rulers are supplied
separately. The caller may park the record bank during this operation. -/
theorem walshSpectralPieceAddress_bounded {I : Type} {k s : I → ℕ}
    (sel : ∀ i, s i ≤ k i) :
    let J := {z : WalshPieceIdx k s // 0 < (walshSpectralPieceShape z).level} × ℕ
    ∃ C d : ℕ,
      let B (p : J) := C*(walshWireScale (k p.1.val.1) + size (walshPieceWire p.1.val)+1)^d
      BoundedTask B B
        (fun p => send ((tally (k p.1.val.1),walshPieceWire p.1.val),phrase (k p.1.val.1) p.2))
        (fun p =>
          let z := p.1.val
          let t := walshSpectralPieceShape z
          let a := grow (walshArity (k z.1)) t.level
          let b := (walshSuffixRuler (walshPieceWire z)).length
          send (((tally (walshArity (k z.1)),tally (2*walshArity (k z.1)^(t.level-1))),
            (phrase a (p.2/2^b%2^a)).reverse),
            (tally (walshSpectralHalf (k z.1)),tally (walshQueryCount (k z.1))))) := by
  intro J
  let ix (p : J) := (k p.1.val.1,walshSpectralPieceShape p.1.val)
  let w (p : J) := phrase (ix p).1 p.2
  let g (v : ℕ × Shape) := walshSpectralGeometry v.1 v.2
  let scale (v : ℕ × Shape) := walshWireScale v.1 + Header.scale (walshArity v.1) v.2
  let inp (v : ℕ × Shape) := (tally v.1,Header.wire (walshArity v.1) v.2)
  have gauge : Dom scale (fun v => size (inp v)) := by
    refine ⟨1,4,fun v => ?_⟩
    change size (tally v.1) + Header.scale (walshArity v.1) v.2 + 1 ≤ _
    simp only [scale,walshWireScale,size_tally,tally_length,pow_one]
    omega
  have tg : Task.BT scale (fun v => send (inp v)) (fun v => send (g v)) := walshSpectralGeometry_task
  have gg := tg.length gauge
  obtain ⟨T,ht,setup⟩ := tg
  let prepare (q : WalshSpectralGeometry × Word) :=
    ((q.1.1,walshCutActiveWord (q.1.2.1,q.2)),q.1.2.2)
  have ep : Easy prepare := by
    unfold prepare
    have cut : Easy (fun q : WalshSpectralGeometry × Word => (q.1.2.1,q.2)) := by fun_prop
    exact ((by fun_prop : Easy (fun q : WalshSpectralGeometry × Word => q.1.1)).pair
      (cut.compose walshCutActiveWord_easy)).pair (by fun_prop)
  have start := ((BoundedTask.of_time setup).on ix).left (fun p => send (w p))
  have finish := (BoundedTask.of_time ep).on (fun p : J => (g (ix p), w p))
  have total := start.compose finish
  obtain ⟨e,C,hc⟩ := ht
  obtain ⟨u,D,hd⟩ := gg
  obtain ⟨v,E,he⟩ := gauge
  let d := e+u+v+1
  let B (p : J) := (C+2*D+E+10)*(scale (ix p)+1)^d
  have pay (p : J) : T (ix p) + 2*size (g (ix p)) + size (inp (ix p)) + 2*size (w p)+2 ≤ B p := by
    let L := scale (ix p)+1
    have lift (j : ℕ) (hj : j ≤ d) := Nat.pow_le_pow_right (show 0 < L by dsimp [L]; omega) hj
    have a := (hc (ix p)).trans (Nat.mul_le_mul_left C (lift e (by dsimp [d]; omega)))
    have b := (hd (ix p)).trans (Nat.mul_le_mul_left D (lift u (by dsimp [d]; omega)))
    have c := (he (ix p)).trans (Nat.mul_le_mul_left E (lift v (by dsimp [d]; omega)))
    change size (g (ix p)) ≤ D*L^d at b
    change size (inp (ix p)) ≤ E*L^d at c
    have l : L ≤ L^d := by simpa using lift 1 (by dsimp [d]; omega)
    have j : (ix p).1+1 ≤ L := by simp only [L,scale,walshWireScale]; omega
    have h := j.trans l
    change T (ix p) + 2*size (g (ix p)) + size (inp (ix p)) + 2*size (w p)+2 ≤
      (C+2*D+E+10)*L^d
    simp only [Nat.add_mul,Nat.mul_assoc,w,size_word,phrase_length]
    have hh := Nat.mul_le_mul_left 10 h
    omega
  refine ⟨C+2*D+E+10,d,(total.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  · intro p
    have h := pay p
    change T (ix p) + size (g (ix p), w p) ≤ B p
    rw [size_prod]
    change T (ix p) + (size (g (ix p)) + size (w p) + 1) ≤ B p
    omega
  · intro p
    have h := pay p
    change max (size (inp (ix p)) + T (ix p) + size (w p))
      (size (g (ix p),w p) + size (g (ix p),w p)) ≤ B p
    rw [size_prod (g (ix p),w p), max_le_iff]
    change (size (inp (ix p)) + T (ix p) + size (w p) ≤ B p) ∧ (size (g (ix p)) + size (w p) + 1) + (size (g (ix p)) + size (w p) + 1) ≤ B p
    omega
  · intro p
    have width := (walshSpectralPiece_slotWidth (ix p).1 (ix p).2 p.1.property).1
    have fit := (walshSpectralPiece_suffix p.1.val (sel p.1.val.1)).2
    let a := grow (walshArity (ix p).1) (ix p).2.level
    let b := (walshSuffixRuler (walshPieceWire p.1.val)).length
    have rulerEq : walshSuffixRuler (walshPieceWire p.1.val) = tally b := by
      apply List.ext_getElem <;> simp [b,tally_length]
    change send (((tally (walshArity (ix p).1),tally (a/walshArity (ix p).1)),
       walshCutActiveWord ((tally a,walshSuffixRuler (walshPieceWire p.1.val)),w p)),_) = _
    rw [width,rulerEq,show w p = phrase (ix p).1 p.2 from rfl,walshCutActiveWord_eq _ _ _ _ fit]
    rfl

open OAI.Computability.NearSquareRoot.KernelPass

/-- The active ordinal of a positive-level piece in the pinned physical
layout, with independent prefix and suffix spectators. -/
def walshSpectralPieceCoord {I : Type} {k s : I → ℕ} (z : WalshPieceIdx k s) (n : ℕ) :
    Addr (BinaryQuery.Arity (walshQueryCount (k z.1))
      (2*walshHalfLabels (k z.1)*2^walshAlphabetExponent (k z.1)))
      (walshArity (k z.1)^((walshSpectralPieceShape z).level-1)) :=
  fun c j => KernelScaleLayout.coord (walshArity (k z.1)-1) _ (walshSpectralPieceShape z).suff n c
    (Fin.cast (by
      have := walshArity_ge_two (k z.1)
      unfold BinaryQuery.Arity walshArity at *
      omega) j)

set_option maxHeartbeats 1000000 in
/-- Produce the true sign word using only the scheduled header, unary address
width, and a packed full ordinal. Header setup and sign scanning are charged
separately. -/
theorem walshSpectralPieceSign_bounded {I : Type} {k s : I → ℕ} (sel : ∀ i, s i ≤ k i) :
    let J := {z : WalshPieceIdx k s // 0 < (walshSpectralPieceShape z).level} × ℕ
    ∃ C d D e : ℕ,
      let B (p : J) :=
        C*(walshWireScale (k p.1.val.1) + size (walshPieceWire p.1.val)+1)^d +
          walshSpectralFlatBudget D e (walshArity (k p.1.val.1))
            (2*walshArity (k p.1.val.1)^((walshSpectralPieceShape p.1.val).level-1))
      BoundedTask B B
        (fun p => send ((tally (k p.1.val.1),walshPieceWire p.1.val),phrase (k p.1.val.1) p.2))
        (fun p => send (List.ofFn fun j : Fin (walshQueryCount (k p.1.val.1)) =>
          (∑ c, BinaryQuery.test _ _ (walshSpectralPieceCoord p.1.val p.2 c) j) == 1)) := by
  intro J
  obtain ⟨C,d,prepare⟩ := walshSpectralPieceAddress_bounded sel
  obtain ⟨D,e,scan⟩ := walshSpectralFlatWord_bounded
  let width (p : J) := k p.1.val.1
  let m (p : J) := walshQueryCount (width p)
  let u (p : J) := 2*walshHalfLabels (width p)*2^walshAlphabetExponent (width p)
  let h (p : J) := walshArity (width p)^((walshSpectralPieceShape p.1.val).level-1)
  let A (p : J) := walshArity (width p)
  let a (p : J) := grow (A p) (walshSpectralPieceShape p.1.val).level
  let b (p : J) := (walshSuffixRuler (walshPieceWire p.1.val)).length
  have arity (p : J) : BinaryQuery.Arity (m p) (u p) = A p := by
    change _ = 2*(m p+u p)
    simp [BinaryQuery.Arity,two_mul]
  have dom (p : J) : BinaryQuery.Arity (m p) (u p)*(2*h p) = a p := by
    rw [arity]
    exact (walshSpectralPiece_slotWidth (width p) _ p.1.property).2
  let ord (p : J) := p.2/2^b p%2^a p
  let ix (p : J) : (m : {m : ℕ // 0 < m}) × (u h : ℕ) × Fin (2 ^ (BinaryQuery.Arity m.val u * (2*h))) :=
    ⟨⟨m p,by dsimp [m,walshQueryCount]; positivity⟩,u p,h p,
      ⟨ord p,by change ord p < 2^(BinaryQuery.Arity (m p) (u p)*(2*h p)); rw [dom]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩
  refine ⟨C,d,D,e,?_⟩
  refine (prepare.compose ((scan.on ix).conform (fun p => by simp only [ix,arity]; rfl)
    (fun p => by simp only [ix,arity]; rfl) (fun p => by
      dsimp only [ix]
      rw [dom,arity]
      rfl) (fun p => by
      have hs := (walshSpectralPiece_suffix p.1.val (sel p.1.val.1)).1
      have hp : A p-1+1 = A p := by have := walshArity_ge_two (width p); dsimp [A]; omega
      have ho : (A p-1+1)*(2*h p) = a p := by rw [hp,← arity,dom]
      have castEq := congrArg (·-1) (arity p)
      have eq : p.2/(walshSpectralPieceShape p.1.val).suff%2^((A p-1+1)*(2*h p)) = ord p := by
        rw [hs,ho]
      have transport {a a' H n L : ℕ} (ea : a+1 = L) (eb : a'+1 = L) (e : a = a')
          (c : Fin H) (l : Fin L) :
          KernelScaleLayout.address a H n c (Fin.cast ea.symm l) =
            KernelScaleLayout.address a' H n c (Fin.cast eb.symm l) := by cases e; rfl
      let x : Addr (BinaryQuery.Arity (m p) (u p)) (h p) := fun c l =>
        KernelScaleLayout.address (BinaryQuery.Arity (m p) (u p)-1) (h p) (ord p) c
          (Fin.cast (by rw [arity]; exact hp.symm) l)
      have coords : x = walshSpectralPieceCoord p.1.val p.2 := by
        funext c l
        change KernelScaleLayout.address _ (h p) (ord p) c _ =
          KernelScaleLayout.address (A p-1) (h p)
            (p.2/(walshSpectralPieceShape p.1.val).suff%2^((A p-1+1)*(2*h p))) c _
        rw [eq]
        exact transport (by rw [arity]; exact hp) (hp.trans (arity p).symm) castEq c l
      change send (List.ofFn fun j : Fin (m p) => (∑ c,
        BinaryQuery.test (m p) (u p) (x c) j) == 1) = _
      rw [coords]))).mono (fun _ => le_rfl) (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

#print axioms walshSpectralPieceSign_bounded
#print axioms walshSpectralPieceAddress_bounded
#print axioms walshSpectralPiece_suffix
#print axioms walshSpectralPiece_slotWidth
#print axioms walshCutActiveWord_eq
#print axioms walshSuffixRuler_wire
#print axioms walshSpectralGeometry_task
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
