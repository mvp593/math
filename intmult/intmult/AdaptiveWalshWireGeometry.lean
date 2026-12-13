/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceNode
import AdaptiveWalshRepairHeaderSetup

/-! Recover the address width and record extent from the actual piece packet.
Neither tally is an extra input of the live wire pass. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

private def componentRegime : Regime Tally := ⟨size,send,Dom.base _⟩

private theorem widthFromComponent_task :
    Task.BT (size : Tally → ℕ) (fun t => send t)
      (fun t => send (tally ((t.length-5)/96))) := by
  have own : Realizes componentRegime List.length := by
    have e : (box ∘ (List.length : Tally → ℕ)) = id := by
      funext t
      apply List.ext_getElem <;> simp [box]
    unfold Realizes
    rw [e]
    exact componentRegime.self
  exact (own.minused (Realizes.fix 5)).dividing (Realizes.fix 96)

private abbrev GeometryTape := Header.Wire × List Dusk.Pair

/-- Read the width field of the existing header and count the live records in
one traversal. The original packet is returned without any record changes. -/
theorem walshWireGeometry_bounded :
    ∃ C d : ℕ,
      let fee (p : GeometryTape) := C*(size p.1+1)^d + size p.2
      BoundedTask fee fee (fun p => send p)
        (fun p => send ((tally ((p.1.1.2.2.length-5)/96), tally p.2.length), p)) := by
  let P := GeometryTape
  let c (p : P) := p.1.1.2.2
  let extract (p : P) := (c p, (ruler p.2,p))
  have arrange : Easy extract := by unfold extract c; fun_prop
  obtain ⟨t,⟨d,C,ht⟩,divide⟩ := widthFromComponent_task
  let width (p : P) := tally (((c p).length-5)/96)
  let upd (p : P) := (width p,(ruler p.2,p))
  let assemble (x : Tally × (Tally × P)) := ((x.1,x.2.1),x.2.2)
  have join : Easy assemble := by unfold assemble; fun_prop
  have run := ((BoundedTask.of_time arrange).compose
    (((BoundedTask.of_time divide).on c).left (fun p => send (ruler p.2,p)))).compose
      (BoundedTask.of_time (join.on upd))
  have rulerSize (p : P) : size (ruler p.2) ≤ 2*size p.2+1 := by
    have len : p.2.length ≤ size p.2 := by
      generalize p.2 = l
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.length_cons, size_cons]; omega
    rw [size_tally,ruler_length]
    omega
  have widthSize (p : P) : size (width p) ≤ size (c p) := by
    rw [size_tally, size_tally, tally_length]
    have h := (Nat.div_le_self ((c p).length-5) 96).trans (Nat.sub_le ..)
    omega
  have cSize (p : P) : size (c p) ≤ size p.1 := by
    change size p.1.1.2.2 ≤ size p.1
    have sub {A B : Type} [Codec A] [Codec B] (q : A × B) :
        size q.1 ≤ size q ∧ size q.2 ≤ size q := by
      change size q.1 ≤ size q.1+size q.2+1 ∧ size q.2 ≤ size q.1+size q.2+1
      omega
    exact ((sub p.1.1.2).2.trans (sub p.1.1).2).trans (sub p.1).1
  have pay (p : P) : t (c p) + size p.1 + 1 ≤ (C+10)*(size p.1+1)^(d+1) := by
    let H := size p.1+1
    have ht' : t (c p) ≤ C*H^d := (ht (c p)).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (cSize p) 1) d))
    have hC : C*H^d ≤ C*H^(d+1) := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by positivity) (by omega))
    have hH : H ≤ H^(d+1) := by
      have h := Nat.pow_le_pow_right (show 0 < H by positivity) (show 1 ≤ d+1 by omega)
      simpa only [pow_one] using h
    change t (c p) + H ≤ (C+10)*H^(d+1)
    rw [Nat.add_mul]
    have h := Nat.mul_le_mul_left 10 hH
    omega
  refine ⟨C+10,d+1,(run.bound 12 12 ?_ ?_).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  · intro p
    have hc := cSize p
    have hr := rulerSize p
    have hw := widthSize p
    have hp := pay p
    change size p + t (c p) + size (upd p) + 1 ≤ _
    change size p.1+size p.2+1 + t (c p) +
      (size (width p)+(size (ruler p.2)+(size p.1+size p.2+1)+1)+1)+1 ≤ _
    omega
  · intro p
    have hc := cSize p
    have hr := rulerSize p
    have hw := widthSize p
    have hp := pay p
    change max (max (size p+size p) (size (c p)+t (c p)+size (ruler p.2,p)))
      (size (upd p)+size (upd p)) + 1 ≤ _
    change max (max ((size p.1+size p.2+1)+(size p.1+size p.2+1))
      (size (c p)+t (c p)+(size (ruler p.2)+(size p.1+size p.2+1)+1)))
      ((size (width p)+(size (ruler p.2)+(size p.1+size p.2+1)+1)+1)+
       (size (width p)+(size (ruler p.2)+(size p.1+size p.2+1)+1)+1)) + 1 ≤ _
    omega
  · intro p
    have hr : ruler p.2 = tally p.2.length := by
      apply List.ext_getElem <;> simp [ruler_length]
    change send ((width p,ruler p.2),p) = _
    rw [hr]

/-- The tally command returns the actual address width and padded extent on
every scheduled piece, rather than a length computed from an abstract plan. -/
theorem walshPieceWireGeometry_bounded {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i)) :
    ∃ C d : ℕ,
      let n (i : I) := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
      let p (z : WalshPieceIdx k s) := (walshPieceWire z, words (n z.1) (state z.1 z.2))
      let B (z : WalshPieceIdx k s) := C*(size (p z).1+1)^d + size (p z).2
      BoundedTask B B (fun z => send (p z))
        (fun z => send ((tally (k z.1), tally (n z.1)), p z)) := by
  obtain ⟨C,d,run⟩ := walshWireGeometry_bounded
  refine ⟨C,d,?_⟩
  intro n p B
  refine (run.on p).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro z
  let i := z.1
  let L := schedule (walshArity (k i)) (walshBatchWidth (k i)) (walshBatchWidth_pos (k i))
    (k i) (s i) (componentBits (k i))
  have arity : 1 < walshArity (k i) := by have := walshArity_ge_two (k i); omega
  have h := (get_geometry (walshBatchWidth_pos (k i)) arity (k i) (s i) (componentBits (k i)) z.2).1
  have hlen : (p z).1.1.2.2.length = componentBits (k i)+1 := by
    change (tally ((L.get z.2).w+1)).length = _
    rw [tally_length,h]
  have hn : (p z).2.length = n i := by simp [p, words, i]
  rw [hlen, hn]
  have hk : (componentBits (k i)+1-5)/96 = k i := by unfold componentBits; omega
  rw [hk]

open private walshPieceWire_size_le from AdaptiveWalshPieceNode

/-- Geometry extraction has an instance-uniform charge across the scheduled
pieces: polynomial header work plus the size of the actual record stream. -/
theorem walshPieceWireGeometry_cost {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (sel : ∀ i, s i ≤ k i)
    (occ : ∀ i, PaddingHeader.extra (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) ≤ 2^k i) :
    ∃ C d : ℕ,
      let n (i : I) := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
      let p (z : WalshPieceIdx k s) := (walshPieceWire z, words (n z.1) (state z.1 z.2))
      let B (z : WalshPieceIdx k s) := C*(k z.1+1)^d + n z.1*(384*k z.1+24)+1
      BoundedTask B B (fun z => send (p z))
        (fun z => send ((tally (k z.1), tally (n z.1)), p z)) := by
  obtain ⟨C,d,run⟩ := walshPieceWireGeometry_bounded state
  refine ⟨C*251^d,d,run.mono ?_ ?_⟩
  all_goals
    intro z
    have hdr : size (walshPieceWire z) ≤ 250*(k z.1+1) :=
      walshPieceWire_size_le (sel z.1) (occ z.1) _ (List.get_mem _ z.2)
    have h : size (walshPieceWire z)+1 ≤ 251*(k z.1+1) := by omega
    have price := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h d)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at price
    have stream (N : ℕ) : size (words N (state z.1 z.2)) = N*(384*k z.1+24)+1 := by
      rw [Pieces.words_size]
      unfold componentBits
      ring
    dsimp only
    rw [stream]
    omega

end AdaptiveTape

#print axioms AdaptiveTape.walshPieceWireGeometry_cost
#print axioms AdaptiveTape.walshWireGeometry_bounded
#print axioms AdaptiveTape.walshPieceWireGeometry_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
