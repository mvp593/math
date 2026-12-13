/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFrame

/-! Dispatch on the opcode field of the actual enriched rectangle packet. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Tape.Credit AdaptiveWalshVisitSpace
open private route_fit route from AdaptiveWalshAstraPredictDispatch
open private test test_easy test_eq from AdaptiveWalshAstraPredictSelect
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 1024

abbrev Packet := (Mark × (Lookup.Packet × HermiteFraction) × HermiteFraction × List (List Bool)) ×
  List Tally × Free

variable {P : Parent} {b : Block P.k} {x y : Tree} {L K : ℕ} {c : Cmd}

theorem raise (h : Routes.Local c L P b x y) (le : L ≤ K) : Routes.Local c K P b x y := by
  have m := Nat.mul_le_mul_right P.volume le
  exact fun e a z ha => (h e a z ha).mono m (Nat.add_le_add_left m _) m

private theorem starts (h : Routes.Local c L P b x y) : size (Routes.ready P b,x) ≤ L*P.volume := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0
  rw [letters_here] at a
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add] at a
  exact a

theorem gate (n : ℕ) (no yes : Cmd) (L : ℕ) : ∃ u : Cmd, ∃ A : ℕ,
    ∀ P : Parent, ∀ b : Block P.k, ∀ x y : Tree,
    Routes.Local (if opcode (mark P b) = n then yes else no) L P b x y → Routes.Local u A P b x y := by
  have h : Easy (fun a : Packet × Tree => ((test n a.1.1.1,a.1),a.2)) :=
    ((Easy.fst.compose (Easy.fst.compose (Easy.fst.compose (test_easy n)))).pair Easy.fst).pair Easy.snd
  obtain ⟨c,B,r⟩ := BoundedTask.of_time h
  let D := B*(2*L+1)
  let A := D+L+21
  refine ⟨c.join (route no yes),A,?_⟩
  intro p b x y ok env a z ha
  let m : Packet := Routes.ready p b
  have hs : size (m,x) ≤ L*p.volume := starts ok
  have hh : (send m).count+x.count+1 ≤ L*p.volume := by
    change (Tree.fork (send m) x).count ≤ _ at hs
    simp only [Tree.count] at hs; omega
  have pos := volume_pos p
  have up (w : ℕ) (hw : w ≤ 2*size (m,x)+1) : B*w ≤ D*p.volume := by
    unfold D
    rw [Nat.mul_assoc,Nat.add_mul,one_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have eq : (bif test n m.1.1 then yes else no) = if opcode (mark p b) = n then yes else no := by
    rw [test_eq]; change (bif decide (opcode (mark p b) = n) then yes else no) = _
    by_cases e : opcode (mark p b) = n <;> simp [e]
  rw [← eq] at ok
  have cap : A*p.volume = D*p.volume+L*p.volume+21*p.volume := by unfold A; ring
  have up' := up (size (m,x)+size (m,x)+1) (by omega)
  have first := (r (m,x) env a z ha).mono (up (size (m,x)+1) (by omega))
    (Nat.add_le_add_left (up'.trans (show D*p.volume ≤ A*p.volume by omega)) z) up'
  have big : L*p.volume ≤ A*p.volume := by omega
  have last := (ok env a z ha).mono le_rfl (Nat.add_le_add_left big z) big
  have cut := route_fit (h := send m) (x := x) (l := no) (r := yes) (flag := test n m.1.1) ha
    (show (send m).count+x.count+4 ≤ A*p.volume by omega) last
  exact (first.join cut (by omega)).mono (by omega) le_rfl le_rfl

theorem dispatch (f : ℕ → Cmd) (L n : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ P : Parent, ∀ b : Block P.k, opcode (mark P b) ≤ n → ∀ x y : Tree,
    Routes.Local (f (opcode (mark P b))) L P b x y → Routes.Local cmd K P b x y := by
  induction n with
  | zero =>
    refine ⟨f 0,L,?_⟩
    intro P b hb x y h
    rwa [Nat.eq_zero_of_le_zero hb] at h
  | succ n ih =>
    obtain ⟨c,B,r⟩ := ih
    obtain ⟨u,A,g⟩ := gate (n+1) c (f (n+1)) (L+B)
    refine ⟨u,A,?_⟩
    intro P b hb x y h
    apply g
    split
    · next e => rw [e] at h; exact raise h (by omega)
    · exact raise (r P b (by omega) x y h) (by omega)

#print axioms dispatch
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
