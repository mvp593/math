/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictRepeat
import AdaptiveWalshAstraPredictPhase
import AdaptiveWalshAstraPredictWire

/-! Physical multiplicities in the phase pass. The leading group quotient
and suffix length are derived from the wire, not from a decoded row index.
Materialization costs one linear scan of the output plus polynomial setup. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Phase
open OAI.Computability.IntegerMultiplication Code Strip Carry Staff
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Expand
open private idx regroup from AdaptiveWalshVisitBank
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable (p : Parent)

abbrev stride := PhysicalWalshNode.inner (A p.k) p.s
abbrev repeatCount := p.s.pref / walshShiftCount p.k

theorem shifts_pos (k : ℕ) : 0 < walshShiftCount k := by unfold walshShiftCount; positivity

theorem divides (k : ℕ) : walshShiftCount k ∣ W k := dvd_mul_right ..

theorem shape : count (A p.k) p.s = repeatCount p * (walshShiftCount p.k * stride p) := by
  have d : walshShiftCount p.k ∣ p.s.pref :=
    (divides p.k).trans ((dvd_pow_self _ p.hl.ne').trans p.hd)
  rw [← Nat.mul_assoc,repeatCount,Nat.div_mul_cancel d]
  rfl

theorem stride_pos : 0 < stride p := Nat.mul_pos (Nat.two_pow_pos _) p.s.suff_pos

theorem repeat_pos : 0 < repeatCount p := by
  have h : 0 < count (A p.k) p.s := Nat.mul_pos p.s.pref_pos (stride_pos p)
  rw [shape] at h
  exact Nat.pos_of_mul_pos_right h

def stripe (j : Fin (count (A p.k) p.s)) : Fin (walshShiftCount p.k) :=
  ⟨((bankChart p.k p.s p.hl j).1.val % W p.k) % walshShiftCount p.k,Nat.mod_lt _ (shifts_pos p.k)⟩

theorem stripe_eq (i : Fin (repeatCount p)) (b : Fin (walshShiftCount p.k)) (j : Fin (stride p)) :
    stripe p (idx (shape p) i (idx rfl b j)) = b := by
  apply Fin.ext
  change (((i.val * (walshShiftCount p.k * stride p) + (b.val * stride p + j.val)) /
    stride p) % W p.k) % walshShiftCount p.k = b.val
  rw [Nat.mod_mod_of_dvd _ (divides _),← Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul,
    Nat.mul_comm _ (stride p),Nat.mul_add_div (stride_pos p),Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.mul_add_mod',
    Nat.mod_eq_of_lt b.isLt]

def entries := List.ofFn (fun j => factor (stripe p j))

theorem entries_eq : entries p = ringStrip (repeatCount p) (stretch (stride p) (table p.k)).flatten := by
  rw [entries,← regroup (shape p)]
  have e (i : Fin (repeatCount p)) :
      (List.ofFn fun j => factor (stripe p (idx (shape p) i j))) = (stretch (stride p) (table p.k)).flatten := by
    rw [← regroup (show walshShiftCount p.k * stride p = walshShiftCount p.k * stride p from rfl)]
    simp only [stripe_eq,List.ofFn_const,table,stretch,List.map_map]; rfl
  simp only [e,List.map_const',List.length_finRange,ringStrip]

abbrev Reg := Mint.wireRegime
abbrev par (i : Mint.Index) := i.1.val

theorem entries_mint : PhysicalWalsh.Mint Reg (fun i => entries (par i)) := by
  have wire : Reg.Has (fun i => Mint.wire (par i)) := Regime.self
  have k : Reg.Has (fun i => tally (par i).k) := Mint.readWidth par (fun i => i.1.property.1) wire
  have pref : Figure Reg (fun i => (par i).s.pref) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun _ => Header.binary_value _⟩
  have suff : Figure Reg (fun i => (par i).s.suff) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun _ => Header.binary_value _⟩
  have active : Realizes Reg (fun i => grow (A (par i).k) (par i).s.level) :=
    wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have w : Realizes Reg (fun i => walshShiftCount (par i).k) := k.chain (Task.BT.map Mint.shifts Mint.scale)
  have g : Figure Reg (fun i => repeatCount (par i)) := pref.quotients (Figure.of_spoken w)
  have n : Figure Reg (fun i => stride (par i)) := ((Figure.natural 2).repeated active).multiplied suff
  have t : Reg.Has (fun i => table (par i).k) := k.chain (Task.BT.map table_has Mint.scale)
  have len (k : ℕ) : 0 < (table k).length := by simpa [table] using shifts_pos k
  have a := stretch_mint n (fun _ => stride_pos _) t (fun i => len (par i).k)
  have eq (v : Parent) : (stretch (stride v) (table v.k)).flatten.length = (table v.k).length * stride v := by
    simp [stretch,List.length_flatten,List.map_const',Function.comp_def]
  have b := Expand.flatten a (fun i => by
    rw [eq]; simp only [stretch,List.length_map]; exact Nat.le_mul_of_pos_right _ (stride_pos _))
  simp only [entries_eq]
  exact ring_mint g (fun _ => repeat_pos _) b (fun i => by rw [eq]; exact Nat.mul_pos (len _) (stride_pos _))

#print axioms entries_eq
#print axioms entries_mint
end
end AdaptiveTape.SharedExecution.AstraPredict.Phase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
