/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeTileBroadcast
import AdaptiveNativeTileBound
import AdaptiveNativePairedValue

/-! The tape ABI for an enabled pair has no table of clock states. Only the
selected digit indices are broadcast, once per prefix. -/
namespace AdaptiveTape.NativePairStage
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeDigitTile NativeTileBroadcast NativeTileBound NativeTileSizes NativeLiveFieldStep
noncomputable section

structure Job where
  P : ℕ
  b : ℕ
  S : ℕ
  k : ℕ
  w : ℕ
  h1 : Fin b
  h2 : Fin b
  pos : 0 < S
  p : Word
  a : Word
  dst : List (List Word)
  tiles : List Tile
  hp : p.length ≤ w
  ha : a.length ≤ w
  hd : dst.length = P*b*S
  hdst : ∀ r ∈ dst, RecordBound k w r
  htiles : BankBound P b S k w tiles
  prefixes : tiles.length = P
  digits : ∀ t ∈ tiles, t.length = b
  blocks : ∀ t ∈ tiles, ∀ d ∈ t, d.length = S

namespace Job
variable (j : Job)
abbrev n := j.P*j.b*j.S
abbrev base := j.b+j.k+j.w+2
def meter (d : ℕ) := (j.n+1)*j.base^d
def args : TileBank := ((tally j.h1.val,tally j.h2.val),j.tiles)
def side := (j.p,j.a,j.dst)
def aligned := (j.tiles.map (fun t => tile (j.args.1,t))).flatten.flatten
def field : LiveFieldStreamInput := (j.p,j.a,j.dst,j.aligned,[])
def result := liveFieldStream j.field

def data := tile_bankBound_and_budget (h1 := j.h1) (h2 := j.h2) j.pos j.htiles j.digits j.blocks

theorem side_size : size j.side ≤ 16*j.meter 2 := by
  have hd := size_list_le_length_add j.dst (fun r hr => record_size_le (j.hdst r hr))
  have hsq : (j.k+j.w+2)^2 ≤ j.base^2 := Nat.pow_le_pow_left (by unfold base; omega) _
  have hd' := Nat.mul_le_mul_left j.dst.length (Nat.mul_le_mul_left 3 hsq)
  have hp : 1 ≤ j.base^2 := Nat.pow_pos (by unfold base; omega)
  have hw : j.w ≤ j.base^2 := (show j.w ≤ j.k+j.w+2 by omega).trans
    ((sq_le_sq_add j.k j.w).trans hsq)
  have hh := Nat.mul_le_mul_left j.dst.length hp
  have h1 := j.hp
  have h2 := j.ha
  simp only [side,size_prod,NativeFieldRowRate.wordSize_eq,meter,show j.n = j.dst.length from j.hd.symm]
  rw [Nat.succ_mul j.dst.length]
  simp only [Nat.mul_left_comm j.dst.length 3] at hd hd'
  omega

theorem aligned_size : size j.aligned ≤ 20*j.meter 2 := by
  have hb : 0 < j.b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.h1.isLt
  refine (flat_records_size_le hb j.pos j.data.1).trans ?_
  unfold meter; rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold base; omega) _)

end Job

abbrev Mid := (Word × Word × List (List Word)) × List (List Word)
def pack (q : Mid) : LiveFieldStreamInput := (q.1.1,q.1.2.1,q.1.2.2,q.2,[])

theorem pack_easy : Easy pack := by
  unfold pack
  exact (Easy.fst.compose Easy.fst).pair (((Easy.fst.compose Easy.snd).compose Easy.fst).pair
    (((Easy.fst.compose Easy.snd).compose Easy.snd).pair (Easy.snd.pair (Easy.const []))))

theorem prepare : BoundedTask (fun j : Job => j.meter 2) (fun j => j.meter 2)
    (fun j => send (j.side,j.args)) (fun j => send j.field) := by
  obtain ⟨C,hC⟩ := tileBroadcast_bounded tile_easy
  have t := ((hC 0 0 []).on Job.args).right (fun j => send j.side)
  have f := BoundedTask.of_time (pack_easy.on (fun j : Job => (j.side,j.aligned)))
  refine (t.compose f).bound (50*C+100) (50*C+100) ?_ ?_ <;> intro j <;>
    have hs := j.side_size <;> have ha := j.aligned_size <;>
    have h : C*(size j.tiles+(j.tiles.length+1)*size j.args.1+1) ≤ 50*C*j.meter 2 := by
      rw [Nat.mul_comm 50 C,Nat.mul_assoc]
      exact Nat.mul_le_mul_left C (by simpa only [Job.args,Job.meter,Job.n,Job.base,Nat.mul_assoc] using j.data.2.2)
  · change size j.side + C*(size j.tiles+(j.tiles.length+1)*size j.args.1+1) +
      size (j.side,j.aligned) + 1 ≤ _
    simp only [size_prod,Nat.mul_succ (50*C+100),Nat.add_mul (50*C) 100] at hs h ⊢; omega
  · change max (C*(size j.tiles+(j.tiles.length+1)*size j.args.1+1)+size j.side)
      (size (j.side,j.aligned)+size (j.side,j.aligned))+1 ≤ _
    simp only [size_prod,Nat.mul_succ (50*C+100),Nat.add_mul (50*C) 100] at hs h ⊢; omega

#print axioms prepare
end
end AdaptiveTape.NativePairStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
