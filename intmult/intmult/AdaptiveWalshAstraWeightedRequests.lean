/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedService
import AdaptiveWalshAstraWeightedForm
import AdaptiveWalshBlockReplaySolve

/-! Physical stream assembly. Each ordinal carries its own spectral sign.
The two inputs retain their weighted-first order throughout. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open VisitSplice WalshGeneratedPhysical
open private zipFair_ofFn from AdaptiveWalshBlockReplaySolve
noncomputable section
set_option maxHeartbeats 1300000

variable {p : Parent}
abbrev Signs (p : Parent) := Place p → Fin (walshQueryCount p.k) → ZMod 2

def signWord (s : Signs p) (j : Fin (sites p)) : Word :=
  List.ofFn fun t => s ((placeRank p).symm j) t == 1

def signList (s : Signs p) := List.ofFn (signWord s)
def widths (p : Parent) := List.ofFn fun _ : Fin (sites p) => tally p.k

def request (s : Signs p) (u v : p.Bank) (j : Fin (sites p)) : Request :=
  ((p.k,signWord s j),column u ((placeRank p).symm j),column v ((placeRank p).symm j))

def requests (s : Signs p) (u v : p.Bank) := List.ofFn (request s u v)

def replies (part : Bool) (s : Signs p) (u v : p.Bank) :=
  List.ofFn fun j : Fin (sites p) =>
    let a := (placeRank p).symm j
    solve part (s a) u v a

theorem answers (part : Bool) (s : Signs p) (u v : p.Bank) :
    (requests s u v).map (answer part) = replies part s u v := by
  rw [requests,List.map_ofFn]; rfl

abbrev Feed := List Tally × List Word × List WalshMomentSlice × List WalshMomentSlice

def feed (s : Signs p) (u v : p.Bank) : Feed := (widths p,signList s,columns u,columns v)

def pack (z : Feed) : List Packet :=
  zipFair ([],[]) ([],[]) (zipFair [] [] (z.1,z.2.1),zipFair [] [] (z.2.2.1,z.2.2.2))

theorem pack_easy : Easy pack := by
  have k : Easy (fun z : Feed => (z.1,z.2.1)) := by fun_prop
  have b : Easy (fun z : Feed => (z.2.2.1,z.2.2.2)) := by fun_prop
  exact ((k.compose (easy_zip [] [])).pair (b.compose (easy_zip [] []))).compose
    (easy_zip ([],[]) ([],[]))

theorem pack_eq (s : Signs p) (u v : p.Bank) :
    pack (feed s u v) = (requests s u v).map packet := by
  simp only [pack,feed,widths,signList,columns,zipFair_ofFn,requests,List.map_ofFn]
  rfl

theorem size_paired {X Y : Type} [Codec X] [Codec Y] {m : ℕ} (a : Fin m → X) (b : Fin m → Y) :
    size (List.ofFn fun i => (a i,b i)) + 1 = size (List.ofFn a) + size (List.ofFn b) := by
  simp only [size_ofFn_bank,size_prod,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]; omega

theorem pack_size (s : Signs p) (u v : p.Bank) :
    size ((requests s u v).map packet)+6 = size (feed s u v) := by
  rw [← pack_eq]
  simp only [pack,feed,widths,signList,columns,zipFair_ofFn,size_prod]
  rw [← Nat.add_assoc _ 1 5,size_paired]
  have a := size_paired (fun _ : Fin (sites p) => tally p.k) (signWord s)
  have b := size_paired (fun j => column u ((placeRank p).symm j))
    (fun j => column v ((placeRank p).symm j))
  omega

theorem Q_le_R (k : ℕ) : walshQueryCount k ≤ walshShiftCount k := by
  have hq : walshQueryCount k ≤ 2 ^ walshShiftDegree k := Nat.le_pow_clog (by decide) _
  calc
    _ ≤ (2 ^ walshShiftDegree k) ^ 1 := by simpa using hq
    _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
      Nat.pow_le_pow_right (Nat.two_pow_pos _) (walshShiftMoment_pos k)

theorem sites_limits (p : Parent) :
    sites p * walshQueryCount p.k ≤ p.volume ∧ sites p * p.k ≤ p.volume := by
  have e := site_volume p
  have hm := Nat.le_mul_of_pos_left (sites p*(384*p.k+24)) (physical_positive p).2.1
  have hr := Nat.mul_le_mul_left (walshShiftCount p.k)
    (Nat.le_mul_of_pos_right (sites p) (by omega : 0 < 384*p.k+24))
  have h₁ := Nat.mul_le_mul_left (sites p) (Q_le_R p.k)
  have h₂ := Nat.mul_le_mul_left (sites p) (show p.k ≤ 384*p.k+24 by omega)
  rw [Nat.mul_comm (sites p) (walshShiftCount p.k)] at h₁
  omega

theorem sign_size (s : Signs p) : size (signList s) ≤ 5*p.volume := by
  have hm := (vol_dims p).2.2.1
  have hv := (vol_dims p).2.1
  have h := (sites_limits p).1
  have hw (j : Fin (sites p)) : size (signWord s j) = 2*walshQueryCount p.k+1 := by
    rw [size_word,signWord,List.length_ofFn]
  rw [signList,size_ofFn_bank]
  simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_add,Nat.mul_left_comm (sites p) 2,Nat.mul_one]; omega

theorem widths_size (p : Parent) : size (widths p) ≤ 5*p.volume ∧
    (sites p+1)*size (tally p.k) ≤ 6*p.volume := by
  have hm := (vol_dims p).2.2.1
  have hv := (vol_dims p).2.1
  have h := (sites_limits p).2
  have hk := (seed_size p).2.2.2.2.1
  simp only [widths,size_ofFn_bank,size_tally,tally_length,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  rw [Nat.add_mul (sites p),Nat.one_mul,Nat.mul_add,Nat.mul_left_comm (sites p) 2,Nat.mul_one]; omega

theorem feed_size (s : Signs p) (u v : p.Bank) : size (feed s u v) ≤ 19*p.volume := by
  have ht := (widths_size p).1
  have hs := sign_size s
  have hu := columns_size u
  have hv := columns_size v
  have hp := (vol_dims p).2.1
  simp only [feed,size_prod]; omega

#print axioms pack_eq
#print axioms pack_size
#print axioms feed_size
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
