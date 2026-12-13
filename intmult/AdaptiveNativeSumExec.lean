/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSumRun
import AdaptiveNativeSumSem

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section
set_option maxHeartbeats 1600000

structure Program where
  l : Limits
  u : ℕ
  paths : List (List {c // Legal l c})
  short : ∀ p ∈ paths, p.length ≤ u
  x : Buffer
  full : Full l x
  wide : 1 ≤ l.w

namespace Program
variable (a : Program)

def raw := a.paths.map fun p => p.map Subtype.val

def wire := (a.raw,a.l.p,a.x)

def input : TermInAll :=
  ⟨((a.l,a.u),a.raw,a.l.p,a.x,zeroLike a.x),
    fun _ hp => by
      obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
      exact ⟨by rw [List.length_map]; exact a.short p hmem, legal_map_val⟩,
    rfl,a.full,full_zeroLike a.full,a.wide⟩

def result := runStages contribute a.raw (a.l.p,a.x,zeroLike a.x)

def out := a.result.2.2

theorem valid : ready a.l a.result := ready_runStages_contribute a.paths
  ⟨rfl,a.full,full_zeroLike a.full,a.wide⟩

theorem out_full : Full a.l a.out := a.valid.2.2.1

def charge (d : ℕ) := (a.paths.length+1)^2 * (a.u+1)^2 * price d a.l

theorem exact {M : ℕ} [Fact M.Prime] (hm : M = value a.l.p) {t : ℕ} (ht : t < a.l.k) :
    readFlat M a.out a.out_full.len t =
      (a.paths.map fun p => runOperators (M := M) t p (readFlat M a.x a.full.len t)).sum :=
  runStages_contribute_readFlat_zeroLike a.paths a.full a.wide ht hm a.out_full.len

theorem sizes {d : ℕ} (hd : 2 ≤ d) : size a.wire ≤ 3000 * a.charge d ∧
    size a.result ≤ 1000 * a.charge d := by
  let c := (a.u+1)^2 * price d a.l
  have h1 : 0 < c := Nat.mul_pos (by positivity) (price_pos _ _)
  have h2 : (a.raw.length+1)*c ≤ a.charge d := by
    unfold raw charge; rw [List.length_map,Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hc := Nat.le_mul_of_pos_left c (Nat.succ_pos a.raw.length)
  have h3 : a.raw.length+1 ≤ (a.raw.length+1)*c := Nat.le_mul_of_pos_right _ h1
  have h4 : size a.raw ≤ a.raw.length+1+a.raw.length*(1000*c) :=
    size_list_le_length_add _ (fun p hp => path_size_le hd a.l a.u (a.input.2.1 p hp).1 (a.input.2.1 p hp).2)
  have h5 : size (a.l.p,a.x,zeroLike a.x) ≤ 1000*c :=
    termState_size_le hd a.l a.u a.input.2.2
  have h6 : size a.result ≤ 1000*c := termState_size_le hd a.l a.u a.valid
  rw [Nat.mul_left_comm _ 1000] at h4
  rw [Nat.add_mul,one_mul] at h2 h3
  rw [size_prod, size_prod (a.x,zeroLike a.x)] at h5
  unfold wire; rw [size_prod,size_prod (a.l.p,a.x)]; dsimp only at h5 ⊢; constructor <;> omega

theorem task : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun a : Program => a.charge d) (fun a : Program => a.charge d)
    (fun a => send a.wire) (fun a => send a.out) := by
  obtain ⟨d,hd,H⟩ := sum_task
  have pre : Easy (fun z : List (List Control) × Word × Buffer =>
      (z.1,z.2.1,initTerms z.2.2)) := Easy.fst.pair ((Easy.snd.compose Easy.fst).pair
        ((Easy.snd.compose Easy.snd).compose initTerms_easy))
  have post : Easy (fun s : Banks => s.2.2) := Easy.snd.compose Easy.snd
  have h (a : Program) : termsDue d a.input = a.charge d := by
    simp only [termsDue,input,raw,List.length_map,charge]
  have run : BoundedTask (fun a : Program => a.charge d) (fun a : Program => a.charge d)
      (fun a => send a.input.1.2) (fun a => send a.result) :=
    (H.on input).conform h h (fun _ => rfl) (fun _ => rfl)
  have start := BoundedTask.of_time (pre.on wire)
  have stop := BoundedTask.of_time (post.on result)
  refine ⟨d,hd,((start.compose run).compose stop).bound 10000 10000 ?_ ?_⟩
  · intro a; have := a.sizes hd; omega
  · intro a; have := a.sizes hd
    change max (max (size a.wire + size a.wire) (a.charge d)) (size a.result + size a.result) + 1 ≤ _
    omega

#print axioms task
#print axioms exact
end Program
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
