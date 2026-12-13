/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedBatch
import AdaptiveWalshSpectralBank

/-! Generate the entire bank of solver signs at arbitrary positive level.
There is one address scan, followed by physical slab and suffix expansion;
the ordinal convention agrees with `placeRank` even at nontrivial suffix. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode KernelPass Space
open VisitSplice WalshGeneratedPhysical
open private arity_pos inner_eq from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

variable {p : Parent}

def nodeSigns (p : Parent) : Signs p := fun a => walshGeneratedNodeSign a.2.1

def signIndex (p : Parent) : WalshSpectralBankIndex :=
  (⟨walshQueryCount p.k,by unfold walshQueryCount; positivity⟩,
    2*walshHalfLabels p.k*2^walshAlphabetExponent p.k,H p.k p.s,())

private theorem decode {a h : ℕ} (ha : 0 < a) (z : Addr a h) :
    let e := Nat.sub_add_cancel ha
    let y := (Equiv.cast (congrArg (fun d => Addr d h) e.symm)) z
    (fun c j => KernelScaleLayout.address (a-1) h (KernelScaleLayout.rank y).val c (Fin.cast e.symm j)) = z := by
  cases a with
  | zero => omega
  | succ a =>
    change (fun c j => KernelScaleLayout.address a h (KernelScaleLayout.rank z).val c j) = z
    rw [KernelScaleLayout.address_rank]

theorem sign_address (p : Parent) (z : Addr (A p.k) (H p.k p.s)) :
    walshSpectralOrdinal (signIndex p) (active p.k p.s z).val = z :=
  decode (arity_pos p.k) z

theorem sign_cells (p : Parent) : cells p = 2^walshSpectralBankBits (signIndex p)*p.s.suff :=
  inner_eq p.k p.s p.hl

theorem sign_rank (a : Place p) :
    (placeRank p a).val / p.s.suff % 2^walshSpectralBankBits (signIndex p) =
      (active p.k p.s a.2.1).val := by
  let g : Fin (slabs p) := finProdFinEquiv (a.1.1,label p.k a.1.2)
  let m := 2^walshSpectralBankBits (signIndex p)
  have he : (placeRank p a).val =
      (g.val*m+(active p.k p.s a.2.1).val)*p.s.suff + a.2.2.val := by
    change (cell p.k p.s p.hl (a.2.1,a.2.2)).val + cells p*g.val = _
    rw [cell_val,sign_cells]
    unfold m; ring
  rw [he,Nat.mul_comm _ p.s.suff,Nat.mul_add_div p.s.suff_pos,
    Nat.div_eq_of_lt a.2.2.isLt,Nat.add_zero]
  exact Nat.mul_add_mod_of_lt (active p.k p.s a.2.1).isLt

theorem sign_ordinal (j : Fin (sites p)) :
    walshSpectralOrdinalWord (signIndex p) (j.val / p.s.suff % 2^walshSpectralBankBits (signIndex p)) =
      signWord (nodeSigns p) j := by
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [sign_rank,walshSpectralOrdinalWord,sign_address,signWord,Equiv.symm_apply_apply]
  rfl

theorem signs_expanded (p : Parent) :
    (List.range (slabs p*(2^walshSpectralBankBits (signIndex p)*p.s.suff))).map
      (fun n => walshSpectralOrdinalWord (signIndex p) (n/p.s.suff%2^walshSpectralBankBits (signIndex p))) =
      signList (nodeSigns p) := by
  rw [← sign_cells]
  apply List.ext_getElem
  · simp [signList,sites]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,signList,List.getElem_ofFn]
    exact sign_ordinal (p := p) ⟨i,by simpa [signList] using hj⟩

abbrev spectators (p : Parent) := (tally (slabs p),tally p.s.suff)
abbrev signInput (p : Parent) := (spectators p,walshSpectralBankHeader (signIndex p))

def activePrice (C d K : ℕ) (p : Parent) :=
  let i := signIndex p
  2^walshSpectralBankBits i * (walshSpectralFlatBudget C d (walshSpectralBankArity i)
    (2*i.2.2.1) + K*(size (walshSpectralBankHeader i)+1))

theorem expansion_size (p : Parent) :
    size (spectators p) ≤ 7*p.volume ∧
    slabs p*p.s.suff*size (walshSpectralActiveBank (signIndex p)) ≤ 5*p.volume := by
  let m := 2^walshSpectralBankBits (signIndex p)
  have hpm : 0 < m := Nat.two_pow_pos _
  have hm := (vol_dims p).2.2.1
  have hv := (vol_dims p).2.1
  have hc : slabs p*p.s.suff*m = sites p := by rw [sites,sign_cells]; unfold m; ring
  have hg := (physical_positive p).1
  have hl := Nat.le_mul_of_pos_right (slabs p*p.s.suff) hpm
  have hs := Nat.le_mul_of_pos_right (slabs p) p.s.suff_pos
  have ht := Nat.le_mul_of_pos_left p.s.suff hg
  constructor
  · simp only [spectators,size_prod,size_tally,tally_length]; omega
  · have e : size (walshSpectralActiveBank (signIndex p)) = m*(2*walshQueryCount p.k+2)+1 := by
      have hh : walshSpectralActiveBank (signIndex p) = List.ofFn
          (fun j : Fin m => walshSpectralOrdinalWord (signIndex p) j.val) := by
        apply List.ext_getElem <;> simp [walshSpectralActiveBank,m]
      rw [hh,size_ofFn_bank]
      have hh' (j : Fin m) : size (walshSpectralOrdinalWord (signIndex p) j.val) = 2*walshQueryCount p.k+1 := by
        rw [size_word,walshSpectralOrdinalWord,List.length_ofFn]; rfl
      simp only [hh',Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
    have h := (sites_limits p).1
    rw [e,Nat.mul_add _ _ 1,Nat.mul_one,← Nat.mul_assoc,hc,Nat.mul_add,
      Nat.mul_left_comm (sites p) 2]
    omega

theorem signs_task : ∃ C d K : ℕ,
    let t (p : Parent) := activePrice C d K p + p.volume
    BoundedTask t t (fun p => send (signInput p)) (fun p => send (signList (nodeSigns p))) := by
  obtain ⟨C,d,K,bank⟩ := walshSpectralActiveBank_bounded
  refine ⟨C,d,K,?_⟩
  intro t
  let ix (p : Parent) : WalshSpectralBankIndex × {p : ℕ // 0 < p} × {b : ℕ // 0 < b} :=
    (signIndex p,⟨slabs p,(physical_positive p).1⟩,⟨p.s.suff,p.s.suff_pos⟩)
  have init := (bank.on signIndex).right (fun p => send (spectators p))
  have run := init.compose (walshSpectralActiveBank_expand_bounded.on ix)
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (signs_expanded p))).bound 14 20 ?_ ?_
  all_goals
    intro p
    obtain ⟨hs,he⟩ := expansion_size p
    have hv := (vol_dims p).2.1
    have ht := Nat.le_mul_of_pos_left (size (walshSpectralActiveBank (signIndex p)))
      (Nat.mul_pos (physical_positive p).1 p.s.suff_pos)
    have hw : size (spectators p,walshSpectralActiveBank (signIndex p)) =
        size (spectators p)+size (walshSpectralActiveBank (signIndex p))+1 := size_prod _
    unfold t
  · change size (spectators p)+activePrice C d K p +
      slabs p*p.s.suff*size (walshSpectralActiveBank (signIndex p))+1 ≤ _
    omega
  · change max (activePrice C d K p+size (spectators p))
      (size (spectators p,walshSpectralActiveBank (signIndex p)) +
        slabs p*p.s.suff*size (walshSpectralActiveBank (signIndex p)))+1 ≤ _
    omega

#print axioms sign_address
#print axioms sign_ordinal
#print axioms signs_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
