/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriDose
import AdaptiveNativeAstraTriSign

/-! Exact whole-tape pullback by a finite permutation, simultaneously for
all gate addresses and all spectators. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code
open AstraMint AstraPivot
noncomputable section
variable {A : Type} {p k f m G S N : ℕ}

def addrEquiv (t : Gate p k (2^f) m) : Equiv.Perm (Addr p k (2^f) m) where
  toFun := t.step
  invFun := t.undo.step
  left_inv := Gate.step_undo t
  right_inv := by
    have e : t.undo.undo = t := by cases t <;> simp [Gate.undo]
    intro x; simpa only [e] using Gate.step_undo t.undo x

def pullback (h : Capacity p k f m G S = N) (t : Gate p k (2^f) m) : Equiv.Perm (Fin N) :=
  (layout h).symm.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (addrEquiv t))).trans (layout h))

theorem at_loc (h : Capacity p k f m G S = N) (t : Gate p k (2^f) m)
    (g : Fin G) (s : Fin S) (z : Addr p k (2^f) m) :
    pullback h t (loc h g s z) = loc h g s (t.step z) := by
  change pullback h t (layout h (g,s,z)) = _
  rw [pullback,Equiv.trans_apply,Equiv.symm_apply_apply]; rfl

theorem exact_list (h : Capacity p k f m G S = N) (t : Gate p k (2^f) m)
    (x : Fin N → A) (y : List A) (len : y.length=N)
    (reads : ∀ g s z, y[(loc h g s z).val]? = some (x (loc h g s (t.step z)))) :
    y = List.ofFn (x ∘ pullback h t) := by
  apply List.ext_getElem
  · rw [len,List.length_ofFn]
  intro j hj hk
  obtain ⟨g,s,z,e⟩ := loc_surj h ⟨j,hj.trans_eq len⟩
  have r : y[j]? = some (x (loc h g s (t.step z))) := by
    have u : j = (loc h g s z).val := congrArg Fin.val e
    rw [u,reads]
  rw [List.getElem?_eq_getElem hj] at r
  rw [List.getElem_ofFn,Function.comp_apply,Option.some.inj r,e,at_loc]

variable [Codec A]

theorem Job.whole : Fast (Job.R (A := A)) Job.N Job.input
    (fun i => List.ofFn (i.x ∘ pullback i.h i.gate)) :=
  Job.run.eq fun i => exact_list i.h i.gate i.x i.output i.length i.read

theorem Dose.whole : Fast (Dose.R (A := A)) Dose.N Dose.input
    (fun i => List.ofFn (i.x ∘ pullback i.h i.gate)) :=
  Dose.run.eq fun i => exact_list i.h i.gate i.x i.output i.length i.read

#print axioms at_loc
#print axioms Job.whole
#print axioms Dose.whole
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
