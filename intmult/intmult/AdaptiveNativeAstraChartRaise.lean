/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.BoundedBranch

/-! Put an existing open query under one extra recursion binder, without
capturing its call to the real parent. Work, arena, and stack are unchanged.
Calls to the old scope still run with the *old* continuation environment. -/
namespace AdaptiveTape.NativeAstraChart.Binder
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
variable {A : Type}

def lift (d : ℕ) (p : Prog A) : Prog A := match p with
  | .pass => .pass
  | .push i x => .push i x
  | .pop i => .pop i
  | .look i c => .look i (fun x => lift d (c x))
  | .join c e => .join (lift d c) (lift d e)
  | .tie c => .tie (lift (d+1) c)
  | .again k => .again (if k < d then k else k+1)

inductive More : Scope A → Scope A → ℕ → Prop
  | extra (Γ : Scope A) (x : Prog A) : More Γ (x::Γ) 0
  | add {Γ Δ d} (c : Prog A) (h : More Γ Δ d) : More (c::Γ) (lift (d+1) c::Δ) (d+1)

variable {Γ Δ : Scope A} {k d : ℕ} {c : Prog A}

theorem More.outer (h : More Γ Δ d) (hk : d ≤ k) :
    Δ[k+1]? = Γ[k]? ∧ Δ.drop (k+1) = Γ.drop k := by
  induction h generalizing k with
  | extra => simp
  | add c h ih =>
    cases k with
    | zero => omega
    | succ k => simpa using ih (k := k) (by omega)

theorem More.inner (h : More Γ Δ d) (hk : k < d) (hc : Γ[k]? = some c) :
    Δ[k]? = some (lift (d-k) c) ∧ More (Γ.drop k) (Δ.drop k) (d-k) := by
  induction h generalizing k with
  | extra => omega
  | add x h ih =>
    cases k with
    | zero =>
      simp at hc; subst x
      exact ⟨rfl,.add c h⟩
    | succ k => simpa using ih (k := k) (by omega) (by simpa using hc)

variable {r s : Reg A} {n cap dep : ℕ}

theorem lift_run (g : Prog.Run Γ c r n s) (h : More Γ Δ d) : Prog.Run Δ (lift d c) r n s := by
  induction g generalizing d Δ with
  | pass => exact .pass
  | push => exact .push
  | pop => exact .pop
  | look _ ih => exact .look (ih h)
  | join _ _ ih jh => exact .join (ih h) (jh h)
  | tie _ ih => exact .tie (ih (.add _ h))
  | @again Γ i c r n s look child ih =>
    rw [lift]
    split
    next hi =>
      obtain ⟨look',h'⟩ := h.inner hi look
      exact .again look' (ih h')
    next hi =>
      obtain ⟨he,hdrop⟩ := h.outer (Nat.le_of_not_lt hi)
      exact .again (he.trans look) (by rw [hdrop]; exact child)

theorem lift_bounded (g : BoundedRun cap dep Γ c r n s) (h : More Γ Δ d) :
    BoundedRun cap dep Δ (lift d c) r n s := by
  induction g generalizing d Δ with
  | clock run data ret => exact .clock (lift_run run h) data ret
  | pass data => exact .pass data
  | push data => exact .push data
  | pop data => exact .pop data
  | look _ ih => exact .look (ih h)
  | join _ _ res ih jh => exact .join (ih h) (jh h) res
  | tie _ ih => exact .tie (ih (.add _ h))
  | @again depth Γ i c r n s look child ih =>
    rw [lift]
    split
    next hi =>
      obtain ⟨look',h'⟩ := h.inner hi look
      exact .again look' (ih h')
    next hi =>
      obtain ⟨he,hdrop⟩ := h.outer (Nat.le_of_not_lt hi)
      exact .again (he.trans look) (by rw [hdrop]; exact child)

theorem under {env : Env} {p : Cmd} {x y : Deck} (q : Cmd)
    (h : BoundedFits env p x y n cap dep) : BoundedFits (q::env) (lift 0 p) x y n cap dep := by
  obtain ⟨t,ht,hr⟩ := h
  exact ⟨t,ht,lift_bounded hr (.extra _ _)⟩

#print axioms under
end AdaptiveTape.NativeAstraChart.Binder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
