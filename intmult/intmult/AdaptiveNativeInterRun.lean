/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch
open NativeCycle

variable {p : ℕ} [Fact p.Prime] {P b S N : ℕ} (hn : P * b * S = N)
  (u : Fin P) (v : Fin S)

/-- Pointwise compatibility of corresponding stages, preserved by the
embedding, extends to the full reversed products (stages applied in list
order). Proved by induction on the right-hand list. -/
theorem reverse_prod_embed_apply
    (L : List (Module.End (ZMod p) (Vec p N)))
    (R : List (Module.End (ZMod p) (Vec p b)))
    (hlen : L.length = R.length)
    (hcompat : ∀ i : ℕ, i < R.length → ∀ y : Vec p b,
      (L[i]?.getD 1) (embed hn u v y) = embed hn u v ((R[i]?.getD 1) y))
    (y : Vec p b) :
    L.reverse.prod (embed hn u v y) = embed hn u v (R.reverse.prod y) := by
  induction R generalizing L y with
  | nil =>
      cases L with
      | nil => simp
      | cons l Ls => simp at hlen
  | cons r Rs ih =>
      cases L with
      | nil => simp at hlen
      | cons l Ls =>
          have h0 := hcompat 0 (by simp) y
          simp only [List.getElem?_cons_zero, Option.getD_some] at h0
          have htail : ∀ i : ℕ, i < Rs.length → ∀ z : Vec p b,
              (Ls[i]?.getD 1) (embed hn u v z) =
                embed hn u v ((Rs[i]?.getD 1) z) := by
            intro i hi z
            have h := hcompat (i + 1) (by simpa using Nat.succ_lt_succ hi) z
            simpa using h
          have ih' := ih (L := Ls) (y := r y) (by simpa using hlen) htail
          simp only [List.reverse_cons, List.prod_append, List.prod_singleton,
            Module.End.mul_apply]
          rw [h0]
          exact ih'

#print axioms reverse_prod_embed_apply

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
