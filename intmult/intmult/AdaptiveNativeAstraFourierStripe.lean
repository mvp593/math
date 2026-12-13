/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchEmbed

/-! A stripe is a contiguous suffix behind one fixed (prefix, clock) pair.
`observe` is a proof device, not an instruction to duplicate a stripe.  It
allows the same typed endomorphisms as the compiled cycle to be used on
both sides of the spectral identity. -/
namespace AdaptiveTape.NativeFourier
open NativeMatch NativeCycle AdaptiveNativeDigitOrdinal
noncomputable section
variable {p P b S M : ℕ} [Fact p.Prime] {K : Type} [Field K]

def stripe (x : Fin (M*S) → K) (r : Fin M) : Fin S → K :=
  fun d => x (finProdFinEquiv (r,d))

def observe (M : ℕ) (t : (Fin S → K) →ₗ[K] K) : Module.End K (Fin (M*S) → K) where
  toFun x z := t (stripe x (finProdFinEquiv.symm z).1)
  map_add' x y := funext fun z => map_add t (stripe x (finProdFinEquiv.symm z).1)
    (stripe y (finProdFinEquiv.symm z).1)
  map_smul' c x := funext fun z => map_smul t c (stripe x (finProdFinEquiv.symm z).1)

theorem observe_at (t : (Fin S → K) →ₗ[K] K) (x : Fin (M*S) → K) (r : Fin M) (d : Fin S) :
    observe M t x (finProdFinEquiv (r,d)) = t (stripe x r) := by
  change t (stripe x (finProdFinEquiv.symm (finProdFinEquiv (r,d))).1) = _
  rw [Equiv.symm_apply_apply]

private theorem embed_at (u u' : Fin P) (i : Fin b) (v d : Fin S) (y : Vec p b) :
    embed rfl u v y (idx u' i d) = if u = u' ∧ v = d then y i else 0 :=
  embed_cast_idx (hn := rfl) (u := u) (u2 := u') (v := v) (v2 := d) y i

private theorem observe_embed (t : (Fin S → ZMod p) →ₗ[ZMod p] ZMod p)
    (u : Fin P) (v : Fin S) (y : Vec p b) :
    observe (P*b) t (embed rfl u v y) = t (Pi.single v 1) • ∑ d, embed rfl u d y := by
  funext z
  obtain ⟨⟨⟨u',i⟩,d⟩,rfl⟩ := idxEquiv.surjective z
  change observe (P*b) t (embed rfl u v y) (finProdFinEquiv (finProdFinEquiv (u',i),d)) =
    (t (Pi.single v 1) • ∑ e, embed rfl u e y) (idx u' i d)
  rw [observe_at,Pi.smul_apply,Finset.sum_apply]
  have h : stripe (embed rfl u v y) (finProdFinEquiv (u',i)) =
      if u = u' then y i • Pi.single v (1 : ZMod p) else 0 := by
    funext e
    change embed rfl u v y (idx u' i e) = _
    rw [embed_at]
    by_cases hu : u = u' <;> by_cases hv : v = e <;>
      simp [hu,hv,Pi.single_apply,Ne.symm,eq_comm]
  simp only [h,embed_at]
  by_cases hu : u = u'
  · simp [hu, mul_comm]
  · simp [hu]

/-- An endomorphism preserving all pure clock embeddings with a common
small matrix commutes with *every* suffix readout on arbitrary banks. -/
theorem observe_commute (hs : 0 < S) (hn : P*b*S = M*S)
    (t : (Fin S → ZMod p) →ₗ[ZMod p] ZMod p)
    (F : Module.End (ZMod p) (Vec p (M*S))) (f : Module.End (ZMod p) (Vec p b))
    (h : ∀ u v y, F (embed hn u v y) = embed hn u v (f y)) (x : Vec p (M*S)) :
    observe M t (F x) = F (observe M t x) := by
  have he := Nat.eq_of_mul_eq_mul_right hs hn
  subst M
  have col (z : Fin (P*b*S)) : observe (P*b) t (F (Pi.single z (x z))) =
      F (observe (P*b) t (Pi.single z (x z))) := by
    obtain ⟨⟨⟨u,i⟩,v⟩,rfl⟩ := idxEquiv.surjective z
    change observe (P*b) t (F (column rfl u i v (x (idx u i v)))) =
      F (observe (P*b) t (column rfl u i v (x (idx u i v))))
    simp only [← embed_single,h,observe_embed,map_smul,map_sum]
  have ex : x = ∑ z, Pi.single z (x z) := by funext z; simp [Finset.sum_apply]
  calc observe (P*b) t (F x) = observe (P*b) t (F (∑ z, Pi.single z (x z))) := by rw [← ex]
    _ = F (observe (P*b) t (∑ z, Pi.single z (x z))) := by
      simp only [map_sum]
      exact Finset.sum_congr rfl (fun z _ => col z)
    _ = _ := by rw [← ex]

#print axioms observe_commute
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
