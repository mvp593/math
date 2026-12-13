/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedMint

/-! The physical control census fits the parent volume, even for the
first positive-level parent immediately above terminal cells. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits Staff Strip Carry
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalsh Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
open private mint_wire_size_compact from AdaptiveWalshVisitWireMint
noncomputable section
set_option maxHeartbeats 1000000

structure WireReady (cut : ℕ) (p : Parent) : Prop where
  large : cut ≤ p.k
  width : p.s.w = componentBits p.k
  lo : 2^(p.k/2) ≤ extent p
  hi : extent p ≤ 2^(2*p.k)

variable {p : Parent}

theorem rulers_size (p : Parent) (hs : size (walshSpectralBankHeader (signIndex p)) ≤ p.volume) :
    size (rulers p) ≤ 50*p.volume := by
  have hs₁ := (expansion_size p).1
  have hs₂ : size (signInput p) ≤ 9*p.volume := by
    have h : size (signInput p) = size (spectators p) + size (walshSpectralBankHeader (signIndex p)) + 1 := size_prod _
    have hv := (vol_dims p).2.1
    omega
  obtain ⟨_,hp,hm,hr,hc,_⟩ := vol_dims p
  have hg := (physical_positive p).1
  have hi := (physical_positive p).2.2
  have ht : slabs p ≤ sites p := Nat.le_mul_of_pos_right _ hi
  have hh : cells p ≤ sites p := Nat.le_mul_of_pos_left _ hg
  have he := dimensions p
  have h₁ := Nat.le_mul_of_pos_right (slabs p*walshShiftCount p.k) hi
  have h₂ := Nat.le_mul_of_pos_right (extent p) (show 0 < 384*p.k+24 by omega)
  have h₃ : extent p*(384*p.k+24)+1 = p.volume := rfl
  have hs₃ := (seed_size p).2.1
  have h := seed_controls p
  have e : size (rulers p) = size (seedInput p) + size (tally p.k) +
      size (tally (walshRepairChecks p.k)) + size (tally (padding p)) +
      size (tally (walshShiftCount p.k)) + size (tally (slabs p)) +
      size (tally (slabs p * walshShiftCount p.k)) + size (tally (cells p)) + size (signInput p) + 8 := by
    simp only [rulers,size_prod]; ring
  simp only [size_tally,tally_length] at e h hs₃
  omega

theorem rulers_threshold : ∃ cut : ℕ,
    (∀ p, WireReady cut p → size (wire p) ≤ p.volume ∧ size (rulers p) ≤ 50*p.volume) ∧
    (∀ {I : Type} (P : I → Parent), (∀ i, WireReady cut (P i)) →
      BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
        (fun i => send (wire (P i))) (fun i => send (rulers (P i)))) := by
  obtain ⟨d,C,h⟩ := rulers_mint.bounded
  obtain ⟨e,D,he⟩ := Regime.Small.extent mint_sign_header
  obtain ⟨k₁,h₁⟩ := eventually_atTop.mp (eventually_poly_compactBound_le_pow_half C d)
  obtain ⟨k₂,h₂⟩ := eventually_atTop.mp (eventually_poly_compactBound_le_pow_half D e)
  obtain ⟨k₃,h₃⟩ := eventually_atTop.mp (eventually_poly_compactBound_le_pow_half 1 1)
  let cut := max k₁ (max k₂ k₃)
  have ok (p : Parent) (hp : WireReady cut p) :
      (size (wire p) ≤ p.volume ∧ size (rulers p) ≤ 50*p.volume) ∧
      C*(compactBound p.k+1)^d ≤ p.volume := by
    let i : MintIdx := ⟨p,hp.width,hp.hi⟩
    have hv : 2^(p.k/2) ≤ p.volume := hp.lo.trans
      ((Nat.le_mul_of_pos_right (extent p) (by omega : 0 < 384*p.k+24)).trans (Nat.le_succ _))
    have hk := hp.large
    unfold cut at hk
    have hw := h₃ p.k (by omega)
    rw [pow_one,one_mul] at hw
    exact ⟨⟨(mint_wire_size_compact i).trans ((Nat.le_succ _).trans (hw.trans hv)),
      rulers_size p ((he i).trans ((h₂ p.k (by omega)).trans hv))⟩,(h₁ p.k (by omega)).trans hv⟩
  refine ⟨cut,fun p hp => (ok p hp).1,?_⟩
  intro I P hP
  let q (i : I) : MintIdx := ⟨P i,(hP i).width,(hP i).hi⟩
  refine (h.on q).bound 52 52 ?_ ?_ <;> intro i
  all_goals
    have hi := ok (P i) (hP i)
    change C*(compactBound (P i).k+1)^d + size (rulers (P i)) + 1 ≤ _
    omega

/-- Reuse a generated set of rulers to attach physical controls, paying
only one scan over the bank and the returned rulers. -/
structure Minted (cut : ℕ) : Prop where
  sizes : ∀ p, WireReady cut p → size (wire p) ≤ p.volume ∧ size (rulers p) ≤ 50*p.volume
  task : ∀ {I : Type} (P : I → Parent), (∀ i, WireReady cut (P i)) →
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (wire (P i))) (fun i => send (rulers (P i)))

theorem minted_exists : ∃ cut, Minted cut := by
  obtain ⟨cut,hsize,h⟩ := rulers_threshold
  exact ⟨cut,hsize,h⟩

theorem Minted.apply {I X Y : Type} [Codec X] [Codec Y] {cut : ℕ}
    (m : Minted cut) (P : I → Parent) (hP : ∀ i, WireReady cut (P i))
    (x : I → X) (hx : ∀ i, size (x i) ≤ 4*(P i).volume) (f : Rulers × X → Y) (hf : Easy f) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (wire (P i),x i)) (fun i => send (f (rulers (P i),x i))) := by
  have a := (m.task P hP).left (fun i => send (x i))
  have b := (BoundedTask.of_time hf).on (fun i => (rulers (P i),x i))
  refine (a.compose b).bound 60 112 ?_ ?_
  all_goals
    intro i
    have h := (m.sizes _ (hP i)).2
    have hu := hx i
    have hv := (vol_dims (P i)).2.1
    have he : size (rulers (P i),x i) = size (rulers (P i))+size (x i)+1 := size_prod _
  · change (P i).volume + size (rulers (P i),x i) + 1 ≤ _
    omega
  · change max ((P i).volume + size (x i)) (size (rulers (P i),x i)+size (rulers (P i),x i))+1 ≤ _
    omega

#print axioms rulers_threshold
#print axioms minted_exists
#print axioms Minted.apply
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
