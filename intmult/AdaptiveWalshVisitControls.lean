/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCost
import OAI.Computability.NearSquareRoot.PhysicalWalshMint

/-! Produce the physical role cut rulers from the compact wire and the
current film instruction. No large tally is part of the instruction. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Site
open OAI.Computability.IntegerMultiplication Code Staff Strip Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical

noncomputable section

def key (p : Site) := ((tally (W p.k),tally p.visit.2.2.val), Header.wire (A p.k) p.s)

def regime : Regime Site := ⟨size ∘ key,send ∘ key,Dom.base _⟩

theorem controls_mint : Mint regime controls := by
  have data : regime.Has key := regime.self
  have width : Realizes regime (fun p => W p.k) := data.ez (Easy.fst.compose Easy.fst)
  have lane : Realizes regime (fun p => p.visit.2.2.val) := data.ez (Easy.fst.compose Easy.snd)
  have wire : regime.Has (fun p => Header.wire (A p.k) p.s) := data.ez Easy.snd
  have pref : Figure regime (fun p => p.s.pref) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun p => Header.binary_value p.s.pref⟩
  have suff : Figure regime (fun p => p.s.suff) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun p => Header.binary_value p.s.suff⟩
  have active : Realizes regime (fun p => grow (A p.k) p.s.level) :=
    wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have gs : Figure regime G := (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken width))
  have span : Figure regime R := ((Figure.natural 2).repeated active).multiplied suff
  have off : Figure regime offset := (Figure.of_spoken lane).multiplied span
  have total : Figure regime D := (Figure.of_spoken width).multiplied span
  have used := off.added span
  have full := used.added (total.subtracted used)
  exact (Mint.tally gs).pair ((Mint.tally full).pair ((Mint.tally off).pair (Mint.tally span)))

theorem controls_size (p : Site) : size p.controls ≤ p.payload := by
  have hr : 0 < p.R := Nat.mul_pos (Nat.two_pow_pos _) p.s.suff_pos
  have hg : 0 < p.G := Nat.zero_lt_one.trans_le (Nat.le_max_left ..)
  have ho := p.offset_le
  have hd : 0 < p.D := by omega
  have h1 : p.G ≤ p.M := p.parent_size.symm ▸ Nat.le_mul_of_pos_right _ hd
  have h2 : p.D ≤ p.M := p.parent_size.symm ▸ Nat.le_mul_of_pos_left _ hg
  have h3 := Nat.mul_le_mul_left p.M (show 24 ≤ 384*p.k+24 by omega)
  simp only [controls,cut,size_prod,size_tally,tally_length,payload]; omega

def localClock (d C : ℕ) (p : Site) := C * (size p.key + 1)^d + p.payload

theorem controls_bounded : ∃ d C, BoundedTask (localClock d C) (localClock d C)
    (send ∘ key) (send ∘ controls) := by
  obtain ⟨d,C,h⟩ := controls_mint.bounded
  exact ⟨d,C,h.mono (fun p => Nat.add_le_add_left (controls_size p) _)
    (fun p => Nat.add_le_add_left (controls_size p) _)⟩

/-- Compact descriptor and one physical parent bank to parked data and
precisely the child request row. One fixed command for all legal sites. -/
theorem dispatch_row : ∃ d C, ∀ {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → Record (q i).k),
    let cost i := localClock d C (q i)
    BoundedTask cost cost
      (fun i => send ((q i).key,List.ofFn (Dusk.mark ∘ x i)))
      (fun i => send ((q i).saved (Dusk.mark ∘ x i),List.ofFn (Dusk.mark ∘ (x i ∘ (q i).emb)))) := by
  obtain ⟨d,C,h⟩ := controls_bounded
  refine ⟨d,C,?_⟩
  intro I q x cost
  let marks (i : I) := List.ofFn (Dusk.mark ∘ x i)
  have markSize (i : I) : size (marks i) ≤ (q i).payload := by
    exact PhysicalWalshBank.size_rows_le (Dusk.mark ∘ x i) (384*(q i).k+23)
      (fun j => (record_size _ _).le)
  have r := ((h.on q).left (fun i => send (marks i))).compose
    (extract_bank q (fun i => Dusk.mark ∘ x i))
  have small (i : I) : (q i).payload ≤ cost i := Nat.le_add_left ..
  refine r.bound 3 3 ?_ ?_
  · intro i
    change cost i + (q i).volume (Dusk.mark ∘ x i) + 1 ≤ _
    have := small i; have := (q i).extract_cost (x i); omega
  · intro i
    change max (cost i + size (marks i)) ((q i).volume (Dusk.mark ∘ x i)) + 1 ≤ _
    have := small i; have := markSize i; have := (q i).extract_cost (x i); omega

#print axioms controls_mint
#print axioms dispatch_row
end
end AdaptiveTape.SharedExecution.VisitSplice.Site
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
