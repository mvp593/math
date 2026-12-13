/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSwaps
import AdaptiveNativeAstraChartOrdinal

/-! Arithmetic of disjoint crossed exchanges at arbitrary (not necessarily
binary) prefix, inter-slot spacer, gap, suffix and payload radices. -/
namespace AdaptiveTape.NativeFourier.Axis
open NativeAstraChart
noncomputable section
set_option maxHeartbeats 1200000
variable {P L G S N : ℕ}

def atRow (h : count P L G S = N) (p : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) : Fin N := Fin.cast h (rank (p,l,g,r,s))

theorem val (h : count P L G S = N) (p : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) :
    (atRow h p l g r s).val = (((p.val*L+l.val)*G+g.val)*L+r.val)*S+s.val := rank_val _ _ _ _ _

theorem atRow_surj (h : count P L G S = N) (z : Fin N) :
    ∃ p l g r s, z = atRow h p l g r s := by
  obtain ⟨⟨p,l,g,r,s⟩,e⟩ := (rank.trans (finCongr h)).surjective z
  exact ⟨p,l,g,r,s,e.symm⟩

theorem swap (h : count P L G S = N) (p : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) :
    exchange h (atRow h p l g r s) = atRow h p r g l s := exchange_rank h _ _ _ _ _

def cat (i : Fin P) (j : Fin L) := finProdFinEquiv (i,j)

theorem cat_val (i : Fin P) (j : Fin L) : (cat i j).val = i.val * L + j.val := by
  simp [cat,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

theorem cat_surj (t : Fin (P*L)) : ∃ i j, t = cat i j := by
  obtain ⟨⟨i,j⟩,h⟩ := finProdFinEquiv.surjective t
  exact ⟨i,j,h.symm⟩

theorem congr {P' L' G' S' : ℕ} (h : count P L G S = N) (h' : count P' L' G' S' = N)
    (hp : P = P') (hl : L = L') (hg : G = G') (hs : S = S') :
    exchange h = exchange h' := by subst P' L' G' S'; rfl

private theorem both {a b : Fin N → Fin N} (h : Function.Commute a b)
    (e : ∀ i, ((a (b i)).val : ℤ) - (b i).val = (a i).val - i.val) :
    SwapSpectator a b ∧ SwapSpectator b a := by
  constructor
  · apply SwapSpectator.of_address_displacement _ _ (fun i => (i.val : ℤ))
      (fun _ _ => Int.ofNat_lt) h
    intro i
    rw [← h i]
    have := e i
    omega
  · exact SwapSpectator.of_address_displacement _ _ (fun i => (i.val : ℤ))
      (fun _ _ => Int.ofNat_lt) h.symm e

/-- Two disjoint pairs in order `p a x b g c y d s`.  The first
exchange routes a↔c and the second b↔d. -/
theorem crossed {U E V : ℕ} (h : count P U (E*V*G) (E*V*S) = N)
    (k : count (P*U*E) V (G*U*E) S = N) :
    SwapSpectator (exchange h) (exchange k) ∧ SwapSpectator (exchange k) (exchange h) := by
  let key (p : Fin P) (a : Fin U) (x : Fin E) (b : Fin V) (g : Fin G)
      (c : Fin U) (y : Fin E) (d : Fin V) (s : Fin S) :=
    atRow h p a (cat (cat x b) g) c (cat (cat y d) s)
  have key' (p a x b g c y d s) : key p a x b g c y d s =
      atRow k (cat (cat p a) x) b (cat (cat g c) y) d s := by
    apply Fin.ext
    simp only [key,val,cat_val]
    ring
  have first (p a x b g c y d s) : exchange h (key p a x b g c y d s) =
      key p c x b g a y d s := swap h _ _ _ _ _
  have second (p a x b g c y d s) : exchange k (key p a x b g c y d s) =
      key p a x d g c y b s := by rw [key',key',swap]
  have cover (z : Fin N) : ∃ p a x b g c y d s, z = key p a x b g c y d s := by
    obtain ⟨p,a,t,c,u,rfl⟩ := atRow_surj h z
    obtain ⟨xb,g,rfl⟩ := cat_surj t
    obtain ⟨x,b,rfl⟩ := cat_surj xb
    obtain ⟨yd,s,rfl⟩ := cat_surj u
    obtain ⟨y,d,rfl⟩ := cat_surj yd
    exact ⟨p,a,x,b,g,c,y,d,s,rfl⟩
  apply both
  · intro z
    obtain ⟨p,a,x,b,g,c,y,d,s,rfl⟩ := cover z
    rw [second,first,first,second]
  · intro z
    obtain ⟨p,a,x,b,g,c,y,d,s,rfl⟩ := cover z
    rw [second,first,first]
    simp only [key,val,cat_val,Nat.cast_add,Nat.cast_mul]
    ring

#print axioms crossed
end
end AdaptiveTape.NativeFourier.Axis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
