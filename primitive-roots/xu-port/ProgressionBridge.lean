import Artin.SourceProgression
import XuQuadraticProgression

namespace Artin.NonresidueProgression

/-- Discharge the manuscript's finite progression input using Xu's CRT construction. -/
theorem sourceLemma2_4 : SourceLemma2_4 := by
  intro a ha
  let G := ArtinPrimitiveRoots.quadratic_progression a ha.2 ha.1
  let u := G.u.toNat
  have hu : (u : ℤ) = G.u := Int.toNat_of_nonneg G.u_pos.le
  have hupos : 0 < (u : ℤ) := hu.symm ▸ G.u_pos
  have hu1 : 1 ≤ u := Nat.succ_le_of_lt (by exact_mod_cast hupos)
  have hsub : ((u - 1 : ℕ) : ℤ) = G.u - 1 := by
    rw [Nat.cast_sub hu1, hu]
    rfl
  have hgcd := G.hu
  have hquot := G.hcu'
  rw [← hu, Int.gcd_natCast_natCast] at hgcd
  rw [← hsub, ← Int.natCast_ediv, Int.gcd_natCast_natCast] at hquot
  refine ⟨G.M, G.c, u, G.hM0, G.hM8, ?_, G.hc, hgcd, ?_, hquot, ?_⟩
  · exact_mod_cast (hu ▸ G.u_lt_M : (u : ℤ) < (G.M : ℤ))
  · exact Int.natCast_dvd_natCast.mp (hsub ▸ G.hcu)
  · intro p hp hm
    have hm' : (p : ℤ) ≡ (u : ℤ) [ZMOD G.M] := by exact_mod_cast hm
    exact (G.primes p hp (hu ▸ hm')).2

#print axioms sourceLemma2_4

end Artin.NonresidueProgression
