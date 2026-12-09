/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.Final

/-! Specialization of the quantitative proof at the closest 40-digit upper rational to the
prefix-height cube coefficient C = 1/(2(1-1/sqrt 2) sqrt F_inf) = 2.2075921852974... Retains the
credited original RAM body and compiler. -/

/-!
# Uniform quantitative exact DFT

The adaptive construction is developed in Joseph Bebel's Fourier repository.
It uses the binary normalized Walsh template
(openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6, family 379)
and the RAM and all-length reduction from that upstream source.

Vladislav Kuznetsov (AnanasClassic) implemented the
template in the challenge RAM in bigospeedrun/verifier PR 223. The generic
compiler comes from PR 222 (c989bb57b9b141e80353e22df3e75709206b22e9).
The rate-to-DFT wrapper comes from Gigabyte0x1337's PR 220.
-/

/-!
## The 2.2076 cube construction

The coefficient comes from the full Boolean cube of grade rows with m = k^(1/2-o(1)) queries,
three edge-ordered subset-sum passes in the prefix-height edge order (exactly one rising path in
every Boolean interval, O(sqrt m) runs per vertex on average), and Fourier endpoint transforms
shared within runs. Mathematics and Lean formalization by Joseph Bebel
(Submission/Cube, Submission/Multiscale), on top of the credited
leader tree above.
-/

open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  Cube.Final.race_bound

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
