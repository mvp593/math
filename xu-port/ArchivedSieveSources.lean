import Artin.AcceptedSieveSources
import ProgressionBridge
import SourceLemma10_2Bridge
import RoughCancellationBridge
import BlockBridge
import BVArchiveSource
import PrimeDistributionBridge
import ReciprocalTotientBridge
import BandMassBridge
import FourierInversionBridge
import ClassicalMertensBridge
import LocalMertensBridge
import DivisorMomentBridge
import RoughDensityBridge
import ClassicalBuchstabFactsBridge
import CofactorLogMomentBridge

open Artin.NonresidueProgression Artin.BuchstabSieve Artin.MarkedSource
  Artin.ManuscriptDistribution PrimitiveRootPrimes

/-- Assemble the cited source record from the checked Xu, PNT, and BV bridges. -/
theorem archived_accepted_sieve_sources : Artin.AcceptedSieveSources := by
  exact {
    source2_4 := sourceLemma2_4
    source10_2 := sourceLemma10_2_complete
    source10_3 := archived_SourceProposition10_3
    source11_1 := sourceLemma11_1
    bombieriVinogradov := archived_bombieri_vinogradov_source
    fixedModulusPNT := fixedModulus_of_maximalBV archived_bombieri_vinogradov_source
    reciprocalTotient := reciprocalTotientSource_proved
    bandLower := classicalBandMass
    bandUpper := classicalBandUpperMass
    fourier := classicalFourierInversion_proved
    primeBlock := classicalPrimeBlockBound
    mertensUpper := classicalMertensUpper
    mertensLower := classicalMertensLower
    divisorSquareMoment := classicalDivisorSquareMoment
    densityContinuity := classicalDensityContinuity
    buchstabFacts := classicalBuchstabFacts
    buchstabRapid := classicalBuchstabRapid
    eulerMertens := classicalEulerMertens
    shiftedPrimeMertens := classicalShiftedPrimeMertens
    localMertens := fun M hM _h2 => archived_localMertensSource M hM
    cofactorProducts := classicalCofactorProducts }

#print axioms archived_accepted_sieve_sources
