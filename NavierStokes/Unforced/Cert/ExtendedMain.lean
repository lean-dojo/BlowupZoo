/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedAssembly
public import NavierStokes.Unforced.Cert.ProjectionSpec
public import NavierStokes.Unforced.Cert.GradInvSpec
public import NavierStokes.Unforced.Cert.HalfOrderGraphMem
public import NavierStokes.Unforced.Cert.ReadingExists
public import NavierStokes.Unforced.Cert.ReadingEnergy
public import NavierStokes.Unforced.Cert.TestPairing
public import NavierStokes.Unforced.Cert.TestDense
public import NavierStokes.Unforced.Cert.TranslationCriterion
public import NavierStokes.Unforced.Cert.ContractionFixedPoint
public import NavierStokes.Unforced.Cert.FreeInv
public import NavierStokes.Unforced.Cert.FreeEnergyLocal
public import NavierStokes.Unforced.Cert.FreeEquivariant
public import NavierStokes.Unforced.Cert.FreePerturbation
public import NavierStokes.Unforced.Cert.PeriodContinuity
public import NavierStokes.Unforced.Cert.SliceSupBound
public import NavierStokes.Unforced.Cert.SliceReading
public import NavierStokes.Unforced.Cert.ProductBound
public import NavierStokes.Unforced.Cert.ProductPairing
public import NavierStokes.Unforced.Cert.ProductSub
public import NavierStokes.Unforced.Cert.SpaceModulus
public import NavierStokes.Unforced.Cert.TimeModulus
public import NavierStokes.Unforced.Cert.LocalCompactness
public import NavierStokes.Unforced.Cert.ExtendedUnitWeight
public import NavierStokes.Unforced.Cert.ExtendedAtProfile
public import NavierStokes.Unforced.Cert.ExtendedRowNorm
public import NavierStokes.Unforced.Cert.ExtendedConvection
public import NavierStokes.Unforced.Cert.ExtendedInvariance
public import NavierStokes.Unforced.Cert.ExtendedConvectionContinuity
public import NavierStokes.Unforced.Cert.ExtendedData
public import NavierStokes.Unforced.Cert.ExtendedDataContinuity
public import NavierStokes.Unforced.Cert.ExtendedCoerciveBordered
public import NavierStokes.Unforced.Cert.ExtendedFrozenBridge
public import NavierStokes.Unforced.Cert.ExtendedSupBound
public import NavierStokes.Unforced.Cert.ExtendedConvectionCompact
public import NavierStokes.Unforced.Cert.ExtendedBorderedInvertible
public import NavierStokes.Unforced.Cert.ExtendedHeldMetric
public import NavierStokes.Unforced.Cert.ExtendedHeldMapsTo
public import NavierStokes.Unforced.Cert.ExtendedHeldContracts
public import NavierStokes.Unforced.Cert.ExtendedHeldExistsUnique
public import NavierStokes.Unforced.Cert.ExtendedHeldLimit
public import NavierStokes.Unforced.Cert.ExtendedMultiplierContinuity
public import NavierStokes.Unforced.Cert.ExtendedAdjointPairing
public import NavierStokes.Unforced.Cert.ExtendedAdjointEnclosure
public import NavierStokes.Unforced.Cert.ExtendedStiffEnclosure
public import NavierStokes.Unforced.Cert.ExtendedExistsZeroHeld
public import NavierStokes.Unforced.Cert.ExtendedHeldWeakEquation
public import NavierStokes.Unforced.Cert.ExtendedHeldNonzero
public import NavierStokes.Unforced.Cert.ExtendedSigmaProfileOfHeld
public import NavierStokes.Unforced.Held.Exports
import PDE.Analysis.Complex.Definitions

/-!
# An extended certificate gives a weak profile: the node proofs put together

The fixed point argument for an extended certificate is cut into propositions, one per step, and
here their proofs are fed into the assembly theorem. The main result is
`Breakdown.extended_certificate_orbit_proved`: if `ExtendedCertificateHypothesis` holds, that is, if
there are data `d` with `IsExtendedCertificate d`, then a weak profile exists
(`WeakPeriodicSimilarityProfileExists`). `NavierStokes.Unforced.Solution`,
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` and
`NavierStokes.Unforced.CertTorus.CertificateCorollary` use it.

## Motivation

Does an extended certificate, the form that the authors relate to the paper, give a weak
profile? The proof of the fixed point argument is spread over about fifty modules, each proving
one proposition from others. This module feeds those proofs into the assembly theorem and
states the result without auxiliary hypotheses. It is the end of the fixed point argument for
an extended certificate (question `unforced`); the chains certificate and cell reach it.

## The idea

The argument is cut into propositions, one per step, and the assembly theorem
`extended_certificate_orbit_of_nodes` takes a proof of each as a hypothesis. It normalizes the
certificate (multiplier weight one, model equal to the profile), solves the free linear
problem, inverts the bordered linear operator, solves the nonlinear problem with held pins at
each parameter, shows that the multiplier is continuous in the parameter, finds a parameter at
which the multipliers of the extra forces vanish, reads the weak profile off the solution and
rescales the time by the period. This module supplies the proofs. Four propositions are put
together here from lemmas: the solenoidal projection, the bound and the continuity of the
propagator, the existence of the integral that defines the gradient part of the free inverse,
and the fact that the graph of the half-order multiplier is closed.

## Main results

* **all** `Breakdown.extended_certificate_orbit_proved`: if `ExtendedCertificateHypothesis`
  holds, that is, if there are a number `k` and data `d` with `IsExtendedCertificate d`, then
  `WeakPeriodicSimilarityProfileExists`. The conclusion is the existence of a weak profile; the
  statement does not say how close it is to the approximate profile of the certificate.

This is the only declaration of the module.

## Relations

The assembly is `Breakdown.Cert.extended_certificate_orbit_of_nodes` of
`NavierStokes.Unforced.Cert.ExtendedAssembly`; the propositions are stated in
`NavierStokes.Unforced.Cert.Nodes` and `NavierStokes.Unforced.Cert.ExtendedNodes`. The two
abstract statements `Breakdown.Held.testSetZero` and `Breakdown.Held.adjointEnclosure` come
from `NavierStokes.Unforced.Held.Exports`. The theorem is
`Breakdown.extended_certificate_orbit` of `NavierStokes.Unforced.Solution`, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose` and
`NavierStokes.Unforced.CertTorus.CertificateCorollary` compose it with the theorems from a weak
profile.

## What stays open

The hypothesis. `ExtendedCertificateHypothesis` is a proposition that Lean proves for no data:
the certificate of the paper is not released, and the library contains no certificate data. The
theorem is an implication, and its conclusion is a weak profile, not yet a profile or a
statement about solutions of the equations.
-/

@[expose] public section

namespace Breakdown

open Cert

/-- If an extended certificate exists, then a weak profile exists. The hypothesis is
`ExtendedCertificateHypothesis`, that there are a number `k` and data `d` with
`IsExtendedCertificate d`, and the conclusion is `WeakPeriodicSimilarityProfileExists`. The proof is
the assembly theorem `Breakdown.Cert.extended_certificate_orbit_of_nodes` applied to the proofs of
its propositions; four of them, on the solenoidal projection, the propagator, the gradient part of
the free inverse and the closed graph of the half-order multiplier, are put together here from
lemmas. -/
theorem extended_certificate_orbit_proved (h : ExtendedCertificateHypothesis) :
    WeakPeriodicSimilarityProfileExists := by
  have hProj : ProjectionHolds :=
    ⟨exists_projSpec, norm_solProj_le, inner_solProj, solProj_toPhysH⟩
  have hProp : PropagatorBoundHolds :=
    ⟨fun τ hτ x => by simpa only [neg_div] using norm_slicePropagator_le τ hτ x,
      fun x => GradInv.Internal.continuousOn_slicePropagator x⟩
  have hGradInv : GradInvHolds := fun P _ => ⟨integrable_propagatorIntegrand P, exists_gradInvSpec P⟩
  have hGraph : GraphClosedHolds := fun q => halfSsp_of_xbar q
  exact extended_certificate_orbit_of_nodes extendedUnitWeightHolds extendedAtProfileHolds
    hProj testPairingHolds_proof hGraph
    (fun _ => readingExistsHolds_proof) hProp testDenseHolds_proof
    translationCriterionHolds_proof contractionFixedPointHolds_proof rowNormHolds
    Held.testSetZero Held.adjointEnclosure
    readingEnergyHolds_of (fun _ => hGradInv)
    (fun g c => freeInvHolds_of hProp g c)
    (fun b g f => freeEnergyLocalHolds_of b g hGraph f)
    (fun _ _ f => freeEquivariantHolds_of f)
    (fun b g f e r p t => freePerturbationHolds_of f e r p t b g hGraph)
    (fun _ _ f => periodContinuityHolds_of f)
    sliceSupBoundHolds_of sliceReadingHolds_of productBoundHolds_of productPairingHolds_of
    productSubHolds_of spaceModulusHolds_of
    (fun b g f _ r => timeModulusHolds_of f r hProj b g hGraph)
    (fun tm sm tc f r _ => localCompactnessHolds_of tm sm tc f r)
    extendedConvectionHolds_of extendedInvarianceHolds_of extendedConvectionContinuityHolds_of
    extendedDataHolds_of extendedDataContinuityHolds_of extendedCoerciveBorderedHolds_of
    (fun s f p _ => extendedFrozenBridgeHolds_of s f p)
    extendedSupBoundHolds_of
    (fun l c f _ => extendedConvectionCompactHolds_of l c f)
    (fun cc cb i e _ _ => extendedBorderedInvertibleHolds_of cc cb i e)
    extendedHeldMetricHolds_of extendedHeldMapsToHolds_of extendedHeldContractsHolds_of
    extendedHeldExistsUniqueHolds_of
    (fun pc lc cc dc pp pb _ _ fi _ dd re td => extendedHeldLimitHolds_of pc lc cc dc pp pb fi dd re td)
    extendedMultiplierContinuityHolds_of
    (fun p t _ => extendedAdjointPairingHolds_of p t)
    (fun ap fp re en cv da pp pb tp pj he => extendedAdjointEnclosureHolds_of ap fp re en cv da pb tp pj he)
    extendedStiffEnclosureHolds extendedExistsZeroHeldHolds_of extendedHeldWeakEquationHolds_of
    extendedHeldNonzeroHolds_of extendedSigmaProfileOfHeldHolds_of h

end Breakdown
