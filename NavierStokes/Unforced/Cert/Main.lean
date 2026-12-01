/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Statement
public import NavierStokes.Unforced.Cert.Assembly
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
public import NavierStokes.Unforced.Cert.Convection
public import NavierStokes.Unforced.Cert.Invariance
public import NavierStokes.Unforced.Cert.ConvectionContinuity
public import NavierStokes.Unforced.Cert.Data
public import NavierStokes.Unforced.Cert.DataContinuity
public import NavierStokes.Unforced.Cert.CoerciveBordered
public import NavierStokes.Unforced.Cert.FrozenBridge
public import NavierStokes.Unforced.Cert.SupBound
public import NavierStokes.Unforced.Cert.SpaceModulus
public import NavierStokes.Unforced.Cert.TimeModulus
public import NavierStokes.Unforced.Cert.LocalCompactness
public import NavierStokes.Unforced.Cert.ConvectionCompact
public import NavierStokes.Unforced.Cert.BorderedInvertible
public import NavierStokes.Unforced.Cert.HeldMetric
public import NavierStokes.Unforced.Cert.HeldMapsTo
public import NavierStokes.Unforced.Cert.HeldContracts
public import NavierStokes.Unforced.Cert.HeldExistsUnique
public import NavierStokes.Unforced.Cert.HeldLimit
public import NavierStokes.Unforced.Cert.MultiplierContinuity
public import NavierStokes.Unforced.Cert.ExistsZeroHeld
public import NavierStokes.Unforced.Cert.HeldWeakEquation
public import NavierStokes.Unforced.Cert.HeldNonzero
public import NavierStokes.Unforced.Cert.SigmaProfileOfHeld
import PDE.Analysis.Complex.Definitions

/-!
# A certificate gives a weak profile: the closed theorem

## Motivation

This module ends the chain certificate (question `unforced`). It supplies a proof of every
node of the fixed point argument and obtains the headline theorem `certificate_orbit`: a
certificate in its first form gives a weak profile.

## The idea

`Breakdown.Cert.certificate_orbit_of_nodes` derives the statement from 43 propositions, the
nodes, each proved from earlier nodes. The argument behind them: for each parameter `p` of
the box, solve the equation for the perturbation of the approximate profile with `k` pin
conditions held and `k` extra forces with unknown multipliers; this is a contraction. The
multipliers depend continuously on `p`, and a fixed point theorem for the box gives a
parameter at which the total multipliers vanish. There the profile plus the perturbation is
a nonzero weak solution, and a change of the time by the period gives a weak profile. This
module proves four nodes on the spot from lemmas of the folder (the solenoidal projection,
the bound of the propagator, the integral of the free solution, the graph space) and passes
the proofs of the others.

## Main results

* **all** `Breakdown.certificate_orbit_proved`: if `CertificateHypothesis` holds, that is, if
  there are a number `k` and data `d : CertificateData k` with `IsCertificate d`, then
  `WeakPeriodicSimilarityProfileExists` holds.

The module has no other declaration.

## Relations

It applies `Breakdown.Cert.certificate_orbit_of_nodes` of `NavierStokes.Unforced.Cert.Assembly`
to proofs of the 43 nodes, taken from the 42 other modules that it imports, among them
`Breakdown.Cert.freeInvHolds_of`, `Breakdown.Cert.borderedInvertibleHolds_of`,
`Breakdown.Cert.heldExistsUniqueHolds_of`, `Breakdown.Cert.existsZeroHeldHolds_of` and
`Breakdown.Cert.sigmaProfileOfHeldHolds_of`. `NavierStokes.Unforced.Solution` states the
result as `Breakdown.certificate_orbit`. The same route for the second form of a certificate
is in `NavierStokes.Unforced.Cert.ExtendedMain`.

## What stays open

The hypothesis. `Breakdown.CertificateHypothesis` is proved for no data, the library contains
no certificate, and the certificate of the paper is not released; so the theorem is an
implication. Its conclusion is the existence of a weak profile. It does not say that the weak
profile is close to the approximate profile; that is in the proof only.
-/

@[expose] public section

namespace Breakdown

open Cert

theorem certificate_orbit_proved (h : CertificateHypothesis) : WeakPeriodicSimilarityProfileExists := by
  obtain ⟨k, d, hd⟩ := h
  have hProj : ProjectionHolds :=
    ⟨exists_projSpec, norm_solProj_le, inner_solProj, solProj_toPhysH⟩
  have hProp : PropagatorBoundHolds :=
    ⟨fun τ hτ x => by simpa only [neg_div] using norm_slicePropagator_le τ hτ x,
      fun x => GradInv.Internal.continuousOn_slicePropagator x⟩
  have hGradInv : GradInvHolds := fun P _ => ⟨integrable_propagatorIntegrand P, exists_gradInvSpec P⟩
  have hGraph : GraphClosedHolds := fun q => halfSsp_of_xbar q
  exact certificate_orbit_of_nodes hProj testPairingHolds_proof hGraph
    (fun _ => readingExistsHolds_proof) hProp testDenseHolds_proof
    translationCriterionHolds_proof contractionFixedPointHolds_proof
    readingEnergyHolds_of (fun _ => hGradInv)
    (fun g c => freeInvHolds_of hProp g c)
    (fun b g f => freeEnergyLocalHolds_of b g hGraph f)
    (fun _ _ f => freeEquivariantHolds_of f)
    (fun b g f e r p t => freePerturbationHolds_of f e r p t b g hGraph)
    (fun _ _ f => periodContinuityHolds_of f)
    sliceSupBoundHolds_of sliceReadingHolds_of productBoundHolds_of productPairingHolds_of
    productSubHolds_of convectionHolds_of invarianceHolds_of convectionContinuityHolds_of
    dataHolds_of dataContinuityHolds_of coerciveBorderedHolds_of frozenBridgeHolds_of
    supBoundHolds_of spaceModulusHolds_of
    (fun b g f _ r => timeModulusHolds_of f r hProj b g hGraph)
    (fun tm sm tc f r _ => localCompactnessHolds_of tm sm tc f r)
    (fun l c f _ => convectionCompactHolds_of l c f)
    borderedInvertibleHolds_of heldMetricHolds_of heldMapsToHolds_of heldContractsHolds_of
    heldExistsUniqueHolds_of heldLimitHolds_of multiplierContinuityHolds_of
    existsZeroHeldHolds_of heldWeakEquationHolds_of heldNonzeroHolds_of
    sigmaProfileOfHeldHolds_of d hd

end Breakdown
