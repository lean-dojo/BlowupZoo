/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.OrbitBreakdown
public import NavierStokes.Unforced.Weak.OrbitOfParts
public import NavierStokes.Unforced.Weak.GradientFreqTr
public import NavierStokes.Unforced.Weak.ZeroGradient
public import NavierStokes.Unforced.Weak.PairingVelocity
public import NavierStokes.Unforced.Weak.VelocityWeakGradient
public import NavierStokes.Unforced.Weak.AdvectionByParts
public import NavierStokes.Unforced.Weak.PairingDilate
public import NavierStokes.Unforced.Weak.TrilinearDilate
public import NavierStokes.Unforced.Weak.SliceMeasurable
public import NavierStokes.Unforced.Weak.ScaledTestField
public import NavierStokes.Unforced.Weak.SliceIntegrand
public import NavierStokes.Unforced.Weak.SimilarityIdentity
public import NavierStokes.Unforced.Weak.PhysicalIdentity
public import NavierStokes.Unforced.Weak.ConstOfWeakDeriv
public import NavierStokes.Unforced.Weak.GoodTimes
public import NavierStokes.Unforced.Weak.BilinIntegrable
public import NavierStokes.Unforced.Weak.VarConstInner
public import NavierStokes.Unforced.Weak.VarConstGood
public import NavierStokes.Unforced.Weak.MildFromGood
public import NavierStokes.Unforced.Weak.ContinuousVarConst
public import NavierStokes.Unforced.Weak.Representative
public import NavierStokes.Unforced.Weak.SliceEmbedding

/-!
# From a weak profile to the breakdown on `ℝ³`

## Motivation

A fixed point argument produces a weak solution of the profile equations, not a smooth one.
This module states that a weak profile is enough for the statement on `ℝ³`. It is the end of
the chain behind `Breakdown.breakdown_on_space_of_weak` (question `unforced`).

## The idea

The proof has two halves. First, a weak profile gives an orbit of the self-similar flow in the
Hilbert space of the Fourier realization: each time slice is embedded in the space, the weak
equations become a weak form in physical time, and the weak form is upgraded to the Duhamel
formula. This half is split into twenty-three propositions, each proved in a module of this
folder. Second, an orbit gives the breakdown on `ℝ³` by the transfer theorem, the
regularity of mild solutions and the uniqueness of smooth solutions. The module feeds the
twenty-three proofs into the assembly and composes the two halves.

## Main results

* **all** `Breakdown.breakdownOnSpace_of_weak`: if a weak profile exists
  (`WeakPeriodicSimilarityProfileExists`), then the breakdown statement on `ℝ³` holds
  (`BreakdownOnSpace`).

## Relations

Uses `Breakdown.WeakProfile.weakOrbitOfParts_holds` of
`NavierStokes.Unforced.Weak.OrbitOfParts`, `Breakdown.WeakProfile.breakdownOnSpace_of_orbit` of
`NavierStokes.Unforced.Weak.OrbitBreakdown` and the theorems named `..._holds` of the other
modules of this folder. Used by `NavierStokes.Unforced.Solution` for
`Breakdown.breakdown_on_space_of_weak` and by
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`;
`NavierStokes.Unforced.CertTorus.TopStatements` imports the module.

## What stays open

The existence of a weak profile. It is the hypothesis of the theorem. The library derives a
weak profile only from a certificate, and no certificate is released.
-/

@[expose] public section

noncomputable section

namespace Breakdown

open WeakProfile

theorem breakdownOnSpace_of_weak : WeakPeriodicSimilarityProfileExists → BreakdownOnSpace := fun h =>
  breakdownOnSpace_of_orbit
    (weakOrbitOfParts_holds pairingVelocity_holds velocityWeakGradient_holds zeroGradientSix_holds
      gradientFreqTr_holds sliceEmbedding_holds advectionByParts_holds pairingDilate_holds
      trilinearDilate_holds sliceMeasurable_holds scaledTestField_holds sliceIntegrand_holds
      similarityIdentity_holds
      (physicalIdentity_of_parts pairingVelocity_holds velocityWeakGradient_holds) constOfWeakDeriv_holds goodTimes_holds
      bilinIntegrable_holds varConstInner_holds varConstGood_holds continuousVarConst_holds
      mildFromGood_holds globalRepresentative_holds timeChangeNull_holds
      physicalCurveMeasurable_holds h)

end Breakdown
