/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeld
public import NavierStokes.Unforced.FracCert.StWeak
public import NavierStokes.Unforced.FracCert.ActiveEnclosure
public import NavierStokes.Unforced.FracCert.AprioriBound
public import NavierStokes.Unforced.FracCert.BallShift
public import NavierStokes.Unforced.FracCert.CertTestBox
public import NavierStokes.Unforced.FracCert.CertificateWeakProfile
public import NavierStokes.Unforced.FracCert.DecayBase
public import NavierStokes.Unforced.FracCert.DecayFarField
public import NavierStokes.Unforced.FracCert.DecayFixedPoint
public import NavierStokes.Unforced.FracCert.DecayFixedPointGradient
public import NavierStokes.Unforced.FracCert.DecayFixedPointWeight
public import NavierStokes.Unforced.FracCert.DecayHeatDiv
public import NavierStokes.Unforced.FracCert.DecayNonzero
public import NavierStokes.Unforced.FracCert.DecayPower
public import NavierStokes.Unforced.FracCert.DecayPressure
public import NavierStokes.Unforced.FracCert.DecayPressureDiv
public import NavierStokes.Unforced.FracCert.DecayPressureModel
public import NavierStokes.Unforced.FracCert.DecayPressureRep
public import NavierStokes.Unforced.FracCert.DecayPressureTrace
public import NavierStokes.Unforced.FracCert.DecayPressureVanish
public import NavierStokes.Unforced.FracCert.DecayStep
public import NavierStokes.Unforced.FracCert.DefectRightSide
public import NavierStokes.Unforced.FracCert.DriftEnergy
public import NavierStokes.Unforced.FracCert.DriftPower
public import NavierStokes.Unforced.FracCert.DriftPowerSolenoidal
public import NavierStokes.Unforced.FracCert.DriftSymbolWeak
public import NavierStokes.Unforced.FracCert.EmbedWeak
public import NavierStokes.Unforced.FracCert.FarFieldGradientFree
public import NavierStokes.Unforced.FracCert.FarFieldPairing
public import NavierStokes.Unforced.FracCert.FarFieldWeighted
public import NavierStokes.Unforced.FracCert.FlowDeriv
public import NavierStokes.Unforced.FracCert.FlowPairing
public import NavierStokes.Unforced.FracCert.FreeExists
public import NavierStokes.Unforced.FracCert.FreeNice
public import NavierStokes.Unforced.FracCert.FreeSymbolExists
public import NavierStokes.Unforced.FracCert.FreeUnique
public import NavierStokes.Unforced.FracCert.GradientAdd
public import NavierStokes.Unforced.FracCert.GradientClosed
public import NavierStokes.Unforced.FracCert.GradientOrthogonal
public import NavierStokes.Unforced.FracCert.HeatDivRegular
public import NavierStokes.Unforced.FracCert.HeldExists
public import NavierStokes.Unforced.FracCert.HeldLimit
public import NavierStokes.Unforced.FracCert.HeldMultiplierContinuous
public import NavierStokes.Unforced.FracCert.HeldNonzero
public import NavierStokes.Unforced.FracCert.HeldStateLimitBBound
public import NavierStokes.Unforced.FracCert.HeldStateLimitBExports
public import NavierStokes.Unforced.FracCert.HeldUnique
public import NavierStokes.Unforced.FracCert.HeldWeakProfile
public import NavierStokes.Unforced.FracCert.HeldWeakProfileParts
public import NavierStokes.Unforced.FracCert.HeldZero
public import NavierStokes.Unforced.FracCert.InverseSquare
public import NavierStokes.Unforced.FracCert.KernelDyadicSplit
public import NavierStokes.Unforced.FracCert.KernelDyadicSum
public import NavierStokes.Unforced.FracCert.KernelExports
public import NavierStokes.Unforced.FracCert.KernelMultiplier
public import NavierStokes.Unforced.FracCert.KernelRingCutoff
public import NavierStokes.Unforced.FracCert.LinearSolve
public import NavierStokes.Unforced.FracCert.LinearSolveCore
public import NavierStokes.Unforced.FracCert.LinearStateClosed
public import NavierStokes.Unforced.FracCert.MildAnnihilator
public import NavierStokes.Unforced.FracCert.MildBilinPairing
public import NavierStokes.Unforced.FracCert.MildNiceHeat
public import NavierStokes.Unforced.FracCert.MildPowerSim
public import NavierStokes.Unforced.FracCert.MildProfileMoments
public import NavierStokes.Unforced.FracCert.MildProfileOrbit
public import NavierStokes.Unforced.FracCert.MildSimCompose
public import NavierStokes.Unforced.FracCert.MildSimMoments
public import NavierStokes.Unforced.FracCert.NiceClassDense
public import NavierStokes.Unforced.FracCert.PowerSymbol
public import NavierStokes.Unforced.FracCert.PowerSymbolRapid
public import NavierStokes.Unforced.FracCert.PressureGradientSquare
public import NavierStokes.Unforced.FracCert.ProductClass
public import NavierStokes.Unforced.FracCert.ProductCompact
public import NavierStokes.Unforced.FracCert.ProductSquare
public import NavierStokes.Unforced.FracCert.ProfileMildForm
public import NavierStokes.Unforced.FracCert.ProfileSymbolEquation
public import NavierStokes.Unforced.FracCert.ProfileSymbolSix
public import NavierStokes.Unforced.FracCert.QuadraticSquare
public import NavierStokes.Unforced.FracCert.ResidualGradient
public import NavierStokes.Unforced.FracCert.ResidualNice
public import NavierStokes.Unforced.FracCert.SecondOrderComplete
public import NavierStokes.Unforced.FracCert.SecondPairRapid
public import NavierStokes.Unforced.FracCert.SecondSymbol
public import NavierStokes.Unforced.FracCert.SecondTraceSolenoidal
public import NavierStokes.Unforced.FracCert.SixthGradientBound
public import NavierStokes.Unforced.FracCert.SmoothAssembly
public import NavierStokes.Unforced.FracCert.SmoothFirstGain
public import NavierStokes.Unforced.FracCert.SmoothMomentStep
public import NavierStokes.Unforced.FracCert.SmoothSupGain
public import NavierStokes.Unforced.FracCert.SolenoidalSplit
public import NavierStokes.Unforced.FracCert.SplitFormBounds
public import NavierStokes.Unforced.FracCert.StiffEnclosure
public import NavierStokes.Unforced.FracCert.WeakFieldSmooth
public import NavierStokes.Unforced.FracCert.WeakLowFrequency
public import NavierStokes.Unforced.FracCert.WeakNiceDrift
public import NavierStokes.Unforced.FracCert.WeakNiceSim
public import NavierStokes.Unforced.FracCert.WeakPowerSub
public import NavierStokes.Unforced.FracCert.WeakRegular
public import NavierStokes.Unforced.FracCert.WeakSimDeriv
public import NavierStokes.Unforced.FracCert.WeakSimPair
public import NavierStokes.Unforced.FracCert.WeakToProfile
public import NavierStokes.Unforced.FracCert.WeakSymbolL1

/-!
# From a steady fractional certificate to a rotating profile: the propositions of the folder closed

## Motivation

The folder proves each step as an implication between named propositions. This module feeds the
proofs into each other, so that every proposition holds without a hypothesis, and concludes
the theorem of the folder: a steady certificate gives a rotating profile. It serves the
analogue with fractional dissipation `(-Δ)^α`, `1 < α < 5/4` (question `unforced`); the
statement file `NavierStokes.Unforced.Solution` cites its last theorem.

## The idea

There are two parts. First, a certificate gives a weak rotating profile. The free linear
problem is solved on nice symbols and by density; the linear problem at the approximate profile
is solved by the alternative of Fredholm; a contraction gives, at each parameter of the box, a
held solution, with the pins held at zero and the multipliers of the actuators free; this
solution is unique and its multiplier is continuous in the parameter; a fixed point argument
on the test set finds a parameter where the multiplier vanishes; there the held solution plus
the approximate profile is a weak rotating profile. Second, a weak rotating profile is a
profile. Its self-similar curve is a mild solution of the fractional equation, mild solutions
gain all moments, so the profile is smooth and has a pressure; an integral equation with the
kernel of the fractional heat flow gives the decay of the profile, of its fractional power and
of the pressure gradient.

## Main results

* **all** `Breakdown.SteadyCert.fracCertificate_profile_proved`: for `1 < α < 5/4`, if there
  are data `d` with `IsFracCert α d` (`FracCertificateHypothesis α`), then
  `RotatingFractionalProfileExists α`: a smooth, divergence-free, nonzero field `U` with a
  pressure and a rate `a` that solves the steady profile equation in a rotating frame, with
  `|∇ʲU| ≤ C (1 + |y|)^{-(2α-1+j)}` and the matching decay of the pressure gradient and of
  `(-Δ)^α U`.
* **all** `Breakdown.SteadyCert.fracCertificate_profile_chain`: the same conclusion from the
  two propositions `CertificateWeakProfileStatement` and `WeakToProfileStatement`.
* **all** `Breakdown.SteadyCert.ChainInternal.certificateWeakProfile_holds`: for `1 < α < 5/4`
  a certificate gives a weak rotating profile, a nonzero element of the space `X` that solves
  the profile equation against nice fields.
* **all** `Breakdown.SteadyCert.ChainInternal.weakToProfile_holds`: for `1 < α < 5/4`, if a
  weak rotating profile exists, then a rotating profile exists.
* **all** `Breakdown.SteadyCert.ChainInternal.linearSolve_holds`,
  `Breakdown.SteadyCert.ChainInternal.heldExists_holds`,
  `Breakdown.SteadyCert.ChainInternal.heldZero_holds`,
  `Breakdown.SteadyCert.ChainInternal.heldWeakProfile_holds`: the linear problem is solvable; a
  held solution exists at each parameter of the box; its multiplier vanishes at some parameter;
  a held solution with zero multiplier gives a weak rotating profile.
* **all** `Breakdown.SteadyCert.ChainInternal.mildOfWeakProfile_holds`,
  `Breakdown.SteadyCert.ChainInternal.profileMoments_holds`,
  `Breakdown.SteadyCert.ChainInternal.weakProfileRegular_holds`,
  `Breakdown.SteadyCert.ChainInternal.pressureDecay_holds`: the self-similar curve of a weak
  rotating profile is a mild solution; the profile has all moments; it is smooth with a
  pressure; the pressure gradient decays.
* **all** `Breakdown.SteadyCert.ChainInternal.weakPowerSymbol_holds`: the symbol of the weak
  fractional power of a field of second order.

The namespace `Breakdown.SteadyCert.ChainInternal` has 57 theorems. Each states one
proposition of the folder without a hypothesis and is one application of the proof module of
that proposition. Propositions that a proof module proves without a hypothesis are used
directly.

## Relations

The module imports 103 modules of the folder and uses the theorems of the proof modules.
The energy of a field of second order on the Fourier side is
`Breakdown.SteadyCert.secondSymbolEnergy`, of `NavierStokes.Unforced.FracCert.SecondSymbol`.
`NavierStokes.Unforced.Solution` uses `fracCertificate_profile_proved` for the theorem
`Breakdown.SteadyCert.fracCertificate_profile`. `NavierStokes.Unforced.FracCell.FinalChain` uses
it after `NavierStokes.Unforced.FracCell.CertificateOfCell` has derived a certificate from a
cell certificate; that module also uses the theorem on the symbol of the weak power. The
folder `Frac` derives the breakdown statements from a rotating profile.

## What stays open

The hypothesis `FracCertificateHypothesis α`. No data `d` with `IsFracCert α d` are in the
library, and Lean has checked none of the conditions for any data. Several conditions of
`IsFracCert` are estimates for every field of second order. The conclusion is a profile, not a
statement on solutions of the fractional equation.
-/

@[expose] public section

namespace Breakdown.SteadyCert

namespace ChainInternal

theorem freeExistsNice_holds : Breakdown.SteadyCert.FreeExistsNiceStatement :=
  Breakdown.SteadyCert.freeExistsNice_of Breakdown.SteadyCert.freeSymbolExists Breakdown.SteadyCert.profileSymbolSix Breakdown.SteadyCert.profileSymbolEquation

theorem secondOrderComplete_holds : Breakdown.SteadyCert.SecondOrderCompleteStatement :=
  Breakdown.SteadyCert.secondOrderComplete_of Breakdown.SteadyCert.secondSymbolEnergy Breakdown.SteadyCert.sixthGradientBound

theorem freeExists_holds : Breakdown.SteadyCert.FreeExistsStatement :=
  Breakdown.SteadyCert.freeExists_of ChainInternal.freeExistsNice_holds Breakdown.SteadyCert.niceClassDense Breakdown.SteadyCert.HeldBoundInternal.freeBoundsProved ChainInternal.secondOrderComplete_holds Breakdown.SteadyCert.secondOrderLinear

theorem bandWeakPower_holds : Breakdown.SteadyCert.BandWeakPowerStatement :=
  Breakdown.SteadyCert.PowerSymbolInternal.bandWeakPower_of Breakdown.SteadyCert.rapidWeakPower

theorem bandSecondPair_holds : Breakdown.SteadyCert.BandSecondPairStatement :=
  Breakdown.SteadyCert.PowerSymbolInternal.bandSecondPair_of Breakdown.SteadyCert.rapidSecondPair

theorem weakPowerSymbol_holds : Breakdown.SteadyCert.WeakPowerSymbolStatement :=
  Breakdown.SteadyCert.weakPowerSymbol_of_band Breakdown.SteadyCert.secondSymbolEnergy ChainInternal.bandWeakPower_holds ChainInternal.bandSecondPair_holds

theorem flowTest_holds : Breakdown.SteadyCert.FlowTestStatement :=
  Breakdown.SteadyCert.flowTest_of_deriv Breakdown.SteadyCert.flowDeriv

theorem flowIntegral_holds : Breakdown.SteadyCert.FlowIntegralStatement :=
  Breakdown.SteadyCert.flowIntegral_of_test ChainInternal.flowTest_holds

theorem flowPairing_holds : Breakdown.SteadyCert.FlowPairingStatement :=
  Breakdown.SteadyCert.flowPairing_of_integral ChainInternal.flowIntegral_holds

theorem driftPairSymbol_holds : Breakdown.SteadyCert.DriftPairSymbolStatement :=
  Breakdown.SteadyCert.driftPairSymbol_of Breakdown.SteadyCert.secondSymbolEnergy Breakdown.SteadyCert.driftSymbolWeak ChainInternal.flowPairing_holds

theorem driftPower_holds : Breakdown.SteadyCert.DriftPowerStatement :=
  Breakdown.SteadyCert.driftPower_of Breakdown.SteadyCert.secondSymbolEnergy ChainInternal.weakPowerSymbol_holds ChainInternal.driftPairSymbol_holds

theorem freeUnique_holds : Breakdown.SteadyCert.FreeUniqueStatement :=
  Breakdown.SteadyCert.freeUnique_of Breakdown.SteadyCert.secondSymbolEnergy ChainInternal.weakPowerSymbol_holds ChainInternal.driftPower_holds

theorem profileProductCompact_holds : Breakdown.SteadyCert.ProfileProductCompactStatement :=
  Breakdown.SteadyCert.profileProductCompact_of Breakdown.SteadyCert.inverseSquareBound Breakdown.SteadyCert.secondSymbolEnergy Breakdown.SteadyCert.ballShift

theorem splitFormBounds_holds : Breakdown.SteadyCert.SplitFormBoundsStatement :=
  Breakdown.SteadyCert.splitFormBounds Breakdown.SteadyCert.secondSymbolEnergy ChainInternal.weakPowerSymbol_holds

theorem aprioriBound_holds : Breakdown.SteadyCert.AprioriBoundStatement :=
  Breakdown.SteadyCert.aprioriBound Breakdown.SteadyCert.driftEnergy ChainInternal.splitFormBounds_holds Breakdown.SteadyCert.gradientOrthogonal Breakdown.SteadyCert.secondTraceSolenoidal Breakdown.SteadyCert.gradientAdd

theorem linearKernel_holds : Breakdown.SteadyCert.LinearKernelStatement :=
  Breakdown.SteadyCert.linearKernel ChainInternal.aprioriBound_holds Breakdown.SteadyCert.inverseSquareBound

theorem linearSolve_holds : Breakdown.SteadyCert.LinearSolveStatement :=
  Breakdown.SteadyCert.LinearSolveCore.linearSolve_of_kernel' ChainInternal.freeExists_holds ChainInternal.freeUnique_holds Breakdown.SteadyCert.HeldBoundInternal.freeBoundsProved ChainInternal.profileProductCompact_holds Breakdown.SteadyCert.Internal.SolenoidalSplit.main Breakdown.SteadyCert.secondOrderLinear Breakdown.SteadyCert.gradientOrthogonal Breakdown.SteadyCert.productClass Breakdown.SteadyCert.inverseSquareBound Breakdown.SteadyCert.weakPowerDifference ChainInternal.linearKernel_holds

theorem linearStateClosed_holds : Breakdown.SteadyCert.LinearStateClosedStatement :=
  Breakdown.SteadyCert.linearStateClosed Breakdown.SteadyCert.HeldBoundInternal.freeBoundsProved ChainInternal.secondOrderComplete_holds Breakdown.SteadyCert.secondOrderLinear Breakdown.SteadyCert.Internal.SolenoidalSplit.main Breakdown.SteadyCert.gradientOrthogonal Breakdown.SteadyCert.inverseSquareBound Breakdown.SteadyCert.driftPowerSolenoidal Breakdown.SteadyCert.gradientClosed

theorem heldExists_holds : Breakdown.SteadyCert.HeldExistsStatement :=
  Breakdown.SteadyCert.heldExists ChainInternal.linearSolve_holds ChainInternal.aprioriBound_holds ChainInternal.linearStateClosed_holds Breakdown.SteadyCert.secondOrderLinear Breakdown.SteadyCert.quadraticSquareIntegrable Breakdown.SteadyCert.gradientAdd Breakdown.SteadyCert.weakPowerSub Breakdown.SteadyCert.defectRightSide

theorem heldUnique_holds : Breakdown.SteadyCert.HeldUniqueStatement :=
  Breakdown.SteadyCert.heldUnique ChainInternal.aprioriBound_holds Breakdown.SteadyCert.secondOrderLinear Breakdown.SteadyCert.productSquare

theorem heldQuadraticL2_holds : Breakdown.SteadyCert.HeldQuadraticL2Statement :=
  Breakdown.SteadyCert.heldQuadraticL2_of Breakdown.SteadyCert.quadraticSquareIntegrable

theorem heldResidualClass_holds : Breakdown.SteadyCert.HeldResidualClassStatement :=
  Breakdown.SteadyCert.heldResidualClass_of Breakdown.SteadyCert.profileEmbedData Breakdown.SteadyCert.weakPowerClass_holds Breakdown.SteadyCert.gradientClass_holds

theorem heldResidualSquare_holds : Breakdown.SteadyCert.HeldResidualSquareStatement :=
  Breakdown.SteadyCert.heldResidualSquare_of ChainInternal.heldQuadraticL2_holds ChainInternal.heldResidualClass_holds

theorem heldWeakLimit_holds : Breakdown.SteadyCert.HeldWeakLimitStatement :=
  Breakdown.SteadyCert.heldWeakLimit_of ChainInternal.heldResidualSquare_holds Breakdown.SteadyCert.heldStateLimitProved

theorem heldLimit_holds : Breakdown.SteadyCert.HeldLimitStatement :=
  Breakdown.SteadyCert.heldLimit_of Breakdown.SteadyCert.Internal.SolenoidalSplit.main Breakdown.SteadyCert.gradientOrthogonal ChainInternal.heldResidualSquare_holds ChainInternal.heldWeakLimit_holds

theorem heldMultiplierContinuous_holds : Breakdown.SteadyCert.HeldMultiplierContinuousStatement :=
  Breakdown.SteadyCert.heldMultiplierContinuous ChainInternal.heldExists_holds ChainInternal.heldUnique_holds ChainInternal.heldLimit_holds

theorem activeEnclosure_holds : Breakdown.SteadyCert.ActiveEnclosureStatement :=
  Breakdown.SteadyCert.activeEnclosure Breakdown.SteadyCert.gradientOrthogonal Breakdown.SteadyCert.testBoxSubset Breakdown.SteadyCert.quadraticSquareIntegrable

theorem heldZero_holds : Breakdown.SteadyCert.HeldZeroStatement :=
  Breakdown.SteadyCert.heldZero ChainInternal.heldMultiplierContinuous_holds ChainInternal.activeEnclosure_holds Breakdown.SteadyCert.stiffEnclosure Breakdown.SteadyCert.testBoxSubset

theorem heldWeakProfile_holds : Breakdown.SteadyCert.HeldWeakProfileStatement :=
  Breakdown.SteadyCert.heldWeakProfile Breakdown.SteadyCert.embedWeak Breakdown.SteadyCert.heldNonzero Breakdown.SteadyCert.gradientOrthogonal Breakdown.SteadyCert.quadraticSquareIntegrable

theorem certificateWeakProfile_holds : Breakdown.SteadyCert.CertificateWeakProfileStatement :=
  Breakdown.SteadyCert.certificateWeakProfile ChainInternal.heldZero_holds ChainInternal.heldWeakProfile_holds

theorem mildOfWeakProfile_holds : Breakdown.FracCert.MildOfWeakProfileStatement :=
  Breakdown.FracCert.mildOfWeakProfile_of Breakdown.FracCert.niceHeat Breakdown.FracCert.niceAnnihilator Breakdown.FracCert.bilinPairing Breakdown.FracCert.powerSimAdj Breakdown.FracCert.simAdjPairing Breakdown.FracCert.simAdjDeriv Breakdown.FracCert.niceSimAdjClosed Breakdown.FracCert.niceDriftClosed Breakdown.FracCert.simOpCompose

theorem mildSmoothing_holds : Breakdown.FracCert.MildSmoothingStatement :=
  Breakdown.FracCert.mildSmoothing_of Breakdown.FracCert.mildFirstGain Breakdown.FracCert.supFromGain Breakdown.FracCert.mildMomentStep

theorem profileMoments_holds : Breakdown.FracCert.ProfileMomentsStatement :=
  Breakdown.FracCert.profileMoments_of ChainInternal.mildOfWeakProfile_holds ChainInternal.mildSmoothing_holds Breakdown.FracCert.simOpCompose Breakdown.FracCert.simOpMoments

theorem pressureGradientSquare_holds : Breakdown.FracCert.PressureGradientSquareStatement :=
  Breakdown.FracCert.pressureGradientSquare Breakdown.FracCert.symbolL1OfMoments

theorem residualNice_holds : Breakdown.FracCert.ResidualNiceStatement :=
  Breakdown.FracCert.residualNice_of Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments ChainInternal.pressureGradientSquare_holds

theorem residualGradient_holds : Breakdown.FracCert.ResidualGradientStatement :=
  Breakdown.FracCert.residualGradient Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem weakProfileRegular_holds : Breakdown.FracCert.WeakProfileRegularStatement :=
  Breakdown.FracCert.weakProfileRegular_of Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments Breakdown.FracCert.lowFrequencyRemoval ChainInternal.pressureGradientSquare_holds ChainInternal.residualNice_holds ChainInternal.residualGradient_holds

theorem heatDivBound_holds : Breakdown.FracCert.HeatDivBoundStatement :=
  Breakdown.FracCert.heatDivBound_of Breakdown.FracCert.FarFieldWeightedInternal.kernelDecayHolds Breakdown.FracCert.FarFieldWeightedInternal.kernelScalingHolds

theorem farFieldBound_holds : Breakdown.FracCert.FarFieldBoundStatement :=
  Breakdown.FracCert.farFieldBound_of ChainInternal.heatDivBound_holds Breakdown.FracCert.heatDivRegular

theorem farFieldPairing_holds : Breakdown.FracCert.FarFieldPairingStatement :=
  Breakdown.FracCert.farFieldPairing_of_regular Breakdown.FracCert.heatDivRegular

theorem farFieldGradientFree_holds : Breakdown.FracCert.FarFieldGradientFreeStatement :=
  Breakdown.FracCert.farFieldGradientFree Breakdown.FracCert.FarFieldWeightedInternal.kernelDecayHolds

theorem fixedPointAnnulus_holds : Breakdown.FracCert.FixedPointAnnulusStatement :=
  Breakdown.FracCert.fixedPointAnnulus_of ChainInternal.farFieldBound_holds Breakdown.FracCert.profileInverseWeight Breakdown.FracCert.farFieldWeighted Breakdown.FracCert.profileMildForm ChainInternal.farFieldPairing_holds Breakdown.FracCert.profileGradientFree ChainInternal.farFieldGradientFree_holds

theorem profileFixedPoint_holds : Breakdown.FracCert.ProfileFixedPointStatement :=
  Breakdown.FracCert.profileFixedPoint_of_annulus ChainInternal.farFieldBound_holds Breakdown.FracCert.profileInverseWeight Breakdown.FracCert.farFieldWeighted ChainInternal.fixedPointAnnulus_holds

theorem profileDecayBase_holds : Breakdown.FracCert.ProfileDecayBaseStatement :=
  Breakdown.FracCert.profileDecayBase_of ChainInternal.profileFixedPoint_holds ChainInternal.farFieldBound_holds Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments Breakdown.FracCert.FarFieldWeightedInternal.kernelDecayHolds

theorem profileDecayStep_holds : Breakdown.FracCert.ProfileDecayStepStatement :=
  Breakdown.FracCert.profileDecayStep_of ChainInternal.profileFixedPoint_holds ChainInternal.farFieldBound_holds Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments ChainInternal.profileDecayBase_holds

theorem homogeneousMultiplier_holds : Breakdown.FracCert.HomogeneousMultiplierStatement :=
  Breakdown.FracCert.homogeneousMultiplier_of Breakdown.FracCert.ringCutoff Breakdown.FracCert.dyadicSplit Breakdown.FracCert.dyadicPieceBound Breakdown.FracCert.dyadicSum

theorem powerDecay_holds : Breakdown.FracCert.PowerDecayStatement :=
  Breakdown.FracCert.powerDecay_of ChainInternal.homogeneousMultiplier_holds Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem pressureTrace_holds : Breakdown.FracCert.PressureTraceStatement :=
  Breakdown.FracCert.DecayPressureTrace.pressureTrace_of Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem productWeightedSmooth_holds : Breakdown.FracCert.ProductWeightedSmoothStatement :=
  Breakdown.FracCert.DecayPressureTrace.productWeightedSmooth_of Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem pressureRepresentation_holds : Breakdown.FracCert.PressureRepresentationStatement :=
  Breakdown.FracCert.DecayPressureRep.pressureRepresentation_of Breakdown.FracCert.symbolL1OfMoments

theorem modelPressureDecay_holds : Breakdown.FracCert.ModelPressureDecayStatement :=
  Breakdown.FracCert.DecayPressureModel.modelPressureDecay_of ChainInternal.homogeneousMultiplier_holds ChainInternal.productWeightedSmooth_holds ChainInternal.pressureRepresentation_holds

theorem pressureModel_holds : Breakdown.FracCert.PressureModelStatement :=
  Breakdown.FracCert.pressureModel_of ChainInternal.pressureTrace_holds ChainInternal.modelPressureDecay_holds Breakdown.FracCert.symbolL1OfMoments

theorem powerDivergenceFree_holds : Breakdown.FracCert.PowerDivergenceFreeStatement :=
  Breakdown.FracCert.powerDivergenceFree_of Breakdown.FracCert.symbolL1OfMoments

theorem residualDivergence_holds : Breakdown.FracCert.ResidualDivergenceStatement :=
  Breakdown.FracCert.residualDivergence_of ChainInternal.powerDivergenceFree_holds ChainInternal.powerDecay_holds Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem pressureDecay_holds : Breakdown.FracCert.PressureDecayStatement :=
  Breakdown.FracCert.pressureDecay_of_parts ChainInternal.pressureModel_holds ChainInternal.residualDivergence_holds Breakdown.FracCert.DecayPressureVanish.decayingGradientVanishes ChainInternal.powerDecay_holds

theorem profileNonzero_holds : Breakdown.FracCert.ProfileNonzeroStatement :=
  Breakdown.FracCert.profileNonzero_of Breakdown.FracCert.symbolL1OfMoments Breakdown.FracCert.fieldSmoothOfMoments

theorem weakToProfile_holds : Breakdown.FracCert.WeakToProfileStatement :=
  Breakdown.FracCert.weakToProfile_of ChainInternal.profileMoments_holds ChainInternal.weakProfileRegular_holds ChainInternal.profileDecayBase_holds ChainInternal.profileDecayStep_holds ChainInternal.powerDecay_holds ChainInternal.pressureDecay_holds ChainInternal.profileNonzero_holds

end ChainInternal

theorem fracCertificate_profile_chain (hC : CertificateWeakProfileStatement)
    (hW : FracCert.WeakToProfileStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) (h : FracCertificateHypothesis α) :
    RotatingFractionalProfileExists α :=
  hW α hα₁ hα₂ (hC α hα₁ hα₂ h)

theorem fracCertificate_profile_proved (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) (h : FracCertificateHypothesis α) :
    RotatingFractionalProfileExists α :=
  fracCertificate_profile_chain ChainInternal.certificateWeakProfile_holds ChainInternal.weakToProfile_holds α hα₁ hα₂ h

end Breakdown.SteadyCert
