/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.Frac.RDilation
public import NavierStokes.Unforced.Frac.RDecayEmbed
public import NavierStokes.Unforced.Frac.RBilinTestCompact
public import NavierStokes.Unforced.Frac.NNiceField
public import NavierStokes.Unforced.Frac.POrbit
public import NavierStokes.Unforced.Frac.PWeak
public import NavierStokes.Unforced.Frac.PMomentum
public import NavierStokes.Unforced.Frac.PTimeBound
public import NavierStokes.Unforced.Frac.PSlice
public import NavierStokes.Unforced.Frac.PFlow
public import NavierStokes.Unforced.Frac.PAxial
public import NavierStokes.Unforced.Frac.PUnitViscosity
public import NavierStokes.Unforced.Frac.PProfileIff
public import NavierStokes.Unforced.Frac.ScaledExports
public import NavierStokes.Unforced.Frac.ScaledOrbitNorm
public import NavierStokes.Unforced.Frac.OpExports
public import NavierStokes.Unforced.Frac.OpCovariance
public import NavierStokes.Unforced.Frac.OpRemainder
public import NavierStokes.Unforced.Frac.OpNormalizer
public import NavierStokes.Unforced.Frac.OpSymbolScalar
public import NavierStokes.Unforced.Frac.TorusExports
public import NavierStokes.Unforced.Frac.TorusHeat
public import NavierStokes.Unforced.Frac.TorusKernel
public import NavierStokes.Unforced.Frac.TorusKernelBound
public import NavierStokes.Unforced.Frac.TorusForce
public import NavierStokes.Unforced.Frac.TorusSource
public import NavierStokes.Unforced.Frac.TorusCoef
public import NavierStokes.Unforced.Frac.TorusPlaneWave
public import NavierStokes.Unforced.Frac.TorusSymmetry
public import NavierStokes.Unforced.Frac.TorusForceSmoothing
public import NavierStokes.Unforced.Frac.TorusForced
public import NavierStokes.Unforced.Frac.TorusSelfSimilar
public import NavierStokes.Unforced.Frac.TorusSelfSimilarDecay
public import NavierStokes.Unforced.Frac.TorusApproxField
public import NavierStokes.Unforced.Frac.TorusApproxLinks
public import NavierStokes.Unforced.Frac.TorusPointwiseBound
public import NavierStokes.Unforced.Frac.TorusResidualCore
public import NavierStokes.Unforced.Frac.TorusResidualShell
public import NavierStokes.Unforced.Frac.TorusResidualOuter
public import NavierStokes.Unforced.Frac.TorusResidualOuterBound
public import NavierStokes.Unforced.Frac.TorusResidual
public import NavierStokes.Unforced.Frac.TorusPeriodizationTail
public import NavierStokes.Unforced.Frac.TorusApproxForced
public import NavierStokes.Unforced.Frac.TorusApproxResidual
public import NavierStokes.Unforced.Frac.TorusApproximants
public import NavierStokes.Unforced.Frac.TorusShellR3
public import NavierStokes.Unforced.Frac.TorusShellTorus
public import NavierStokes.Unforced.Frac.TorusShellLambda
public import NavierStokes.Unforced.Frac.TorusHeatSolenoidalCont
public import NavierStokes.Unforced.Frac.TorusChainR3
public import NavierStokes.Unforced.Frac.TorusChainTorus
public import NavierStokes.Unforced.Frac.TorusOpNorm
public import NavierStokes.Unforced.Frac.TorusBaseInverse
public import NavierStokes.Unforced.Frac.TorusCompareChain
public import NavierStokes.Unforced.Frac.TorusCompareLambda
public import NavierStokes.Unforced.Frac.TorusCompareHeatSolenoidal
public import NavierStokes.Unforced.Frac.TorusCompareEntryR3
public import NavierStokes.Unforced.Frac.TorusCompareEntryTorus
public import NavierStokes.Unforced.Frac.TorusCompareFrame
public import NavierStokes.Unforced.Frac.TorusHeatCompareAssembly
public import NavierStokes.Unforced.Frac.TorusHeatCompareTorus
public import NavierStokes.Unforced.Frac.TorusHeatCompareInverse
public import NavierStokes.Unforced.Frac.TorusHeatCompareProj
public import NavierStokes.Unforced.Frac.TorusHeatCompareDensity
public import NavierStokes.Unforced.Frac.TorusCompareSeedEntry
public import NavierStokes.Unforced.Frac.TorusCompareTail
public import NavierStokes.Unforced.Frac.TorusCompareLambdaAssembly
public import NavierStokes.Unforced.Frac.TorusCompareFinal
public import NavierStokes.Unforced.Frac.TorusGlue
public import NavierStokes.Unforced.Frac.TorusGlueUnbounded
public import NavierStokes.Unforced.Torus.SeqOps
public import NavierStokes.Unforced.Torus.SeqPerturbation
public import NavierStokes.Unforced.Torus.InverseAlgebra
public import NavierStokes.Unforced.Torus.TestLift
public import NavierStokes.Unforced.Torus.ToVLinear
public import NavierStokes.Unforced.Torus.Transplant
public import NavierStokes.Unforced.Torus.ShellR3
public import NavierStokes.Unforced.Torus.CompareInvSeries
public import NavierStokes.Unforced.Torus.CompareSplit
public import NavierStokes.Unforced.Torus.CompareDilate
public import NavierStokes.Unforced.Torus.Cutoff
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Torus.HeatComparisonPartition
public import NavierStokes.Unforced.Torus.HeatComparisonStep
public import NavierStokes.Unforced.Torus.HeatComparisonSeries
public import NavierStokes.Unforced.Torus.HeatComparisonCoef
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.GradSixDecay
public import NavierStokes.Unforced.Transfer.Exports
public import NavierStokes.Unforced.Transfer.VarConstIntegral
public import NavierStokes.Unforced.Transfer.Restrict
public import NavierStokes.Unforced.Frac.RWeakInX
public import NavierStokes.Unforced.Frac.NNiceDense
public import NavierStokes.Unforced.Frac.NNiceEmbed
public import NavierStokes.Unforced.Frac.NNicePairing
public import NavierStokes.Unforced.Frac.RBilinShiftCont
public import NavierStokes.Unforced.Frac.TorusCompareSeedAssembly
public import NavierStokes.Unforced.Frac.TorusOpDiff
public import NavierStokes.Unforced.Frac.TorusCompareWindow
public import NavierStokes.Unforced.Frac.RMildOfWeak
public import NavierStokes.Unforced.Frac.TorusApproxClose
public import NavierStokes.Unforced.Frac.TorusCutoffGrad
public import NavierStokes.Unforced.Frac.TorusCutoffMass
public import NavierStokes.Unforced.Frac.TorusApproxSizes
public import NavierStokes.Unforced.Frac.TorusApproxDatum
public import NavierStokes.Unforced.Frac.TorusAssembly
import PDE.Analysis.Complex.Definitions

/-!
# The fractional breakdown on the torus from a rotating profile: all parts closed

## Motivation

The assembly on the torus takes 31 propositions as hypotheses, and each proof module takes
others. Do they all hold, so that a rotating profile alone gives the statement on the torus?
This module feeds the proofs into each other and ends with the theorem behind the headline
`Breakdown.fractional_breakdown_on_torus`. It serves the analogue with fractional
dissipation of the statement on the torus (question `unforced`).

## The idea

The module contains no analysis. It imports the proof modules of the fractional torus chain
and the modules of the folders `Torus`, `FreqTr` and `Transfer` that the chain reuses, and
it closes one proposition after another in the order of their dependencies: the properties
of the operator and of the self-similar solution, the residual bound, the operators on `V`,
the chain identities, the heat comparison, the comparison of the linearized problems, the
approximate pieces. The result is `FracTorusBlowup α` from a rotating profile. A last step,
proved elsewhere, turns the unbounded mild solution into the statement that no global smooth
solution with periodic velocity exists, for every viscosity.

## Main results

* **all** `Breakdown.fracBreakdownOnTorus`: for `1 < α < 5/4`, if a rotating profile exists
  (`RotatingFractionalProfileExists α`), then `FractionalBreakdownOnTorus α` holds: for
  every `ν > 0` there is a smooth divergence-free `u₀` of period one in each coordinate such
  that no pair `(u, p)` smooth on `[0, ∞) × ℝ³` solves the fractional equation with
  viscosity `ν` from `u₀` with `u(t)` periodic for all `t ≥ 0`.
* **all** `Breakdown.Periodic.fracTorusBlowup_holds`: for `1 < α < 5/4`, a rotating profile
  gives `FracTorusBlowup α`, an unbounded mild solution in `V` from smooth periodic data.
* **all** `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracApproxResidualBound_holds`:
  for `1 < α < 5/4` the residual of the periodic approximate solution is at most
  `K (T-t)^(-(2 - 3/(2α)))`.
* **all** `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracBaseInverse_holds`,
  `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracComparisonSmall_holds`: for `α > 1`,
  the right inverse on `ℝ³` and the closeness of the factored operators for small `T`.
* **all** `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracApproxClose_holds`,
  `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracApproxSizes_holds`,
  `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracDatumClose_holds`: for `1 < α < 5/4`,
  the three statements on the approximate pieces for small `T`.
* **all** `Breakdown.Periodic.TorusBlowupAssembly.Internal.fracProfileOrbit_holds`: the
  embedded slices of a rotating profile with viscosity one form an orbit (`FracProfileOrbit`).
* and 36 further theorems of the same kind, each closing one proposition for `α > 1` or for
  `1 < α < 5/4`.

## Relations

The assembly is `Breakdown.Periodic.fracTorusBlowup_of_parts` of
`NavierStokes.Unforced.Frac.TorusAssembly`; the last step is
`Breakdown.Periodic.fractionalBreakdownOnTorus_of_torusBlowup`. The module imports more than
a hundred modules, among them `NavierStokes.Unforced.Frac.RExports`,
`NavierStokes.Unforced.Frac.OpExports`, `NavierStokes.Unforced.Frac.ScaledExports`,
`NavierStokes.Unforced.Frac.TorusExports` and `NavierStokes.Unforced.Transfer.Exports`.
`NavierStokes.Unforced.Solution` and `NavierStokes.Unforced.Frac.Main` use
`Breakdown.fracBreakdownOnTorus`.

## What stays open

The existence of a rotating fractional profile. It is the only hypothesis of the two end
theorems, and Lean does not prove it. The statement says that no global smooth solution with
periodic velocity exists; it does not give a blowup time or a rate.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic.TorusBlowupAssembly.Internal

theorem fracSelfSimilarSolves_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracSelfSimilarSolves α :=
  fracSelfSimilarSolves_of α h1 h2 axialRotationSpec covariance

theorem fracSelfSimilarDecay_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracSelfSimilarDecay α :=
  fracSelfSimilarDecay_of α h1 h2 (fracSelfSimilarSolves_holds α h1 h2) axialRotationSpec covariance

theorem fracApproxFieldProperties_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracApproxFieldProperties α :=
  fracApproxFieldProperties_of α (fracSelfSimilarSolves_holds α h1 h2) homotopyCurl

theorem fracApproxLinks_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) : FracApproxLinks α :=
  fracApproxLinks α h1 (fracApproxFieldProperties_holds α h1 h2) (freqTrSeriesSpec coefDeriv)

theorem fracPointwiseBound_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) : FracPointwiseBound α :=
  fracPointwiseBound_of α h1 (by linarith) remainderBound normalizer

theorem fracApproxFieldThirdBound_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracApproxFieldThirdBound α := by
  intro a U P hU
  obtain ⟨C, -, hC⟩ := fracApproxField_bounds α h1 h2 (fracSelfSimilarDecay_holds α h1 h2)
    (fracApproxFieldProperties_holds α h1 h2) a U P hU
  exact ⟨C, fun T t hT hT1 ht htT x hx => (hC T t hT hT1 ht htT x).2 hx⟩

theorem fracSpaceResidualBound_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracSpaceResidualBound α :=
  fracSpaceResidualBound_of α
    (fracResidualCore_of α h1 h2 (fracSelfSimilarSolves_holds α h1 h2)
      (fracSelfSimilarDecay_holds α h1 h2) (fracApproxFieldProperties_holds α h1 h2)
      (fracPointwiseBound_holds α h1 h2) additivity remainderIntegrable covariance
      (fracApproxFieldThirdBound_holds α h1 h2))
    (fracResidualShell_of α h1 h2 (fracSelfSimilarSolves_holds α h1 h2)
      (fracSelfSimilarDecay_holds α h1 h2) (fracApproxFieldProperties_holds α h1 h2)
      (fracPointwiseBound_holds α h1 h2) remainderIntegrable homotopyCurl)
    (fracResidualOuter_of α h1 h2 (fracSelfSimilarDecay_holds α h1 h2)
      (fracApproxFieldProperties_holds α h1 h2) (fracPointwiseBound_holds α h1 h2) remainderIntegrable)

theorem fracApproxResidualBound_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracApproxResidualBound α :=
  fracApproxResidualBound_of α h1 h2 (fracSpaceResidualBound_holds α h1 h2)
    (fracPeriodizationTail_of α h1 (by linarith) additivity remainderIntegrable normalizer)
    (fracApproxFieldProperties_holds α h1 h2) (fracSelfSimilarDecay_holds α h1 h2) covariance

theorem fracTorusForceAlgebra_holds (α : ℝ) (h1 : 1 < α) : FracTorusForceAlgebra α :=
  fracTorusForceAlgebra α h1.le (fracTorusHeatAlgebra α)

theorem fracTorusKernelAlgebra_holds (α : ℝ) (h1 : 1 < α) : FracTorusKernelAlgebra α :=
  fracTorusKernelAlgebra α h1.le (fracTorusHeatAlgebra α)

theorem fracSourceOpExists_holds (α : ℝ) (h1 : 1 < α) : FracSourceOpExists α :=
  fracSourceOpExists α h1 (fracTorusForceAlgebra_holds α h1)

theorem fracTorusLambdaBound_holds (α : ℝ) (h1 : 1 < α) : FracTorusLambdaBound α :=
  fracTorusLambdaBound α h1 (fracTorusForceAlgebra_holds α h1) (fracSourceOpExists_holds α h1)

theorem fracR3LambdaBound_holds (α : ℝ) (h1 : 1 < α) : FracR3LambdaBound α :=
  fracR3LambdaBound α h1 (Freq.fracPhi_holds α h1).1

theorem fracForceSmoothing_holds (α : ℝ) (h1 : 1 < α) : FracForceSmoothing α :=
  fracForceSmoothing_of α h1 (fracTorusHeatAlgebra α) (fracTorusForceAlgebra_holds α h1)

theorem fracForcedPeriodicIsMild_holds (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4) :
    FracForcedPeriodicIsMild α := by
  have h3 : α < 3 / 2 := by linarith
  exact fracForcedPeriodicIsMild_of α h1 h2 (fracTorusHeatAlgebra α) (fracTorusKernelAlgebra_holds α h1)
    (fracTorusKernelSharpBound_of α h1 (fracTorusKernelAlgebra_holds α h1))
    (coefFractional_of α (planeWaveEigen_of α h1 h3 (symbolScalar normalizer) normalizer)
      (periodicSymmetry_of α h1 h3 remainderBound))
    (fracTorusForceAlgebra_holds α h1) (fracForceSmoothing_holds α h1)

theorem fracApproxResidualSmall_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) :
    FracApproxResidualSmall α hα :=
  fracApproxResidualSmall α hα h2 (fracApproxFieldProperties_holds α hα h2)
    (fracApproxResidualBound_holds α hα h2) (fracApproxLinks_holds α hα h2)
    (fracApproxForcedSolution_of α hα h2 (fracApproxFieldProperties_holds α hα h2) covariance
      remainderIntegrable)
    (fracForcedPeriodicIsMild_holds α hα h2) (fracForceSmoothing_holds α hα)

theorem restrictR3Bound_holds : RestrictR3Bound :=
  restrictR3Bound Freq.velocity_holds Freq.partial_holds.2

theorem fracOperatorNormBounds_holds (α : ℝ) (hα : 1 < α) : FracOperatorNormBounds α hα :=
  fracOperatorNormBounds α hα seqOpSpec pieceCompSpec pieceConvSpec (fracR3LambdaBound_holds α hα)
    (fracTorusLambdaBound_holds α hα) restrictR3Bound_holds Freq.embedNormLinear_holds.2
    (fracHeatSolenoidalContinuous α hα) (FracCompareWindow.Internal.source_continuous hα)

theorem fracR3ChainEq_holds (α : ℝ) (hα : 1 < α) : FracR3ChainEq α :=
  fracR3ChainEq α hα (fracR3Factor α hα (Freq.fracBilinTestFormula α hα (Freq.fracBilin_holds α hα).1))
    (fracR3LambdaBound_holds α hα) seqOpSpec pieceCompSpec pieceConvSpec pieceOperator
    (fracHeatSolenoidalContinuous α hα)

theorem fracTorusChainEq_holds (α : ℝ) (hα : 1 < α) : FracTorusChainEq α hα :=
  fracTorusChainEq α hα
    (fracTorusFactor α hα (fracTorusKernelAlgebra_holds α hα) (fracTorusForceAlgebra_holds α hα)
      (fracSourceOpExists_holds α hα))
    (fracTorusLambdaBound_holds α hα) seqOpSpec pieceCompSpec pieceConvSpec pieceOperator
    (FracCompareWindow.Internal.source_continuous hα)

theorem fracBaseInverse_holds (α : ℝ) (hα : 1 < α) : FracBaseInverse α :=
  fracBaseInverse α hα scaledStepData seqOpSpec

theorem fracTailBound_holds (α : ℝ) (hα : 1 < α) : FracTailBound α hα :=
  fracTailBound α hα shiftChainNorm (fracOperatorNormBounds_holds α hα) restrictR3Bound_holds

theorem fracR3EntryFormula_holds (α : ℝ) (hα : 1 < α) : FracR3EntryFormula α :=
  fracR3EntryFormula α hα (fracR3ChainFormula α hα pieceOperator)
    (fracR3LambdaFormula α hα seqOpSpec pieceConvSpec (fracR3LambdaBound_holds α hα)
      (fracHeatSolenoidalContinuous α hα))
    (fracHeatSolenoidalShift α hα (Freq.fracHeatSemigroup α)) (fracHeatSolenoidalContinuous α hα)
    (fracR3LambdaBound_holds α hα)

theorem fracTorusEntryFormula_holds (α : ℝ) (hα : 1 < α) : FracTorusEntryFormula α hα :=
  fracTorusEntryFormula α hα (fracTorusChainFormula α hα pieceOperator)
    (fracTorusLambdaFormula α hα seqOpSpec pieceConvSpec (fracTorusLambdaBound_holds α hα)
      (FracCompareWindow.Internal.source_continuous hα))
    (fracTorusLambdaBound_holds α hα) (fracTorusForceAlgebra_holds α hα) (fracSourceOpExists_holds α hα)

theorem fracFrameChange_holds (α : ℝ) (hα : 1 < α) : FracFrameChange α :=
  fracFrameChange α hα (Freq.fracVelocityDilate_holds α hα) (Freq.fracDilationAlgebra_holds α hα)

theorem fracProjectedHeatComparison_holds (α : ℝ) (hα : 1 < α) : FracHeatSolenoidalComparison α :=
  fracHeatSolenoidalComparison_of α hα (partitionSumBound_of_step stepIntegral)
    (fracTorusSourceSeries_of α hα torusSeriesPointwise sourceCoefFormula
      (fracTorusForceAlgebra_holds α hα) (fracSourceOpExists_holds α hα))
    (fracR3ValueFormula_of α hα (fracHeatSolenoidalFactor α hα)) (fracSourceDensityBounds α hα)
    (fracSourceDensityIncrement α hα)

theorem fracFreeHeatComparison_holds (α : ℝ) (hα : 1 < α) : FracFreeHeatComparison α :=
  fracFreeHeatComparison_of α hα (partitionSumBound_of_step stepIntegral)
    (fracTorusFreeSeries_of α hα torusSeriesPointwise transplantCoefFormula coefDeriv transplantSmooth
      stepIntegral (fracTorusHeatAlgebra α) (fracFreeDensityBounds α hα))
    (fracR3FreeFormula α hα (Freq.fracHeatSemigroup α)) (fracFreeDensityBounds α hα)
    (fracFreeDensityIncrement α hα)

theorem fracEmbedDilate_holds (α : ℝ) (hα : 1 < α) : Freq.FracEmbedDilate α :=
  Freq.fracEmbedDilate α (by linarith) (Freq.fracDilationAlgebra_holds α hα)
    (Freq.decayFieldScale α (by linarith))

theorem fracR3SeedEntry_holds (α : ℝ) (hα : 1 < α) : FracR3SeedEntry α :=
  fracR3SeedEntry α hα invSeriesEntry seqOpSpec (fracR3ChainFormula α hα pieceOperator)
    (fracOperatorNormBounds_holds α hα) pieceOperator

theorem fracTorusSeedEntry_holds (α : ℝ) (hα : 1 < α) : FracTorusSeedEntry α hα :=
  fracTorusSeedEntry α hα invSeriesEntry seqOpSpec (fracTorusChainFormula α hα pieceOperator)
    (fracOperatorNormBounds_holds α hα) pieceOperator

theorem selfSimilarWeak_holds : SelfSimilarWeak :=
  selfSimilarWeak_of (selfSimilarMomentum axialRotationSpec)
    (selfSimilarTimeBound axialRotationSpec (selfSimilarMomentum axialRotationSpec)) rotatingSliceDecay
    (fun α h1 h2 => Freq.niceFieldProps α h1 h2)

theorem fracWindowBound_holds (α : ℝ) (hα : 1 < α) : FracWindowBound α hα :=
  fracWindowBound α hα (fracR3EntryFormula_holds α hα) (fracTorusEntryFormula_holds α hα)
    (fracFrameChange_holds α hα) splitIntegralBound (fracProjectedHeatComparison_holds α hα)
    (fracR3LambdaBound_holds α hα) (fracTorusLambdaBound_holds α hα) restrictR3Bound_holds
    (advectShellBounds Freq.gradSixDecay Freq.embedNormLinear_holds.1) (Freq.fracDilationAlgebra_holds α hα)
    (fracHeatSolenoidalContinuous α hα)

theorem fracSeedComparison_holds (α : ℝ) (hα : 1 < α) : FracSeedComparison α hα :=
  fracSeedComparison α hα (fracR3SeedEntry_holds α hα) (fracTorusSeedEntry_holds α hα) transplantDilate
    dilateTest (fracFreeHeatComparison_holds α hα) (fracEmbedDilate_holds α hα)
    (transplantNorm transplantSmooth) restrictR3Bound_holds seqOpSpec pieceCompSpec
    (fracOperatorNormBounds_holds α hα) (Freq.fracHeatSemigroup α) (Freq.fracDilationAlgebra_holds α hα)

theorem fracOpDiffBounds_holds (α : ℝ) (hα : 1 < α) : FracOpDiffBounds α hα :=
  fracOpDiffBounds α hα seqOpSpec pieceOperator

theorem fracCutoffClose_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) : FracCutoffClose α :=
  fun a U P hU =>
    ⟨fracCutoffGrad α hα h2 (fracApproxFieldProperties_holds α hα h2) (fracSelfSimilarDecay_holds α hα h2)
      a U P hU,
    fracCutoffMass α hα h2 (fracApproxFieldProperties_holds α hα h2) (fracSelfSimilarDecay_holds α hα h2)
      a U P hU⟩

theorem fracApproxClose_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) : FracApproxClose α :=
  fracApproxClose α hα h2 (transplantNorm transplantSmooth) transplantSmooth
    (fracApproxFieldProperties_holds α hα h2) (fracApproxLinks_holds α hα h2) (fracEmbedDilate_holds α hα)
    (Freq.fracDilationAlgebra_holds α hα)
    (Freq.fracDilationContinuous α (by linarith) (Freq.fracDilationAlgebra_holds α hα))
    rotatingSliceContinuous_holds (fracSelfSimilarDecay_holds α hα h2) (fracCutoffClose_holds α hα h2)

theorem fracApproxSizes_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) : FracApproxSizes α :=
  fracApproxSizes α hα h2 (transplantNorm transplantSmooth) (fracApproxFieldProperties_holds α hα h2)
    (fracApproxLinks_holds α hα h2) (fracSelfSimilarDecay_holds α hα h2)

theorem fracDatumClose_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) : FracDatumClose α :=
  fracDatumClose α hα h2 (transplantNorm transplantSmooth) transplantSmooth
    (fracApproxFieldProperties_holds α hα h2) (fracApproxLinks_holds α hα h2) toVAdd
    (fracSelfSimilarDecay_holds α hα h2)

theorem fracMildOfWeak_holds (α : ℝ) (hα : 1 < α) (h2 : α < 5 / 4) : Freq.FracMildOfWeak α := by
  have h3 : α < 3 / 2 := by linarith
  have hH := Freq.fracHeatSemigroup α
  have hB := Freq.fracBilin_holds α hα
  have hP := Freq.fracPhi_holds α hα
  have hF := Freq.fracPower_niceField α hα h3
  exact Freq.fracMildOfWeak_of α hα h3
    (Freq.fracWeakInX_of α hα h3 (Freq.niceFieldProps α hα h3) Freq.nicePairingByParts
      Freq.niceAdvectionTrilinear)
    (Freq.fracNiceGraphDense α hα h3 Freq.niceEmbedSymbol hF)
    (Freq.fracNiceEmbedPower α hα h3 Freq.niceEmbedSymbol hF)
    hH hB.1 hB.2 (Freq.fracBilinContinuous α hα hB.1 hB.2 hP.1 hP.2 hH) (Freq.fracBilinShift α hB.1 hH)
    hP.2 hP.1 (Freq.niceFieldProps α hα h3)

theorem fracComparisonSmall_holds (α : ℝ) (hα : 1 < α) : FracComparisonSmall α hα :=
  fracComparisonSmall_of_parts α hα
    (fracLambdaComparison α hα invSeriesEntry seqOpSpec pieceCompSpec (fracOperatorNormBounds_holds α hα)
      (fracWindowBound_holds α hα) (fracTailBound_holds α hα))
    (fracSeedComparison_holds α hα)

theorem fracProfileOrbit_holds : FracProfileOrbit :=
  fracProfileOrbit_of_weak selfSimilarWeak_holds fracMildOfWeak_holds

theorem fracGlueMild_holds (α : ℝ) (hα : 1 < α) : FracGlueMild α hα :=
  fracGlueMild_of α hα restrict concat shift


end Breakdown.Periodic.TorusBlowupAssembly.Internal

namespace Breakdown.Periodic

open TorusBlowupAssembly.Internal

theorem fracTorusBlowup_holds (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : RotatingFractionalProfileExists α) : FracTorusBlowup α :=
  fracTorusBlowup_of_parts α hα₁ hα₂ (Freq.fracFramework_holds α hα₁) fracProfileOrbit_holds unitViscosity
    profileExistsIff scaledOrbitNorm scaledOrbitBound scaledProfilePiece Freq.testDense_holds.2
    Freq.testSpan_holds (fracBaseInverse_holds α hα₁) (fracR3ChainEq_holds α hα₁)
    (fracTorusChainEq_holds α hα₁) (fracOpDiffBounds_holds α hα₁) (fracOperatorNormBounds_holds α hα₁)
    (testLiftExists Freq.testSpan_holds Freq.embedNormLinear_holds.2) (torusLiftExists toVAdd transplantSmooth)
    (fracComparisonSmall_holds α hα₁) (fracApproxLinks_holds α hα₁ hα₂)
    (fracApproxResidualSmall_holds α hα₁ hα₂) (fracApproxClose_holds α hα₁ hα₂)
    (fracApproxSizes_holds α hα₁ hα₂) (fracDatumClose_holds α hα₁ hα₂) toVAdd
    (fracApproximantExists α hα₁ scaledProfilePiece) transplantSmooth
    (seqPerturbation pieceOperator varConstIntegral) (fracGlueMild_holds α hα₁) (fracGlueUnbounded α hα₁)
    rightInversePerturb (shellInverseTransfer rightInversePerturb) seqOpSpec h

end Breakdown.Periodic

namespace Breakdown

theorem fracBreakdownOnTorus (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : RotatingFractionalProfileExists α) : FractionalBreakdownOnTorus α :=
  Periodic.fractionalBreakdownOnTorus_of_torusBlowup α hα₁ hα₂ (Periodic.fracTorusBlowup_holds α hα₁ hα₂ h)

end Breakdown
