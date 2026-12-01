/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.SpaceScaling
public import NavierStokes.Unforced.Frac.SpaceUnitBreakdown
public import NavierStokes.Unforced.Frac.PBlowup
public import NavierStokes.Unforced.Frac.POrbit
public import NavierStokes.Unforced.Frac.PWeak
public import NavierStokes.Unforced.Frac.PMomentum
public import NavierStokes.Unforced.Frac.PTimeBound
public import NavierStokes.Unforced.Frac.PSlice
public import NavierStokes.Unforced.Frac.PAxial
public import NavierStokes.Unforced.Frac.PUnitViscosity
public import NavierStokes.Unforced.Frac.PProfileIff
public import NavierStokes.Unforced.Frac.NNiceField
public import NavierStokes.Unforced.Frac.RegPowerGlue
public import NavierStokes.Unforced.Frac.RegPowerFlow
public import NavierStokes.Unforced.Frac.RegPowerLocal
public import NavierStokes.Unforced.Frac.RegPowerConcat
public import NavierStokes.Unforced.Frac.RegPowerPersist
public import NavierStokes.Unforced.Frac.RegPowerApriori
public import NavierStokes.Unforced.Frac.RegPowerIdentify
public import NavierStokes.Unforced.Frac.RegPowerSolution
public import NavierStokes.Unforced.Frac.RegPowerMildMapBasic
public import NavierStokes.Unforced.Frac.RegPowerMildMapEst
public import NavierStokes.Unforced.Frac.RegPowerMildMapCurve
public import NavierStokes.Unforced.Frac.RegPowerMildIntegralCurve
public import NavierStokes.Unforced.Frac.RegPowerMildGain
public import NavierStokes.Unforced.Frac.RegPowerHeatPart
public import NavierStokes.Unforced.Frac.RegPowerHeatGain
public import NavierStokes.Unforced.Frac.RegPowerHeatWeight
public import NavierStokes.Unforced.Frac.RegPowerHeatBasic
public import NavierStokes.Unforced.Frac.RegPowerDissipation
public import NavierStokes.Unforced.Frac.RegPowerEnergy
public import NavierStokes.Unforced.Frac.RegPowerPointwise
public import NavierStokes.Unforced.Frac.RegPowerMild
public import NavierStokes.Unforced.Frac.RegPowerBilinIntegral
public import NavierStokes.Unforced.Frac.RegPowerBilinPhys
public import NavierStokes.Unforced.Frac.RegPowerHeatSolenoidal
public import NavierStokes.Unforced.Frac.RegPowerPhysCurve
public import NavierStokes.Unforced.Frac.RegPowerWeightCurve
public import NavierStokes.Unforced.Frac.RegPowerPressure
public import NavierStokes.Unforced.Frac.RegPowerPhysPower
public import NavierStokes.Unforced.Frac.TorusPlaneWave
public import NavierStokes.Unforced.Frac.OpSymbolScalar
public import NavierStokes.Unforced.Frac.OpNormalizer
public import NavierStokes.Unforced.Frac.SpaceRestrict
public import NavierStokes.Unforced.Frac.SpaceUniqueness
public import NavierStokes.Unforced.Frac.SpaceEnergy
public import NavierStokes.Unforced.Frac.SpacePressureDiff
public import NavierStokes.Unforced.Frac.SpacePressureIdentity
public import NavierStokes.Unforced.Frac.SpacePressureCont
public import NavierStokes.Unforced.Frac.SpacePressureMollify
public import NavierStokes.Unforced.Frac.SpacePressureTraceSecondDeriv
public import NavierStokes.Unforced.Frac.SpacePressureAverage
public import NavierStokes.Unforced.Frac.SpacePressureTime
public import NavierStokes.Unforced.Frac.SpaceForced
public import NavierStokes.Unforced.Frac.SpaceSolenoidal
public import NavierStokes.Unforced.Frac.SpaceWeakCont
public import NavierStokes.Unforced.Frac.SpaceMollify
public import NavierStokes.Unforced.Frac.SpaceDecay
public import NavierStokes.Unforced.Frac.SpaceDifference
public import NavierStokes.Unforced.Frac.SpaceLowerBound
public import NavierStokes.Unforced.Frac.SpaceLocalization
public import NavierStokes.Unforced.Frac.SpaceSixth
public import NavierStokes.Unforced.Frac.SpaceGradient
public import NavierStokes.Unforced.Frac.OpExports
public import NavierStokes.Unforced.Frac.OpCovariance
public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.Frac.ScaledExports
public import NavierStokes.Unforced.Frac.SpaceOrbitRate
public import NavierStokes.Unforced.Frac.RMildOfWeak
public import NavierStokes.Unforced.Frac.RWeakInX
public import NavierStokes.Unforced.Frac.NNiceDense
public import NavierStokes.Unforced.Frac.NNiceEmbed
public import NavierStokes.Unforced.Frac.NNicePairing
public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.Frac.RBilinShiftCont
import PDE.Analysis.Complex.Definitions

/-!
# The fractional statement on `ℝ³` from a rotating profile

## Motivation

This module is the end of the fractional chain on `ℝ³`. It closes the statements of the
modules `Space*`, `RegPower*`, `P*`, `R*`, `N*` and `Scaled*` and derives: for `1 < α < 5/4`,
a rotating profile implies that for every viscosity some smooth datum with compact support
has no global smooth solution of bounded energy. It is the headline theorem of the analogue
with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

The module only composes. Three groups are closed first: uniqueness of smooth solutions of
bounded energy (pressure, the dissipation as a force, the difference estimate); regularity
(a mild solution from a test field is a smooth solution with bounded energy, velocity and
gradient); and the passage from weak to mild solutions. Then the chain runs as for the
equations with the Laplacian. The profile, rescaled to unit viscosity, gives an orbit. The
transfer theorem gives a mild solution `u` from a test field `φ` that converges to the orbit.
If a global smooth solution `v` of bounded energy from `φ` existed, then for each `t < 1` the
mild solution would be smooth on `[0, (t + 1)/2]` and equal to `v` by uniqueness; `v` is
continuous on `[0, 1] × ℝ³`, which contradicts the convergence to a nonzero orbit. A scaling
gives every viscosity.

## Main results

* **all** `Breakdown.fracBreakdownOnSpace`: for `1 < α < 5/4`,
  `RotatingFractionalProfileExists α` implies `FractionalBreakdownOnSpace α`.
* **all** `Breakdown.FracInternal.SpaceAssembly.breakdownOnSpace_of_mild`,
  `Breakdown.FracInternal.SpaceAssembly.unitBreakdown_of_mild`: the same conclusion, and the
  statement for unit viscosity, with `FracMildOfWeak` for all exponents in `(1, 5/4)` as a
  hypothesis.
* **all** `Breakdown.FracInternal.SpaceAssembly.mildOfWeak`: for `1 < α < 3/2`,
  `Freq.FracMildOfWeak α`: a weak solution is a mild solution in `Freq.X`.
* **all** `Breakdown.FracInternal.SpaceAssembly.mildRegular`: for `1 < α < 3/2`,
  `FracMildRegularStatement α`.
* **all** `Breakdown.FracInternal.SpaceAssembly.uniqueness`: `FracUniquenessStatement`: for
  `1 < α < 5/4`, two smooth solutions on `[0, T]` with bounded energy and the same datum
  agree if one of them has bounded velocity and gradient.
* **all** `Breakdown.FracInternal.SpaceAssembly.selfSimilarWeak`: `SelfSimilarWeak`.
* **all** `Breakdown.FracInternal.SpaceAssembly.forced`,
  `Breakdown.FracInternal.SpaceAssembly.difference`: `FracForcedStatement` and
  `FracDifferenceStatement`.

The other 14 public declarations close the remaining statements of the regularity theory
(`heatIntegral`, `fixedPoint`, `localExistence`, `persist`, `apriori`, `flow`, `bilinPhys`,
`identify`, `weightCurve`, `solutionOn`), the pressure difference, the gradient bound, and
the orbit and the mild solution of the profile.

## Relations

The module imports 75 modules of the folder. `fracBreakdownOnSpace` is used by
`NavierStokes.Unforced.FracCell.FinalChain`
(`Breakdown.CellCert.FinalChain.breakdown_of_cellHypothesis`) and by
the file `Solution.lean` of the library, which states the headline theorem
`fractional_breakdown_on_space`.

## What stays open

`Breakdown.RotatingFractionalProfileExists` is a hypothesis that this module does not prove.
The theorem says that no global smooth solution of bounded energy exists from some datum; it
does not state a blowup time or a rate. It is for `1 < α < 5/4`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal.SpaceAssembly

theorem pressureDifference : ForcedPressureDifferenceStatement :=
  forcedPressureDifference_of
    (forcedPressureIdentity_of forcedPressureContinuity
      (forcedPressureMollify_of forcedScalarTraceSecondDeriv)
      (forcedPressureAverage_of forcedTimeIdentity forcedPressureContinuity))

theorem forced : FracForcedStatement :=
  fracForced_of symmetryCompact
    (fracWeakSolenoidal_of symmetryCompact fracCompactDecay covariance)
    (fracWeakContinuity_of fracCompactDecay) fracMollifyPairing remainderIntegrable

theorem gradientBound : FracGradientBoundStatement :=
  fracGradientBound_of symbol

theorem difference : FracDifferenceStatement :=
  fracDifference_of
    (fracCutoffLowerBound_of fracLocalization gradientBound fracCompactDecay covariance)
    (fracSixthNorm_of gradientBound) gradientBound

theorem uniqueness : FracUniquenessStatement :=
  fracUniqueness_of forcedLocalEnergy pressureDifference forced difference symmetryCompact
    additivity remainderIntegrable

theorem heatIntegral (α : ℝ) (hα : 1 < α) : SmoothFlow.PowerHeatIntegralStatement α :=
  SmoothFlow.powerHeatIntegral_of α hα (SmoothFlow.powerHeatWeight α hα)

theorem fixedPoint (α : ℝ) (hα : 1 < α) : SmoothFlow.PowerFixedPointStatement α :=
  SmoothFlow.powerFixedPoint_of α hα (SmoothFlow.powerMildMapBasic α)
    (SmoothFlow.powerMildMapEst_of α hα (heatIntegral α hα) (SmoothFlow.powerHeatBasic α hα))
    (SmoothFlow.powerMildMapCurve_of α hα
      (SmoothFlow.powerMildIntegralCurve α hα (SmoothFlow.powerHeatBasic α hα)
        (SmoothFlow.powerHeatWeight α hα))
      (SmoothFlow.powerHeatPart_holds α hα))

theorem localExistence (α : ℝ) (hα : 1 < α) : SmoothFlow.PowerLocalStatement α :=
  SmoothFlow.powerLocal_of α hα (fixedPoint α hα) (SmoothFlow.powerMildMapBasic α)

theorem persist (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : SmoothFlow.PowerPersistStatement α :=
  SmoothFlow.powerPersist_of α hα
    (SmoothFlow.powerMildGain_of α hα hα2 (SmoothFlow.powerHeatGain α hα)
      (SmoothFlow.powerHeatPart_holds α hα))
    (SmoothFlow.powerHeatPart_holds α hα)

theorem apriori (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : SmoothFlow.PowerAprioriStatement α :=
  SmoothFlow.powerApriori_of α hα
    (SmoothFlow.powerDissipation_of α hα hα2
      (SmoothFlow.powerEnergyInequality_of α hα (SmoothFlow.powerPointwiseDeriv α hα))
      (SmoothFlow.powerAEMeas_of α hα (SmoothFlow.powerPointwiseDeriv α hα)))
    (SmoothFlow.powerHsMild_of α hα (SmoothFlow.powerEnormMild α hα))

theorem flow (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : SmoothFlow.PowerFlowStatement α :=
  SmoothFlow.powerFlow_of α hα (localExistence α hα) (SmoothFlow.powerConcat α hα) (persist α hα hα2)
    (apriori α hα hα2)

theorem bilinPhys (α : ℝ) (hα : 1 < α) : SmoothFlow.PowerBilinPhysStatement α :=
  SmoothFlow.powerBilinPhys_of α hα (Freq.fracBilinH1_holds α hα) (SmoothFlow.powerSolenoidal α hα)

theorem identify (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : SmoothFlow.PowerIdentifyStatement α :=
  SmoothFlow.powerIdentify_of α hα hα2
    (SmoothFlow.powerBilinIntegral_of α hα (bilinPhys α hα)
      (SmoothFlow.powerBilinContinuous_of α hα (bilinPhys α hα) (SmoothFlow.powerSolenoidal α hα))
      (SmoothFlow.powerHeatX α))
    (SmoothFlow.powerHeatX α)

theorem weightCurve (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) :
    SmoothFlow.PowerWeightCurveStatement α :=
  SmoothFlow.powerWeightCurve_of α hα hα2 (SmoothFlow.powerPointwiseDeriv α hα)

theorem solutionOn (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) :
    SmoothFlow.PowerSolutionOnStatement α :=
  SmoothFlow.powerSolutionOn_of α hα
    (SmoothFlow.powerPhysCurve_of α hα hα2 (weightCurve α hα hα2)
      (SmoothFlow.powerPressureCurve_of α hα (weightCurve α hα hα2))
      (SmoothFlow.powerPhysPower_of α hα hα2
        (Periodic.planeWaveEigen_of α hα hα2 (symbolScalar normalizer) normalizer)))

theorem mildRegular (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : FracMildRegularStatement α :=
  fracMildRegular_of α hα hα2 (flow α hα hα2) (identify α hα hα2) (solutionOn α hα hα2)
    (Freq.fracBilin_holds α hα).2

theorem selfSimilarWeak : SelfSimilarWeak :=
  selfSimilarWeak_of (selfSimilarMomentum axialRotationSpec)
    (selfSimilarTimeBound axialRotationSpec (selfSimilarMomentum axialRotationSpec))
    rotatingSliceDecay Freq.niceFieldProps

theorem profileOrbit_of_mild (hM : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α) :
    FracProfileOrbit :=
  fracProfileOrbit_of_weak selfSimilarWeak hM

theorem mildBlowup_of_mild (hM : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α) :
    FracMildBlowup :=
  fracMildBlowup_of scaledTransferHolds (profileOrbit_of_mild hM) unitViscosity profileExistsIff
    rotatingSliceDecay

theorem unitBreakdown_of_mild (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (hM : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α) :
    FracSpaceUnitBreakdownStatement α :=
  fracSpaceUnitBreakdown_of α hα₁ hα₂ (mildBlowup_of_mild hM) (profileOrbit_of_mild hM)
    (mildRegular α hα₁ (by linarith)) fracRestrict uniqueness
    (fracOrbitRateFalse α hα₁ hα₂ (Freq.fracVelocityDilate_holds α hα₁))

theorem breakdownOnSpace_of_mild (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (hM : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α)
    (h : RotatingFractionalProfileExists α) : FractionalBreakdownOnSpace α :=
  fracScaling α (unitBreakdown_of_mild α hα₁ hα₂ hM h)

theorem mildOfWeak (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) : Freq.FracMildOfWeak α :=
  have hH := Freq.fracHeatSemigroup α
  have hB := Freq.fracBilin_holds α hα
  have hP := Freq.fracPhi_holds α hα
  have hF := Freq.fracPower_niceField α hα hα2
  Freq.fracMildOfWeak_of α hα hα2
    (Freq.fracWeakInX_of α hα hα2 (Freq.niceFieldProps α hα hα2) Freq.nicePairingByParts
      Freq.niceAdvectionTrilinear)
    (Freq.fracNiceGraphDense α hα hα2 Freq.niceEmbedSymbol hF)
    (Freq.fracNiceEmbedPower α hα hα2 Freq.niceEmbedSymbol hF)
    hH hB.1 hB.2
    (Freq.fracBilinContinuous α hα hB.1 hB.2 hP.1 hP.2 hH)
    (Freq.fracBilinShift α hB.1 hH) hP.2 hP.1 (Freq.niceFieldProps α hα hα2)

end FracInternal.SpaceAssembly

open FracInternal.SpaceAssembly in
theorem fracBreakdownOnSpace (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : RotatingFractionalProfileExists α) : FractionalBreakdownOnSpace α :=
  breakdownOnSpace_of_mild α hα₁ hα₂ (fun β hβ₁ hβ₂ => mildOfWeak β hβ₁ (by linarith)) h

end Breakdown
