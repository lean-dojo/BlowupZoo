/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Assembly
public import NavierStokes.Unforced.Torus.Reduction
public import NavierStokes.Unforced.Torus.BaseInverse
public import NavierStokes.Unforced.Torus.ChainR3
public import NavierStokes.Unforced.Torus.ChainTorus
public import NavierStokes.Unforced.Torus.OpBounds
public import NavierStokes.Unforced.Torus.TestLift
public import NavierStokes.Unforced.Torus.ToVLinear
public import NavierStokes.Unforced.Torus.Approximants
public import NavierStokes.Unforced.Torus.ApproxLinks
public import NavierStokes.Unforced.Torus.ApproxResidual
public import NavierStokes.Unforced.Torus.ApproxSizes
public import NavierStokes.Unforced.Torus.ApproxClose
public import NavierStokes.Unforced.Torus.InverseAlgebra
public import NavierStokes.Unforced.Torus.SeqPerturbation
public import NavierStokes.Unforced.Torus.SeqOps
public import NavierStokes.Unforced.Torus.Glue
public import NavierStokes.Unforced.Torus.GlueUnbounded
public import NavierStokes.Unforced.Torus.Transplant
public import NavierStokes.Unforced.Torus.TorusSeriesSmooth
public import NavierStokes.Unforced.Torus.HeatDivFreeCont
public import NavierStokes.Unforced.Torus.SourceCont
public import NavierStokes.Unforced.Torus.ShellTorus
public import NavierStokes.Unforced.Torus.ShellR3
public import NavierStokes.Unforced.Torus.HeatComparison
public import NavierStokes.Unforced.Torus.Residual
public import NavierStokes.Unforced.Torus.ApproxField
public import NavierStokes.Unforced.Torus.SelfSimilar
public import NavierStokes.Unforced.Torus.Cutoff
public import NavierStokes.Unforced.Torus.CompareFinal
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.FreqTrL1
public import NavierStokes.Unforced.FreqTr.FreqTrConjSym
public import NavierStokes.Unforced.FreqTr.GradSixDecay
public import NavierStokes.Unforced.FreqTr.EmbedDilate
public import NavierStokes.Unforced.FreqTr.EmbedRot
public import NavierStokes.Unforced.Profile.Orbit
public import NavierStokes.Unforced.Profile.SliceContinuity
public import NavierStokes.Unforced.Transfer.Exports
public import NavierStokes.Unforced.Spectral.RealDichotomy
import PDE.Analysis.Complex.Definitions

/-!
# From a profile to the breakdown statement on the torus

If a profile exists, then for every viscosity `ν > 0` there are smooth divergence-free data of
period one from which no smooth solution with periodic velocity starts. This is
`Breakdown.Periodic.breakdownOnTorus_of_profile`, which proves `BreakdownOnTorus` from
`PeriodicSimilarityProfileExists`. The proof supplies every other hypothesis of
`Breakdown.Periodic.torusBlowup_of_parts` from proved theorems, and the profile stays a hypothesis.
`NavierStokes.Unforced.Solution` states it as `Breakdown.breakdown_on_torus`, and
`NavierStokes.Unforced.CertTorus.TopStatements` applies it to a profile derived from a weak profile
under further hypotheses.

## Motivation

Does a profile give smooth periodic data from which no global smooth solution with periodic
velocity starts? This module closes the torus chain (question `unforced`): it supplies every
hypothesis of the assembly from the modules of the folder and from the whole-space
realization. Its theorem is the body of `Breakdown.breakdown_on_torus`.

## The idea

The proof is a composition. The assembly `torusBlowup_of_parts` needs a profile and 29
propositions. Each of them is proved in a module of this folder, of the transfer folder or of
the folder of the whole-space realization, often from other propositions. This module passes
them to each other: the realization on `Freq.X`, the orbit of the profile, the base inverse
from the spectral dichotomy, the two factorizations through shell data, the operator bounds,
the lifts of the seed, the comparison of the torus with `ℝ³`, the properties of the
approximate solution, the perturbation and the gluing. The result is the statement
`TorusBlowup` about one mild solution, which `breakdownOnTorus_of_torusBlowup` turns into
`BreakdownOnTorus`.

## Main results

* **all** `Breakdown.Periodic.breakdownOnTorus_of_profile`: if a profile exists
  (`PeriodicSimilarityProfileExists`), then for every viscosity `ν > 0` there is a smooth
  divergence-free initial velocity of period one in each coordinate from which no smooth
  solution on `[0, ∞) × ℝ³` with periodic velocity starts (`BreakdownOnTorus`).
* **all** `Breakdown.Periodic.approxFieldProperties_holds`,
  `Breakdown.Periodic.approxLinks_holds`: the propositions `ApproxFieldProperties` and
  `ApproxLinks`, without hypotheses.
* **all** `Breakdown.Periodic.r3LambdaBound_holds`,
  `Breakdown.Periodic.torusLambdaBound_holds`,
  `Breakdown.Periodic.operatorNormBounds_holds`: the propositions `R3LambdaBound`,
  `TorusLambdaBound` and `OperatorNormBounds`, without hypotheses.
* **all** `Breakdown.Periodic.isFreqTrRealization`: the realization `Freq.realization` has
  the bilinear term, heat semigroup, dilation, rotation, embedding and test space of the
  whole-space folder.

## Relations

The theorem composes `Breakdown.Periodic.torusBlowup_of_parts` and
`Breakdown.Periodic.breakdownOnTorus_of_torusBlowup` with the theorems of forty imported
modules, among them `Breakdown.Periodic.baseInverse`, `Breakdown.Periodic.comparisonSmall`,
`Breakdown.Periodic.seqPerturbation` and `Breakdown.Periodic.glueMild`.
`NavierStokes.Unforced.Solution` states it as `Breakdown.breakdown_on_torus`, and
`NavierStokes.Unforced.CertTorus.TopStatements` applies it to the profile that a weak profile
gives.

## What stays open

The existence of a profile. It is the hypothesis of the theorem, no profile is known in Lean,
and in this library only a certificate gives one; no certificate is released. The statement
says that no global smooth solution with periodic velocity exists from the data; the blowup
time and the rate are not part of it.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

/-- The realization `Breakdown.Freq.realization` satisfies `IsFreqTrRealization`. Its bilinear term,
heat semigroup, dilation, rotation, embedding and test space are `bilinX`, `heatX`, `dilX`, `rotX`,
`embedX` and `testSpan`. -/
theorem isFreqTrRealization : IsFreqTrRealization Freq.realization :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The cut-off field is smooth, divergence free and supported near the centre, with no hypothesis
left. This is `ApproxFieldProperties`: for every profile and `T > 0`, the cut-off self-similar field
and pressure are smooth for `t < T` and vanish at distance at least `1/8` from the centre of the
cell, and the field is divergence free and equals the self-similar solution within distance `1/16`.
The proof is `Breakdown.Periodic.approxFieldProperties` applied to
`Breakdown.Periodic.selfSimilarSolves`, `Breakdown.Periodic.homotopyCurl` and
`Breakdown.Periodic.cutoffDivergenceFree`. -/
theorem approxFieldProperties_holds : ApproxFieldProperties :=
  approxFieldProperties selfSimilarSolves homotopyCurl (cutoffDivergenceFree homotopyCurl)

/-- The approximate pieces follow their formula and consecutive pieces match, with no hypothesis
left. This is `ApproxLinks`: for every profile, `0 < T ≤ 1` and `0 < λ < 1`, the piece
`approxPiece W T λ n` at `s` is `(T λⁿ)^(1/4) toV` of the periodic approximate field at the time
`T - T λⁿ + T λⁿ s`, and the start of piece `n + 1` is `λ^(1/4)` times the end of piece `n`. The
proof is `Breakdown.Periodic.approxLinks` applied to
`Breakdown.Periodic.approxFieldProperties_holds`, `Breakdown.Periodic.transplantSmooth` and
`Breakdown.Periodic.freqTrSeriesSpec`. -/
theorem approxLinks_holds : ApproxLinks :=
  approxLinks approxFieldProperties_holds transplantSmooth (freqTrSeriesSpec coefDeriv)

/-- The source map `lambdaR3` on `ℝ³` is bounded by `C τ^(-3/4) ‖embedX φ‖ ‖ζ‖`, with no hypothesis
left. This is `R3LambdaBound`: one constant `C ≥ 0` works for every test field `φ`, every `b`, every
`τ > 0` and all shell data `ζ`. The proof is `Breakdown.Periodic.r3LambdaBound` applied to the
theorems that prove `Freq.FieldOpRealized`, `Freq.PhiBounds`, `Freq.VelocityDecay`,
`Freq.PartialDecay` and `Freq.PartialNormLe` for the realization on `ℝ³`. -/
theorem r3LambdaBound_holds : R3LambdaBound :=
  r3LambdaBound Breakdown.Freq.fieldOpRealized Freq.phi_holds.1 Freq.velocityDecay_holds Freq.partial_holds.1
    Freq.partial_holds.2

/-- The source map `lambdaTorus` on the torus is bounded by `C τ^(-3/4) ‖embedX φ‖ ‖ζ‖`, with no
hypothesis left. This is `TorusLambdaBound`: one constant `C ≥ 0` works for every test field `φ`,
every `μ` and `b` with `IsShellScale μ b`, every `τ > 0` with `μ τ ≤ 1` and all shell data `ζ`. The
proof is `Breakdown.Periodic.torusLambdaBound` applied to `Breakdown.Periodic.trigHs` and to the
theorems that prove `Freq.GradSixDecay` and `Freq.EmbedNorm` for the realization on `ℝ³`. -/
theorem torusLambdaBound_holds : TorusLambdaBound :=
  torusLambdaBound trigHs Freq.gradSixDecay Freq.embedNormLinear_holds.1

/-- The source, restriction and shift operators of both linearized problems are bounded, with no
hypothesis left. This is `OperatorNormBounds`: one constant `C` bounds `r3Lambda A` and
`torusLambda A T λ` by `C M` when the pieces of `A` on `ℝ³` have norm at most `M`, and both
restrictions by `C`, the shifts have norm at most `e^(-P/(4k))/θ` on `ℝ³` and `λ^(1/4)/θ` on the
torus, and the torus bounds are for `0 < T ≤ 1`, `0 < λ < 1` and `√T b ≤ 1/8`. The proof is
`Breakdown.Periodic.operatorNormBounds` applied to `Breakdown.Periodic.seqOpSpec`,
`Breakdown.Periodic.pieceCompSpec`, `Breakdown.Periodic.pieceConvSpec`,
`Breakdown.Periodic.r3LambdaBound_holds`, `Breakdown.Periodic.torusLambdaBound_holds`,
`Breakdown.Periodic.restrictR3Bound`, the linearity of `embedX`,
`Breakdown.Periodic.heatDivFree_continuousOn` and `Breakdown.Periodic.sourceOp_continuousOn`. -/
theorem operatorNormBounds_holds : OperatorNormBounds :=
  operatorNormBounds seqOpSpec pieceCompSpec pieceConvSpec r3LambdaBound_holds torusLambdaBound_holds
    (restrictR3Bound Freq.velocity_holds Freq.partial_holds.2) Freq.embedNormLinear_holds.2
    (heatDivFree_continuousOn Breakdown.Freq.fieldOpRealized) sourceOp_continuousOn

/-- If a profile exists, some smooth periodic data admit no global smooth solution with periodic
velocity. In full, `PeriodicSimilarityProfileExists` implies `BreakdownOnTorus`: for every viscosity
`ν > 0` there is a smooth divergence-free `u₀` of period one in each coordinate such that no smooth
solution from `u₀` has a velocity that is periodic at every time `t ≥ 0`. The proof gets
`TorusBlowup` from `Breakdown.Periodic.torusBlowup_of_parts`, whose other hypotheses it supplies
from proved theorems, with `Freq.realization` as the realization on `ℝ³`, and then applies
`Breakdown.Periodic.breakdownOnTorus_of_torusBlowup`. -/
theorem breakdownOnTorus_of_profile :
    PeriodicSimilarityProfileExists → BreakdownOnTorus := fun hP =>
  breakdownOnTorus_of_torusBlowup
    (torusBlowup_of_parts Freq.realization isFreqTrRealization embeddedProfileOrbit_holds
      orbitNorm orbitBound profilePiece Freq.testDense_holds.2 Freq.testSpan_holds
      (baseInverse (stepData dichotomyHolds) seqOpSpec)
      (r3ChainEq (r3Factor Freq.bilinTestFormula_holds Freq.velocityDecay_holds Freq.partial_holds.1)
        r3LambdaBound_holds seqOpSpec pieceCompSpec pieceConvSpec pieceOperator
        (heatDivFree_continuousOn Breakdown.Freq.fieldOpRealized))
      (torusChainEq (torusFactor torusSeriesSmooth transplantSmooth (freqTrSeriesSpec coefDeriv))
        torusLambdaBound_holds seqOpSpec pieceCompSpec pieceConvSpec pieceOperator)
      (opDiffBounds seqOpSpec pieceOperator)
      operatorNormBounds_holds
      (testLiftExists Freq.testSpan_holds Freq.embedNormLinear_holds.2)
      (torusLiftExists toVAdd transplantSmooth)
      (comparisonSmall (heatDivFreeComparison Breakdown.Freq.fieldOpRealized (Freq.freqTrL1L2).1
        (Freq.freqTrConjSym Breakdown.Freq.fieldOpRealized) Freq.velocityInverts_holds (Freq.freqTrL1L2).2)
        (freeHeatComparison coefDeriv transplantSmooth Breakdown.Freq.fieldOpRealized Freq.heat_holds
          Freq.velocityInverts_holds (Freq.freqTrL1L2).2 (Freq.freqTrL1L2).1
          (Freq.freqTrConjSym Breakdown.Freq.fieldOpRealized))
        r3LambdaBound_holds torusLambdaBound_holds (restrictR3Bound Freq.velocity_holds Freq.partial_holds.2)
        (transplantNorm transplantSmooth) seqOpSpec pieceConvSpec pieceCompSpec operatorNormBounds_holds
        pieceOperator Breakdown.Freq.fieldOpRealized Freq.heat_holds Freq.dilation_holds Freq.velocityCov_holds.2
        Freq.gradSixDecay Freq.embedNormLinear_holds.1
        (Freq.embedDilate Breakdown.Freq.fieldOpRealized Freq.dilation_holds Freq.embedMem_holds))
      approxLinks_holds
      (approxResidualSmall approxFieldProperties_holds
        (approxResidualBound selfSimilarSolves homotopyCurl approxFieldProperties_holds)
        approxLinks_holds transplantSmooth)
      (approxClose (transplantNorm transplantSmooth) transplantSmooth approxFieldProperties_holds
        approxLinks_holds Freq.embedNormLinear_holds.1 Freq.embedNormLinear_holds.2
        (Freq.embedDilate Breakdown.Freq.fieldOpRealized Freq.dilation_holds Freq.embedMem_holds)
        profilePiece Freq.dilation_holds Freq.dilationCont_holds sliceGradientContinuous_holds Freq.gradSixDecay)
      (approxSizes (transplantNorm transplantSmooth) approxFieldProperties_holds approxLinks_holds
        Freq.embedNormLinear_holds.1 Freq.embedNormLinear_holds.2)
      (datumClose (transplantNorm transplantSmooth) transplantSmooth approxFieldProperties_holds
        approxLinks_holds Freq.embedNormLinear_holds.1 Freq.embedNormLinear_holds.2 toVAdd)
      toVAdd
      (approximantExists Freq.testDense_holds.2 Freq.testSpan_holds
        (Freq.embedRot Breakdown.Freq.fieldOpRealized Freq.rotation_holds Freq.embedMem_holds Freq.gradCompatible)
        Freq.embedNormLinear_holds.2 Freq.rotation_holds profilePiece)
      transplantSmooth (seqPerturbation pieceOperator varConstIntegral)
      (glueMild restrict concat shift varConstIntegral) glueUnbounded rightInversePerturb
      (shellInverseTransfer rightInversePerturb) seqOpSpec hP)

end Breakdown.Periodic
