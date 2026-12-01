/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStep
public import NavierStokes.Unforced.Torus.HeatComparisonPartition
public import NavierStokes.Unforced.Torus.HeatComparisonSeries
public import NavierStokes.Unforced.Torus.HeatComparisonCoef
public import NavierStokes.Unforced.Torus.HeatComparisonTorusSide
public import NavierStokes.Unforced.Torus.HeatComparisonProj
public import NavierStokes.Unforced.Torus.HeatComparisonInverse
public import NavierStokes.Unforced.Torus.HeatComparisonFreeR3
public import NavierStokes.Unforced.Torus.HeatComparisonDensity
public import NavierStokes.Unforced.Torus.HeatComparisonFreeDensity
public import NavierStokes.Unforced.Torus.HeatComparisonAssembly
public import NavierStokes.Unforced.Torus.HeatComparisonFreeAssembly

/-!
# The heat flows on the torus and on the whole space agree in the limit of small scale

On the torus the value of a heat flow at `c + √μ y` is a lattice sum with the mesh `√μ`, and on `ℝ³`
it is the integral of the same density, so the two agree as `μ → 0`.
`Breakdown.Periodic.heatDivFreeComparison` and `Breakdown.Periodic.freeHeatComparison` prove from
this the statements `HeatDivFreeComparison` and `FreeHeatComparison`, given properties of the
realization on `ℝ³`. The second also assumes `CoefDeriv` and `TransplantSmooth`.
`NavierStokes.Unforced.Torus.Main` passes both to `Breakdown.Periodic.comparisonSmall`.

## Motivation

A field supported in a small ball of the periodicity cell does not feel the periodicity for a
short time. In self-similar variables: are the shell data of the heat flow on the torus at the
scale `μ` close to the shell data of the heat flow on `ℝ³` when `μ` is small? This module
composes the twelve `HeatComparison` modules into the two results that the comparison step of
the torus chain (question `unforced`) uses, the propositions
`Breakdown.Periodic.HeatDivFreeComparison` and `Breakdown.Periodic.FreeHeatComparison`.

## The idea

On the torus the value at `x = c + √μ y` of a field with Fourier coefficients `a(k)` is the
series `∑ₖ e^(2πi k·x) a(k)`. For the heat flow of a field transplanted from the variable `y`
the coefficient at `k` is `(√μ)³` times a function of `ξ = √μ k`, so the series is a Riemann
sum with the mesh `√μ`: `(√μ)³ ∑ₖ G_y(√μ k)`. On `ℝ³` the same quantity is the Fourier
integral `∫ G_y(ξ) dξ` of the same density, for example
`G_y(ξ) = e^(2πi ξ·y) e^(-4π²τ|ξ|²) P_ξ Â(ξ)` for a source `A`. The densities decay like
`(1 + |ξ|)^(-4)` and are Lipschitz away from the origin, uniformly over the sources, the
points `|y| ≤ b` and the times. So the Riemann sums converge to the integrals uniformly as
`μ → 0`.

## Main results

* **all** `Breakdown.Periodic.heatDivFreeComparison`: for `b, b' > 0`, `ε > 0` and `δ > 0`
  there is `μ₀ > 0` such that for `0 < μ < μ₀`, `τ ∈ [ε, 1/ε]` and every `A` in `L²` that
  vanishes outside the ball of radius `b'`, the shell data
  `restrictTorus μ b (μ^(-1/4) sourceOp μ τ A)` and `restrictR3 b (heatDivFree τ A)` differ by
  at most `δ ‖A‖_{L^(3/2)}`. Hypotheses: `Freq.FieldOpRealized`, `Freq.FreqTrL1L2`,
  `Freq.FreqTrConjSym`, `Freq.VelocityInvertsHalfSsp`, `Freq.FreqTrInvL1L2`.
* **all** `Breakdown.Periodic.freeHeatComparison`: for every test field `φ`, `b > 0`, `ε > 0`
  and `δ > 0` there is `μ₀ > 0` such that for `0 < μ < μ₀` and `τ ∈ [0, 1/ε]` the shell data
  `restrictTorus μ b (μ^(1/4) heat (μ τ) (toV (transplantField μ φ)))` and
  `restrictR3 b (heatX τ (embedX φ))` differ by at most `δ`. Hypotheses: `CoefDeriv`,
  `TransplantSmooth` and six properties of the whole-space realization.

## Relations

The two theorems compose `Breakdown.Periodic.heatDivFreeComparison_of`,
`Breakdown.Periodic.freeHeatComparison_of`, `Breakdown.Periodic.partitionSumBound_of_step`,
`Breakdown.Periodic.stepIntegral`, `Breakdown.Periodic.torusSourceSeries_of`,
`Breakdown.Periodic.torusFreeSeries_of`, `Breakdown.Periodic.r3ValueFormula_of`,
`Breakdown.Periodic.r3FreeFormula` and the density bounds. The propositions are defined in
`NavierStokes.Unforced.Torus.StatementsShell`. `NavierStokes.Unforced.Torus.Main` passes both
results to `Breakdown.Periodic.comparisonSmall`.

## What stays open

Nothing inside the module: the theorems are compositions. Their hypotheses on the whole-space
realization are proved in the folder `FreqTr` and supplied in
`NavierStokes.Unforced.Torus.Main`.
-/

@[expose] public section

noncomputable section

namespace Breakdown.Periodic

/-- For small `μ`, the shell data of the source heat flow on the torus are close to those on `ℝ³`.
This is `HeatDivFreeComparison`: for `τ` in `[ε, 1/ε]` and `A` in `L²` that vanishes outside a ball,
`restrictTorus μ b (μ^(-1/4) sourceOp μ τ A)` and `restrictR3 b (heatDivFree τ A)` differ by at most
`δ ‖A‖_{L^(3/2)}` once `0 < μ < μ₀`, given five statements about the realization on `ℝ³`. The proof
is `Breakdown.Periodic.heatDivFreeComparison_of` applied to the convergence of lattice sums
`Breakdown.Periodic.partitionSumBound_of_step`, the torus series as lattice sums
`Breakdown.Periodic.torusSourceSeries_of`, the integral formula
`Breakdown.Periodic.r3ValueFormula_of` on `ℝ³`, and the bounds
`Breakdown.Periodic.sourceDensityBounds` and `Breakdown.Periodic.sourceDensitySlope` of the
densities. -/
theorem heatDivFreeComparison (h1 : Freq.FieldOpRealized) (h2 : Freq.FreqTrL1L2) (h3 : Freq.FreqTrConjSym)
    (h4 : Freq.VelocityInvertsHalfSsp) (h5 : Freq.FreqTrInvL1L2) : HeatDivFreeComparison :=
  heatDivFreeComparison_of (partitionSumBound_of_step stepIntegral)
    (torusSourceSeries_of torusSeriesPointwise sourceCoefFormula)
    (r3ValueFormula_of (heatDivFreeFactor h1 h2 h3) h1 h4 h5) sourceDensityBounds sourceDensitySlope

/-- For small `μ`, the free heat flows of a test field on the torus and on `ℝ³` are close in shell
data. This is `FreeHeatComparison`: for a test field `φ` and `τ` in `[0, 1/ε]`, `restrictTorus μ b
(μ^(1/4) heat (μ τ) (toV (transplantField μ φ)))` and `restrictR3 b (heatX τ (embedX φ))` differ by
at most `δ` once `0 < μ < μ₀`, given `CoefDeriv`, `TransplantSmooth` and six statements about the
realization on `ℝ³`. The proof is `Breakdown.Periodic.freeHeatComparison_of` applied to
`Breakdown.Periodic.partitionSumBound_of_step`, `Breakdown.Periodic.torusFreeSeries_of`,
`Breakdown.Periodic.r3FreeFormula` and the bounds `Breakdown.Periodic.freeDensityBounds` and
`Breakdown.Periodic.freeDensitySlope`. -/
theorem freeHeatComparison (hD : CoefDeriv) (hTS : TransplantSmooth) (h1 : Freq.FieldOpRealized)
    (h2 : Freq.HeatSemigroup) (h3 : Freq.VelocityInvertsHalfSsp) (h4 : Freq.FreqTrInvL1L2)
    (h5 : Freq.FreqTrL1L2) (h6 : Freq.FreqTrConjSym) : FreeHeatComparison :=
  freeHeatComparison_of (partitionSumBound_of_step stepIntegral)
    (torusFreeSeries_of torusSeriesPointwise transplantCoefFormula hD hTS stepIntegral freeDensityBounds)
    (r3FreeFormula h1 h2 h3 h4 h5 h6) freeDensityBounds freeDensitySlope

end Breakdown.Periodic
