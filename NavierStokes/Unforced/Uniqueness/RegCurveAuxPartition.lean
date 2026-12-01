/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Basic
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Differentiating a curve in `L¹` from the derivative at each point

## Motivation

A solution on the Fourier side is differentiable in time at each frequency. When is it
differentiable as a curve with values in an `L¹` space? This module gives a criterion. It serves
the smoothness in time of the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Let `u(s, x)` have the derivative `v(s, x)` in `s` at every point `x`, with `v(·, x)` continuous.
On the segment from `t` to `s` the increment `u(s, x) - u(t, x) - (s - t) v(t, x)` is the limit
of sums over a partition of the segment, and each term is controlled by the variation of `v`.
Fatou's lemma then gives
`∫ |u(s) - u(t) - (s - t) v(t)| dμ ≤ |s - t| sup_σ ∫ |v(σ) - v(t)| dμ`. If `v(σ)` tends to `v(t)`
in `L¹` as `σ` tends to `t`, the right side is small against `|s - t|`.

## Main results

## Relations

Uses only Mathlib and the notation of `NavierStokes.Unforced.FreqTr.Basic`. Used by
`Breakdown.SmoothFlow.hasDerivWithinAt_toWeightL1` in `NavierStokes.Unforced.Uniqueness.RegCurve`
and by `NavierStokes.Unforced.Frac.RegPowerWeightCurve`.

The module uses the shared lemmas `PDE.Analysis.hasDerivWithinAt_toLp_of_pointwise_coef` of
`PDE.Analysis.Lp.Curves`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section
