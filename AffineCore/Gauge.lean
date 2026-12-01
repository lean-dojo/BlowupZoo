/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.TimeRegularity.LettersForInhabited
import AffineCore.Gauge.Proofs.TimeRegularity.TimeRegularity

/-!
# Gauge: derivative bounds of the skeleton in the gauge `Π_m`

This step proves `AffineCore.TimeRegularity.Statement`: the time derivatives of the skeleton at
stage `m` are bounded by constants times powers of the gauge `Π_m = N_{m-1} ^ 4 (log N_m) ^ 10`,
with constants that do not depend on `ε`, `N₁` or the readout.

## Main results

* `AffineCore.TimeRegularity.LettersForInhabited.proof`: for valid windows and every design there
  are letters of `AffineCore.TimeRegularity` that are positive and in order for every
  `ε ∈ [0, 1/4]`.
* `AffineCore.TimeRegularity.Statement.proof`: there are constants `C n ≥ 1`, increasing in `n`,
  with `C 0 = 1`, such that for every `ε` that satisfies the order and smallness conditions of the
  letters there is a threshold beyond which every readout satisfying `AffineCore.StdHypS`
  satisfies `AffineCore.TimeRegularity.SkeletonControl` at every stage `m ≥ 1`.
* `AffineCore.Gauge.closed`: the two results together.

## How it works

The stage equations are first written in angle variables
(`AffineCore.TimeRegularity.AngleFormStatement.proof`). The ladder
(`AffineCore.TimeRegularity.LadderBoundsStatement.proof`) then bounds the derivatives row by row,
each row by sums over the clock rates of the schedule: the angle gap, the covector length and its
logarithm, the vorticity, the amplitude, the tilt, the top pair, the gradient amplitude, the
effective gradient, the pair angle and the stirring angle (`AffineCore.AngleGapStepStatement.proof`
and the other `Step` statements). `AffineCore.TimeRegularity.SizesClosed.proof` collects the sizes
of the stage quantities, and `AffineCore.TimeRegularity.ClockSumsStatement.proof` and
`AffineCore.TimeRegularity.SteeringSumsStatement.proof` bound the sums of the clock and steering
rates. `AffineCore.TimeRegularity.GaugeBoundsStatement.proof` turns the ladder and the sums into
bounds in the gauge, and `Statement.proof` combines them with the sums across stages
(`AffineCore.TimeRegularity.CrossStageSumsStatement.proof`). Each of these proofs uses the proofs of
the parts it rests on, so `AffineCore.Gauge.closed` is the pair of the two main results.

## What it takes and what the later steps use

It uses the readout facts and the schedule facts of `AffineCore.Skeleton`. `AffineCore.Interface`
and `AffineCore.Assembly` use `AffineCore.TimeRegularity.Statement` and
`AffineCore.TimeRegularity.LettersForInhabited`.
-/

public section

namespace AffineCore

/-- The closing result of the gauge step: the letters of `TimeRegularity` exist, and Theorem A
(`TimeRegularity.Statement`) holds. -/
theorem Gauge.closed : TimeRegularity.LettersForInhabited ∧ TimeRegularity.Statement :=
  ⟨TimeRegularity.LettersForInhabited.proof, TimeRegularity.Statement.proof⟩

end AffineCore
