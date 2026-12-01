/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColumns
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSinWeights

/-!
# The test of the stored columns of the angular Gram matrix `10` of the gradient rows

## Motivation

The columns of the angular Gram matrix `10` (`GradCols10.lean`) were computed by compiled code.
Are they the Gram matrix of level 8's angular rows of the kinds `5` and `5`
at the 613 nodes of the rule in `θ`, divided by `2⁹⁴` and rounded?

## The idea

The kernel runs `gradColumnsCheckOf` (`Exact/Trial/GradColumnPrograms.lean`) on three ranges of
50 columns: it rewrites each angular row once in slots of `608` bits, with the weights or in
the reverse order, and reads each of the 22,500 entries from the middle slot of one product of
two such numbers. The weights are read from the stored row `trialGradSinWeights`
(`GradSinWeights.lean`). The kernel keeps the rewritten rows and the products until the end of
a declaration; the three ranges keep that below about 8 GB.

## Main results

* `trialGradColumns_check10_0` to `trialGradColumns_check10_2` (one example): the columns
  `0` to `49`, `50` to `99` and `100` to `149` pass the test.
* `trialGradColumns_check10` (one example): the 150 stored columns of the matrix `10` pass
  the test.

## Relations

`gradColumnsCheckOf` is that of `Exact/Trial/GradColumnPrograms.lean`; what a passed test proves
is `gradColumnsSound_of_checks` (`Exact/Trial/GradColumnSound.lean`). `trialGradCol` is that of
`GradColumns.lean`, `trialGradWeight` that of `GradSinWeights.lean`. `GradColumnChecks.lean`
collects the eleven tests.

## What stays open

Nothing. Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The columns `0` to `49` of the angular Gram matrix `10` pass the kernel
test. -/
theorem trialGradColumns_check10_0 :
    gradColumnsCheckOf trialGradWeight EvenInteraction.thetaRow trialGradCol 10 (50 * 0) 50 =
      true := by
  cega

/-- The columns `50` to `99` of the angular Gram matrix `10` pass the kernel
test. -/
theorem trialGradColumns_check10_1 :
    gradColumnsCheckOf trialGradWeight EvenInteraction.thetaRow trialGradCol 10 (50 * 1) 50 =
      true := by
  cega

/-- The columns `100` to `149` of the angular Gram matrix `10` pass the kernel
test. -/
theorem trialGradColumns_check10_2 :
    gradColumnsCheckOf trialGradWeight EvenInteraction.thetaRow trialGradCol 10 (50 * 2) 50 =
      true := by
  cega

/-- **The 150 stored columns of the angular Gram matrix `10` pass the kernel test**: each is a
row of 150 slots of 368 bits, and each entry is at most `2²¹⁶` in absolute value and within half
a unit of the weighted Gram entry of the angular rows over `2⁹⁴`. The three ranges of 50
columns together. -/
theorem trialGradColumns_check10 : ∀ k < 3,
    gradColumnsCheckOf trialGradWeight EvenInteraction.thetaRow trialGradCol 10 (50 * k) 50 =
      true := by
  intro k hk
  interval_cases k
  · exact trialGradColumns_check10_0
  · exact trialGradColumns_check10_1
  · exact trialGradColumns_check10_2

end NavierStokes.Nonuniqueness.Exact.November
