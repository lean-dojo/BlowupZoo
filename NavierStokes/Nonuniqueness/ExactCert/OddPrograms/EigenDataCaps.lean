/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageWeights
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
import Mathlib.Tactic.IntervalCases

/-!
# The caps of the weighted sums of the data rows of the eigenfunction

## Motivation

A first stage of the row program adds the data rows of a field against the numbers of a mode
family at a node. The sum has to fit its slot, and its distance from the exact stage is the sum
of the absolute values of the data against the weights of the family. How large are these
weighted sums for the eigenfunction?

## The idea

For the weights of the mode families at a node of a mesh (`laterWeight 1 t`, `firstWeight 300 1
t`, with the stencil of the polar stage), the kernel adds up the absolute values of the 150
slots of every data row times the weight of the row and compares the sum with a cap. The caps
are the exact sums rounded up to six bits; the sums do not depend on the node.

## Main results

* `eigenVelocityCap`, `eigenPressureCap`: the caps (one example, the eigenfunction).
* `eigenRadialCap_check`, `eigenPolarCap_check`, `eigenSwirlCap_check`,
  `eigenPressureCap_check`: the seventeen kernel checks.

## Relations

`weightedBlockCheck` (`Exact/InverseResidual/OperatorStageChecks.lean`); `stageData`,
`stageCount` (`Exact/OddFields/StagePrograms.lean`); `mergedCoef`
(`Exact/OddPrograms/StencilPrograms.lean`), `polarStageWeight`, `laterWeight`, `firstWeight`
(`Exact/OddPrograms/StageWeights.lean`). The checks are the hypotheses `hchF`, `hchQ` of
`RowKernel.residualRowsNear` (`Exact/OddPrograms/ProgramSound.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.Exact.InverseResidual
  NavierStokes.Nonuniqueness.Exact.OddFields

/-- The caps of the weighted sums of the radial (`c = 0`), polar (`c = 1`) and swirl (`c = 2`) data
of the eigenfunction under the transform `t < 5`, at the index `5 c + t`. -/
def eigenVelocityCap (c t : ℕ) : ℕ :=
  List.getD [45 * 2 ^ 120, 36 * 2 ^ 125, 49 * 2 ^ 130, 39 * 2 ^ 125, 36 * 2 ^ 125,
    40 * 2 ^ 126, 52 * 2 ^ 131, 51 * 2 ^ 137, 54 * 2 ^ 131, 52 * 2 ^ 131,
    38 * 2 ^ 113, 58 * 2 ^ 117, 47 * 2 ^ 123, 58 * 2 ^ 117, 58 * 2 ^ 117]
    (Nat.add (Nat.mul 5 c) t) 0

/-- The caps of the weighted sums of the pressure rows of the eigenfunction with the weights of the
value (`t = 0`) and of the derivative (`t = 1`). -/
def eigenPressureCap (t : ℕ) : ℕ := List.getD [51 * 2 ^ 120, 48 * 2 ^ 125] t 0

/-- The weighted sums of the radial data of the eigenfunction are at most their caps, for the five
transforms: kernel checks. -/
theorem eigenRadialCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 0) 150 1 (stageData 224 300 eigenRad eigenSw 0)
      (mergedCoef 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ eigenVelocityCap 0 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the polar data of the eigenfunction are at most their caps, for the five
transforms: kernel checks. -/
theorem eigenPolarCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 1) 150 1 (stageData 224 300 eigenRad eigenSw 1)
      (polarStageWeight 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ eigenVelocityCap 1 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the swirl data of the eigenfunction are at most their caps, for the five
transforms: kernel checks. -/
theorem eigenSwirlCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 2) 150 1 (stageData 224 300 eigenRad eigenSw 2)
      (laterWeight 1 t)
      (fun _ ↦ eigenVelocityCap 2 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the pressure rows of the eigenfunction are at most their caps, for the
value and the derivative: kernel checks. -/
theorem eigenPressureCap_check : ∀ t < 2,
    weightedBlockCheck 224 300 150 1 eigenPr (laterWeight 1 t)
      (fun _ ↦ eigenPressureCap t) = true := by
  intro t ht
  interval_cases t <;> cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
