/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageWeights
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
import Mathlib.Tactic.IntervalCases

/-!
# The caps of the weighted sums of the data rows of field `22`

## Motivation

A first stage of the row program adds the data rows of a field against the numbers of a mode
family at a node. The sum has to fit its slot, and its distance from the exact stage is the sum
of the absolute values of the data against the weights of the family. How large are these
weighted sums for field `22`?

## The idea

For the weights of the mode families at a node of a mesh (`laterWeight 1 t`, `firstWeight 300 1
t`, with the stencil of the polar stage), the kernel adds up the absolute values of the 150
slots of every data row times the weight of the row and compares the sum with a cap. The caps
are the largest of the exact sums of the 25 fields, rounded up to six bits; the sums do not
depend on the node.

## Main results

* `radialCap_check22`, `polarCap_check22`, `swirlCap_check22`, `pressureCap_check22`: the
  seventeen kernel checks.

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

/-- The weighted sums of the radial data of field `22` are at most their caps, for the five
transforms: kernel checks. -/
theorem radialCap_check22 : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 0) 150 1 (stageData 224 300 (rad 22) (sw 22) 0)
      (mergedCoef 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ velocityCap 0 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the polar data of field `22` are at most their caps, for the five
transforms: kernel checks. -/
theorem polarCap_check22 : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 1) 150 1 (stageData 224 300 (rad 22) (sw 22) 1)
      (polarStageWeight 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ velocityCap 1 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the swirl data of field `22` are at most their caps, for the five
transforms: kernel checks. -/
theorem swirlCap_check22 : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 2) 150 1 (stageData 224 300 (rad 22) (sw 22) 2)
      (laterWeight 1 t)
      (fun _ ↦ velocityCap 2 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the pressure rows of field `22` are at most their caps, for the value and
the derivative: kernel checks. -/
theorem pressureCap_check22 : ∀ t < 2,
    weightedBlockCheck 224 300 150 1 (pr 22) (laterWeight 1 t)
      (fun _ ↦ pressureCap t) = true := by
  intro t ht
  interval_cases t <;> cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
