/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageWeights
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
import Mathlib.Tactic.IntervalCases

/-!
# The caps of the weighted sums of the data rows of the trial

## Motivation

A first stage of the row program adds the data rows of a field against the numbers of a mode
family at a node. The sum has to fit its slot, and its distance from the exact stage is the sum
of the absolute values of the data against the weights of the family. How large are these
weighted sums for the trial?

## The idea

For the weights of the mode families at a node of a mesh (`laterWeight 1 t`, `firstWeight 300 1
t`, with the stencil of the polar stage), the kernel adds up the absolute values of the 150
slots of every data row times the weight of the row and compares the sum with a cap. The caps
are the exact sums rounded up to six bits; the sums do not depend on the node.

## Main results

* `auxiliaryVelocityCap`, `auxiliaryPressureCap`: the caps (one example, the trial).
* `auxiliaryRadialCap_check`, `auxiliaryPolarCap_check`, `auxiliarySwirlCap_check`,
  `auxiliaryPressureCap_check`: the seventeen kernel checks.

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
of the trial under the transform `t < 5`, at the index `5 c + t`. -/
def auxiliaryVelocityCap (c t : ℕ) : ℕ :=
  List.getD [48 * 2 ^ 107, 36 * 2 ^ 111, 38 * 2 ^ 116, 39 * 2 ^ 116, 36 * 2 ^ 111,
    45 * 2 ^ 112, 42 * 2 ^ 117, 43 * 2 ^ 123, 52 * 2 ^ 120, 42 * 2 ^ 117,
    48 * 2 ^ 102, 46 * 2 ^ 106, 34 * 2 ^ 112, 46 * 2 ^ 106, 46 * 2 ^ 106]
    (Nat.add (Nat.mul 5 c) t) 0

/-- The caps of the weighted sums of the pressure rows of the trial with the weights of the value
(`t = 0`) and of the derivative (`t = 1`). -/
def auxiliaryPressureCap (t : ℕ) : ℕ := List.getD [57 * 2 ^ 106, 51 * 2 ^ 110] t 0

/-- The weighted sums of the radial data of the trial are at most their caps, for the five
transforms: kernel checks. -/
theorem auxiliaryRadialCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 0) 150 1 (stageData 224 300 auxiliaryRad auxiliarySw 0)
      (mergedCoef 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ auxiliaryVelocityCap 0 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the polar data of the trial are at most their caps, for the five
transforms: kernel checks. -/
theorem auxiliaryPolarCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 1) 150 1 (stageData 224 300 auxiliaryRad auxiliarySw 1)
      (polarStageWeight 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ auxiliaryVelocityCap 1 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the swirl data of the trial are at most their caps, for the five
transforms: kernel checks. -/
theorem auxiliarySwirlCap_check : ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 2) 150 1 (stageData 224 300 auxiliaryRad auxiliarySw 2)
      (laterWeight 1 t)
      (fun _ ↦ auxiliaryVelocityCap 2 t) = true := by
  intro t ht
  interval_cases t <;> cega

/-- The weighted sums of the pressure rows of the trial are at most their caps, for the value and
the derivative: kernel checks. -/
theorem auxiliaryPressureCap_check : ∀ t < 2,
    weightedBlockCheck 224 300 150 1 auxiliaryPr (laterWeight 1 t)
      (fun _ ↦ auxiliaryPressureCap t) = true := by
  intro t ht
  interval_cases t <;> cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
