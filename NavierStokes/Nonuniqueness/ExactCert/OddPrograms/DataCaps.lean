/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# The caps of the weighted sums of the data rows of the November odd inverse fields

## Motivation

A first stage of the row program adds the data rows of a field against the numbers of a mode
family at a node. The sum has to fit its slot, and its distance from the exact stage is the sum
of the absolute values of the data against the weights of the family. How large are these
weighted sums for the November odd inverse fields?

## The idea

For the weights of the mode families at a node of a mesh (`laterWeight 1 t`, `firstWeight 300 1
t`, with the stencil of the polar stage), the kernel adds up the absolute values of the 150
slots of every data row times the weight of the row and compares the sum with a cap. The caps
are the largest of the exact sums of the 25 fields, rounded up to six bits; the sums do not
depend on the node.

## Main results

* `velocityCap`, `pressureCap`: the caps, the same for the 25 fields: the largest weighted sum
  over the fields, rounded up to six bits. The checks are in `DataCapsCheck‹j›.lean`.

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

/-- The caps of the weighted sums of the radial (`c = 0`), polar (`c = 1`) and swirl (`c = 2`) data
of the November odd inverse fields under the transform `t < 5`, at the index `5 c + t`. -/
def velocityCap (c t : ℕ) : ℕ :=
  List.getD [61 * 2 ^ 109, 39 * 2 ^ 114, 49 * 2 ^ 119, 54 * 2 ^ 115, 39 * 2 ^ 114,
    44 * 2 ^ 115, 52 * 2 ^ 120, 54 * 2 ^ 126, 34 * 2 ^ 121, 52 * 2 ^ 120,
    46 * 2 ^ 106, 35 * 2 ^ 110, 38 * 2 ^ 115, 35 * 2 ^ 110, 35 * 2 ^ 110]
    (Nat.add (Nat.mul 5 c) t) 0

/-- The caps of the weighted sums of the pressure rows of the November odd inverse fields with the
weights of the value (`t = 0`) and of the derivative (`t = 1`). -/
def pressureCap (t : ℕ) : ℕ := List.getD [58 * 2 ^ 110, 38 * 2 ^ 115] t 0

end NavierStokes.Nonuniqueness.Exact.OddPrograms
