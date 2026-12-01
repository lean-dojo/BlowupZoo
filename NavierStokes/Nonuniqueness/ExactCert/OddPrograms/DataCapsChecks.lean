/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck03
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck04
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck05
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck06
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck07
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck08
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck09
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck10
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck11
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck12
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck13
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck14
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck15
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck16
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck17
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck18
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck19
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck20
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck21
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck22
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck23
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsCheck24
import Mathlib.Tactic.IntervalCases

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

* `radialCap_check`, `polarCap_check`, `swirlCap_check`, `pressureCap_check`: the checks of
  `DataCapsCheck‹j›.lean` for every field `j < 25`.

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

/-- The weighted sums of the radial data of every field are at most the caps of the family, for the
five transforms: the kernel checks of the 25 fields. -/
theorem radialCap_check : ∀ j < 25, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 0) 150 1 (stageData 224 300 (rad j) (sw j) 0)
      (mergedCoef 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ velocityCap 0 t) = true := by
  intro j hj
  interval_cases j
  exacts [radialCap_check00, radialCap_check01, radialCap_check02, radialCap_check03,
    radialCap_check04, radialCap_check05, radialCap_check06, radialCap_check07,
    radialCap_check08, radialCap_check09, radialCap_check10, radialCap_check11,
    radialCap_check12, radialCap_check13, radialCap_check14, radialCap_check15,
    radialCap_check16, radialCap_check17, radialCap_check18, radialCap_check19,
    radialCap_check20, radialCap_check21, radialCap_check22, radialCap_check23,
    radialCap_check24]

/-- The weighted sums of the polar data of every field are at most the caps of the family, for the
five transforms: the kernel checks of the 25 fields. -/
theorem polarCap_check : ∀ j < 25, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 1) 150 1 (stageData 224 300 (rad j) (sw j) 1)
      (polarStageWeight 300 (laterWeight 1 t) (firstWeight 300 1 t))
      (fun _ ↦ velocityCap 1 t) = true := by
  intro j hj
  interval_cases j
  exacts [polarCap_check00, polarCap_check01, polarCap_check02, polarCap_check03,
    polarCap_check04, polarCap_check05, polarCap_check06, polarCap_check07,
    polarCap_check08, polarCap_check09, polarCap_check10, polarCap_check11,
    polarCap_check12, polarCap_check13, polarCap_check14, polarCap_check15,
    polarCap_check16, polarCap_check17, polarCap_check18, polarCap_check19,
    polarCap_check20, polarCap_check21, polarCap_check22, polarCap_check23,
    polarCap_check24]

/-- The weighted sums of the swirl data of every field are at most the caps of the family, for the
five transforms: the kernel checks of the 25 fields. -/
theorem swirlCap_check : ∀ j < 25, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 2) 150 1 (stageData 224 300 (rad j) (sw j) 2)
      (laterWeight 1 t)
      (fun _ ↦ velocityCap 2 t) = true := by
  intro j hj
  interval_cases j
  exacts [swirlCap_check00, swirlCap_check01, swirlCap_check02, swirlCap_check03,
    swirlCap_check04, swirlCap_check05, swirlCap_check06, swirlCap_check07,
    swirlCap_check08, swirlCap_check09, swirlCap_check10, swirlCap_check11,
    swirlCap_check12, swirlCap_check13, swirlCap_check14, swirlCap_check15,
    swirlCap_check16, swirlCap_check17, swirlCap_check18, swirlCap_check19,
    swirlCap_check20, swirlCap_check21, swirlCap_check22, swirlCap_check23,
    swirlCap_check24]

/-- The weighted sums of the pressure rows of every field are at most the caps of the family: the
kernel checks of the 25 fields. -/
theorem pressureCap_check : ∀ j < 25, ∀ t < 2,
    weightedBlockCheck 224 300 150 1 (pr j) (laterWeight 1 t)
      (fun _ ↦ pressureCap t) = true := by
  intro j hj
  interval_cases j
  exacts [pressureCap_check00, pressureCap_check01, pressureCap_check02, pressureCap_check03,
    pressureCap_check04, pressureCap_check05, pressureCap_check06, pressureCap_check07,
    pressureCap_check08, pressureCap_check09, pressureCap_check10, pressureCap_check11,
    pressureCap_check12, pressureCap_check13, pressureCap_check14, pressureCap_check15,
    pressureCap_check16, pressureCap_check17, pressureCap_check18, pressureCap_check19,
    pressureCap_check20, pressureCap_check21, pressureCap_check22, pressureCap_check23,
    pressureCap_check24]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
