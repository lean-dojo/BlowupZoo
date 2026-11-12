/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes23

/-!
# The residual node checks of the lower family, nodes 330 to 359

The stored packed pairings of the node `330 + i` (`nodeLitG11 i`) and the checks of the nodes 330 to
359 (`ResidualNodes.Nodes22` to `Nodes23`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `330 + i`. -/
def nodeLitG11 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit330
        else
          if i < 2 then
            nodeLit331
          else
            nodeLit332
      else
        if i < 5 then
          if i < 4 then
            nodeLit333
          else
            nodeLit334
        else
          if i < 6 then
            nodeLit335
          else
            nodeLit336
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit337
          else
            nodeLit338
        else
          if i < 10 then
            nodeLit339
          else
            nodeLit340
      else
        if i < 13 then
          if i < 12 then
            nodeLit341
          else
            nodeLit342
        else
          if i < 14 then
            nodeLit343
          else
            nodeLit344
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit345
        else
          if i < 17 then
            nodeLit346
          else
            nodeLit347
      else
        if i < 20 then
          if i < 19 then
            nodeLit348
          else
            nodeLit349
        else
          if i < 21 then
            nodeLit350
          else
            nodeLit351
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit352
          else
            nodeLit353
        else
          if i < 25 then
            nodeLit354
          else
            nodeLit355
      else
        if i < 28 then
          if i < 27 then
            nodeLit356
          else
            nodeLit357
        else
          if i < 29 then
            nodeLit358
          else
            nodeLit359

/-- The checks of the nodes `330` to `359`. -/
theorem shard11_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (330 + i))
      (fun v ↦ residualKernel.profStage1 v (330 + i)) (330 + i) (nodeLitG11 i) = true := by
  interval_cases i
  · exact nodeLit330_check
  · exact nodeLit331_check
  · exact nodeLit332_check
  · exact nodeLit333_check
  · exact nodeLit334_check
  · exact nodeLit335_check
  · exact nodeLit336_check
  · exact nodeLit337_check
  · exact nodeLit338_check
  · exact nodeLit339_check
  · exact nodeLit340_check
  · exact nodeLit341_check
  · exact nodeLit342_check
  · exact nodeLit343_check
  · exact nodeLit344_check
  · exact nodeLit345_check
  · exact nodeLit346_check
  · exact nodeLit347_check
  · exact nodeLit348_check
  · exact nodeLit349_check
  · exact nodeLit350_check
  · exact nodeLit351_check
  · exact nodeLit352_check
  · exact nodeLit353_check
  · exact nodeLit354_check
  · exact nodeLit355_check
  · exact nodeLit356_check
  · exact nodeLit357_check
  · exact nodeLit358_check
  · exact nodeLit359_check

end NavierStokes.Nonuniqueness.Shifted.Lower
