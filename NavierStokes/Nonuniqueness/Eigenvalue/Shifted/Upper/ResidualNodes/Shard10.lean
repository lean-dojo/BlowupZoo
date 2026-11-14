/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes21

/-!
# The residual node checks of the upper family, nodes 300 to 329

The stored packed pairings of the node `300 + i` (`nodeLitG10 i`) and the checks of the nodes 300 to
329 (`ResidualNodes.Nodes20` to `Nodes21`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `300 + i`. -/
def nodeLitG10 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit300
        else
          if i < 2 then
            nodeLit301
          else
            nodeLit302
      else
        if i < 5 then
          if i < 4 then
            nodeLit303
          else
            nodeLit304
        else
          if i < 6 then
            nodeLit305
          else
            nodeLit306
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit307
          else
            nodeLit308
        else
          if i < 10 then
            nodeLit309
          else
            nodeLit310
      else
        if i < 13 then
          if i < 12 then
            nodeLit311
          else
            nodeLit312
        else
          if i < 14 then
            nodeLit313
          else
            nodeLit314
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit315
        else
          if i < 17 then
            nodeLit316
          else
            nodeLit317
      else
        if i < 20 then
          if i < 19 then
            nodeLit318
          else
            nodeLit319
        else
          if i < 21 then
            nodeLit320
          else
            nodeLit321
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit322
          else
            nodeLit323
        else
          if i < 25 then
            nodeLit324
          else
            nodeLit325
      else
        if i < 28 then
          if i < 27 then
            nodeLit326
          else
            nodeLit327
        else
          if i < 29 then
            nodeLit328
          else
            nodeLit329

/-- The checks of the nodes `300` to `329`. -/
theorem shard10_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (300 + i))
      (fun v ↦ residualKernel.profStage1 v (300 + i)) (300 + i) (nodeLitG10 i) = true := by
  interval_cases i
  · exact nodeLit300_check
  · exact nodeLit301_check
  · exact nodeLit302_check
  · exact nodeLit303_check
  · exact nodeLit304_check
  · exact nodeLit305_check
  · exact nodeLit306_check
  · exact nodeLit307_check
  · exact nodeLit308_check
  · exact nodeLit309_check
  · exact nodeLit310_check
  · exact nodeLit311_check
  · exact nodeLit312_check
  · exact nodeLit313_check
  · exact nodeLit314_check
  · exact nodeLit315_check
  · exact nodeLit316_check
  · exact nodeLit317_check
  · exact nodeLit318_check
  · exact nodeLit319_check
  · exact nodeLit320_check
  · exact nodeLit321_check
  · exact nodeLit322_check
  · exact nodeLit323_check
  · exact nodeLit324_check
  · exact nodeLit325_check
  · exact nodeLit326_check
  · exact nodeLit327_check
  · exact nodeLit328_check
  · exact nodeLit329_check

end NavierStokes.Nonuniqueness.Shifted.Upper
