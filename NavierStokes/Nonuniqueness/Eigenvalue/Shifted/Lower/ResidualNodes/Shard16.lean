/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes33

/-!
# The residual node checks of the lower family, nodes 480 to 509

The stored packed pairings of the node `480 + i` (`nodeLitG16 i`) and the checks of the nodes 480 to
509 (`ResidualNodes.Nodes32` to `Nodes33`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `480 + i`. -/
def nodeLitG16 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit480
        else
          if i < 2 then
            nodeLit481
          else
            nodeLit482
      else
        if i < 5 then
          if i < 4 then
            nodeLit483
          else
            nodeLit484
        else
          if i < 6 then
            nodeLit485
          else
            nodeLit486
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit487
          else
            nodeLit488
        else
          if i < 10 then
            nodeLit489
          else
            nodeLit490
      else
        if i < 13 then
          if i < 12 then
            nodeLit491
          else
            nodeLit492
        else
          if i < 14 then
            nodeLit493
          else
            nodeLit494
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit495
        else
          if i < 17 then
            nodeLit496
          else
            nodeLit497
      else
        if i < 20 then
          if i < 19 then
            nodeLit498
          else
            nodeLit499
        else
          if i < 21 then
            nodeLit500
          else
            nodeLit501
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit502
          else
            nodeLit503
        else
          if i < 25 then
            nodeLit504
          else
            nodeLit505
      else
        if i < 28 then
          if i < 27 then
            nodeLit506
          else
            nodeLit507
        else
          if i < 29 then
            nodeLit508
          else
            nodeLit509

/-- The checks of the nodes `480` to `509`. -/
theorem shard16_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (480 + i))
      (fun v ↦ residualKernel.profStage1 v (480 + i)) (480 + i) (nodeLitG16 i) = true := by
  interval_cases i
  · exact nodeLit480_check
  · exact nodeLit481_check
  · exact nodeLit482_check
  · exact nodeLit483_check
  · exact nodeLit484_check
  · exact nodeLit485_check
  · exact nodeLit486_check
  · exact nodeLit487_check
  · exact nodeLit488_check
  · exact nodeLit489_check
  · exact nodeLit490_check
  · exact nodeLit491_check
  · exact nodeLit492_check
  · exact nodeLit493_check
  · exact nodeLit494_check
  · exact nodeLit495_check
  · exact nodeLit496_check
  · exact nodeLit497_check
  · exact nodeLit498_check
  · exact nodeLit499_check
  · exact nodeLit500_check
  · exact nodeLit501_check
  · exact nodeLit502_check
  · exact nodeLit503_check
  · exact nodeLit504_check
  · exact nodeLit505_check
  · exact nodeLit506_check
  · exact nodeLit507_check
  · exact nodeLit508_check
  · exact nodeLit509_check

end NavierStokes.Nonuniqueness.Shifted.Lower
