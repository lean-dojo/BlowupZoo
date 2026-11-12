/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes98
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes99

/-!
# The residual node checks of the lower family, nodes 1470 to 1499

The stored packed pairings of the node `1470 + i` (`nodeLitG49 i`) and the checks of the nodes 1470
to 1499 (`ResidualNodes.Nodes98` to `Nodes99`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1470 + i`. -/
def nodeLitG49 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1470
        else
          if i < 2 then
            nodeLit1471
          else
            nodeLit1472
      else
        if i < 5 then
          if i < 4 then
            nodeLit1473
          else
            nodeLit1474
        else
          if i < 6 then
            nodeLit1475
          else
            nodeLit1476
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1477
          else
            nodeLit1478
        else
          if i < 10 then
            nodeLit1479
          else
            nodeLit1480
      else
        if i < 13 then
          if i < 12 then
            nodeLit1481
          else
            nodeLit1482
        else
          if i < 14 then
            nodeLit1483
          else
            nodeLit1484
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1485
        else
          if i < 17 then
            nodeLit1486
          else
            nodeLit1487
      else
        if i < 20 then
          if i < 19 then
            nodeLit1488
          else
            nodeLit1489
        else
          if i < 21 then
            nodeLit1490
          else
            nodeLit1491
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1492
          else
            nodeLit1493
        else
          if i < 25 then
            nodeLit1494
          else
            nodeLit1495
      else
        if i < 28 then
          if i < 27 then
            nodeLit1496
          else
            nodeLit1497
        else
          if i < 29 then
            nodeLit1498
          else
            nodeLit1499

/-- The checks of the nodes `1470` to `1499`. -/
theorem shard49_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1470 + i))
      (fun v ↦ residualKernel.profStage1 v (1470 + i)) (1470 + i) (nodeLitG49 i) = true := by
  interval_cases i
  · exact nodeLit1470_check
  · exact nodeLit1471_check
  · exact nodeLit1472_check
  · exact nodeLit1473_check
  · exact nodeLit1474_check
  · exact nodeLit1475_check
  · exact nodeLit1476_check
  · exact nodeLit1477_check
  · exact nodeLit1478_check
  · exact nodeLit1479_check
  · exact nodeLit1480_check
  · exact nodeLit1481_check
  · exact nodeLit1482_check
  · exact nodeLit1483_check
  · exact nodeLit1484_check
  · exact nodeLit1485_check
  · exact nodeLit1486_check
  · exact nodeLit1487_check
  · exact nodeLit1488_check
  · exact nodeLit1489_check
  · exact nodeLit1490_check
  · exact nodeLit1491_check
  · exact nodeLit1492_check
  · exact nodeLit1493_check
  · exact nodeLit1494_check
  · exact nodeLit1495_check
  · exact nodeLit1496_check
  · exact nodeLit1497_check
  · exact nodeLit1498_check
  · exact nodeLit1499_check

end NavierStokes.Nonuniqueness.Shifted.Lower
