/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes102
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes103

/-!
# The residual node checks of the upper family, nodes 1530 to 1559

The stored packed pairings of the node `1530 + i` (`nodeLitG51 i`) and the checks of the nodes 1530
to 1559 (`ResidualNodes.Nodes102` to `Nodes103`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1530 + i`. -/
def nodeLitG51 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1530
        else
          if i < 2 then
            nodeLit1531
          else
            nodeLit1532
      else
        if i < 5 then
          if i < 4 then
            nodeLit1533
          else
            nodeLit1534
        else
          if i < 6 then
            nodeLit1535
          else
            nodeLit1536
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1537
          else
            nodeLit1538
        else
          if i < 10 then
            nodeLit1539
          else
            nodeLit1540
      else
        if i < 13 then
          if i < 12 then
            nodeLit1541
          else
            nodeLit1542
        else
          if i < 14 then
            nodeLit1543
          else
            nodeLit1544
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1545
        else
          if i < 17 then
            nodeLit1546
          else
            nodeLit1547
      else
        if i < 20 then
          if i < 19 then
            nodeLit1548
          else
            nodeLit1549
        else
          if i < 21 then
            nodeLit1550
          else
            nodeLit1551
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1552
          else
            nodeLit1553
        else
          if i < 25 then
            nodeLit1554
          else
            nodeLit1555
      else
        if i < 28 then
          if i < 27 then
            nodeLit1556
          else
            nodeLit1557
        else
          if i < 29 then
            nodeLit1558
          else
            nodeLit1559

/-- The checks of the nodes `1530` to `1559`. -/
theorem shard51_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1530 + i))
      (fun v ↦ residualKernel.profStage1 v (1530 + i)) (1530 + i) (nodeLitG51 i) = true := by
  interval_cases i
  · exact nodeLit1530_check
  · exact nodeLit1531_check
  · exact nodeLit1532_check
  · exact nodeLit1533_check
  · exact nodeLit1534_check
  · exact nodeLit1535_check
  · exact nodeLit1536_check
  · exact nodeLit1537_check
  · exact nodeLit1538_check
  · exact nodeLit1539_check
  · exact nodeLit1540_check
  · exact nodeLit1541_check
  · exact nodeLit1542_check
  · exact nodeLit1543_check
  · exact nodeLit1544_check
  · exact nodeLit1545_check
  · exact nodeLit1546_check
  · exact nodeLit1547_check
  · exact nodeLit1548_check
  · exact nodeLit1549_check
  · exact nodeLit1550_check
  · exact nodeLit1551_check
  · exact nodeLit1552_check
  · exact nodeLit1553_check
  · exact nodeLit1554_check
  · exact nodeLit1555_check
  · exact nodeLit1556_check
  · exact nodeLit1557_check
  · exact nodeLit1558_check
  · exact nodeLit1559_check

end NavierStokes.Nonuniqueness.Shifted.Upper
