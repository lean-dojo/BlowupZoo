/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes104
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes105

/-!
# The residual node checks of the upper family, nodes 1560 to 1589

The stored packed pairings of the node `1560 + i` (`nodeLitG52 i`) and the checks of the nodes 1560
to 1589 (`ResidualNodes.Nodes104` to `Nodes105`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1560 + i`. -/
def nodeLitG52 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1560
        else
          if i < 2 then
            nodeLit1561
          else
            nodeLit1562
      else
        if i < 5 then
          if i < 4 then
            nodeLit1563
          else
            nodeLit1564
        else
          if i < 6 then
            nodeLit1565
          else
            nodeLit1566
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1567
          else
            nodeLit1568
        else
          if i < 10 then
            nodeLit1569
          else
            nodeLit1570
      else
        if i < 13 then
          if i < 12 then
            nodeLit1571
          else
            nodeLit1572
        else
          if i < 14 then
            nodeLit1573
          else
            nodeLit1574
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1575
        else
          if i < 17 then
            nodeLit1576
          else
            nodeLit1577
      else
        if i < 20 then
          if i < 19 then
            nodeLit1578
          else
            nodeLit1579
        else
          if i < 21 then
            nodeLit1580
          else
            nodeLit1581
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1582
          else
            nodeLit1583
        else
          if i < 25 then
            nodeLit1584
          else
            nodeLit1585
      else
        if i < 28 then
          if i < 27 then
            nodeLit1586
          else
            nodeLit1587
        else
          if i < 29 then
            nodeLit1588
          else
            nodeLit1589

/-- The checks of the nodes `1560` to `1589`. -/
theorem shard52_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1560 + i))
      (fun v ↦ residualKernel.profStage1 v (1560 + i)) (1560 + i) (nodeLitG52 i) = true := by
  interval_cases i
  · exact nodeLit1560_check
  · exact nodeLit1561_check
  · exact nodeLit1562_check
  · exact nodeLit1563_check
  · exact nodeLit1564_check
  · exact nodeLit1565_check
  · exact nodeLit1566_check
  · exact nodeLit1567_check
  · exact nodeLit1568_check
  · exact nodeLit1569_check
  · exact nodeLit1570_check
  · exact nodeLit1571_check
  · exact nodeLit1572_check
  · exact nodeLit1573_check
  · exact nodeLit1574_check
  · exact nodeLit1575_check
  · exact nodeLit1576_check
  · exact nodeLit1577_check
  · exact nodeLit1578_check
  · exact nodeLit1579_check
  · exact nodeLit1580_check
  · exact nodeLit1581_check
  · exact nodeLit1582_check
  · exact nodeLit1583_check
  · exact nodeLit1584_check
  · exact nodeLit1585_check
  · exact nodeLit1586_check
  · exact nodeLit1587_check
  · exact nodeLit1588_check
  · exact nodeLit1589_check

end NavierStokes.Nonuniqueness.Shifted.Upper
