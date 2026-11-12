/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes100
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes101

/-!
# The residual node checks of the lower family, nodes 1500 to 1529

The stored packed pairings of the node `1500 + i` (`nodeLitG50 i`) and the checks of the nodes 1500
to 1529 (`ResidualNodes.Nodes100` to `Nodes101`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1500 + i`. -/
def nodeLitG50 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1500
        else
          if i < 2 then
            nodeLit1501
          else
            nodeLit1502
      else
        if i < 5 then
          if i < 4 then
            nodeLit1503
          else
            nodeLit1504
        else
          if i < 6 then
            nodeLit1505
          else
            nodeLit1506
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1507
          else
            nodeLit1508
        else
          if i < 10 then
            nodeLit1509
          else
            nodeLit1510
      else
        if i < 13 then
          if i < 12 then
            nodeLit1511
          else
            nodeLit1512
        else
          if i < 14 then
            nodeLit1513
          else
            nodeLit1514
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1515
        else
          if i < 17 then
            nodeLit1516
          else
            nodeLit1517
      else
        if i < 20 then
          if i < 19 then
            nodeLit1518
          else
            nodeLit1519
        else
          if i < 21 then
            nodeLit1520
          else
            nodeLit1521
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1522
          else
            nodeLit1523
        else
          if i < 25 then
            nodeLit1524
          else
            nodeLit1525
      else
        if i < 28 then
          if i < 27 then
            nodeLit1526
          else
            nodeLit1527
        else
          if i < 29 then
            nodeLit1528
          else
            nodeLit1529

/-- The checks of the nodes `1500` to `1529`. -/
theorem shard50_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1500 + i))
      (fun v ↦ residualKernel.profStage1 v (1500 + i)) (1500 + i) (nodeLitG50 i) = true := by
  interval_cases i
  · exact nodeLit1500_check
  · exact nodeLit1501_check
  · exact nodeLit1502_check
  · exact nodeLit1503_check
  · exact nodeLit1504_check
  · exact nodeLit1505_check
  · exact nodeLit1506_check
  · exact nodeLit1507_check
  · exact nodeLit1508_check
  · exact nodeLit1509_check
  · exact nodeLit1510_check
  · exact nodeLit1511_check
  · exact nodeLit1512_check
  · exact nodeLit1513_check
  · exact nodeLit1514_check
  · exact nodeLit1515_check
  · exact nodeLit1516_check
  · exact nodeLit1517_check
  · exact nodeLit1518_check
  · exact nodeLit1519_check
  · exact nodeLit1520_check
  · exact nodeLit1521_check
  · exact nodeLit1522_check
  · exact nodeLit1523_check
  · exact nodeLit1524_check
  · exact nodeLit1525_check
  · exact nodeLit1526_check
  · exact nodeLit1527_check
  · exact nodeLit1528_check
  · exact nodeLit1529_check

end NavierStokes.Nonuniqueness.Shifted.Lower
