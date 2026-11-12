/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes96
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes97

/-!
# The residual node checks of the lower family, nodes 1440 to 1469

The stored packed pairings of the node `1440 + i` (`nodeLitG48 i`) and the checks of the nodes 1440
to 1469 (`ResidualNodes.Nodes96` to `Nodes97`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1440 + i`. -/
def nodeLitG48 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1440
        else
          if i < 2 then
            nodeLit1441
          else
            nodeLit1442
      else
        if i < 5 then
          if i < 4 then
            nodeLit1443
          else
            nodeLit1444
        else
          if i < 6 then
            nodeLit1445
          else
            nodeLit1446
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1447
          else
            nodeLit1448
        else
          if i < 10 then
            nodeLit1449
          else
            nodeLit1450
      else
        if i < 13 then
          if i < 12 then
            nodeLit1451
          else
            nodeLit1452
        else
          if i < 14 then
            nodeLit1453
          else
            nodeLit1454
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1455
        else
          if i < 17 then
            nodeLit1456
          else
            nodeLit1457
      else
        if i < 20 then
          if i < 19 then
            nodeLit1458
          else
            nodeLit1459
        else
          if i < 21 then
            nodeLit1460
          else
            nodeLit1461
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1462
          else
            nodeLit1463
        else
          if i < 25 then
            nodeLit1464
          else
            nodeLit1465
      else
        if i < 28 then
          if i < 27 then
            nodeLit1466
          else
            nodeLit1467
        else
          if i < 29 then
            nodeLit1468
          else
            nodeLit1469

/-- The checks of the nodes `1440` to `1469`. -/
theorem shard48_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1440 + i))
      (fun v ↦ residualKernel.profStage1 v (1440 + i)) (1440 + i) (nodeLitG48 i) = true := by
  interval_cases i
  · exact nodeLit1440_check
  · exact nodeLit1441_check
  · exact nodeLit1442_check
  · exact nodeLit1443_check
  · exact nodeLit1444_check
  · exact nodeLit1445_check
  · exact nodeLit1446_check
  · exact nodeLit1447_check
  · exact nodeLit1448_check
  · exact nodeLit1449_check
  · exact nodeLit1450_check
  · exact nodeLit1451_check
  · exact nodeLit1452_check
  · exact nodeLit1453_check
  · exact nodeLit1454_check
  · exact nodeLit1455_check
  · exact nodeLit1456_check
  · exact nodeLit1457_check
  · exact nodeLit1458_check
  · exact nodeLit1459_check
  · exact nodeLit1460_check
  · exact nodeLit1461_check
  · exact nodeLit1462_check
  · exact nodeLit1463_check
  · exact nodeLit1464_check
  · exact nodeLit1465_check
  · exact nodeLit1466_check
  · exact nodeLit1467_check
  · exact nodeLit1468_check
  · exact nodeLit1469_check

end NavierStokes.Nonuniqueness.Shifted.Lower
