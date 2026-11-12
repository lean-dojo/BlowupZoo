/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes94
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes95

/-!
# The residual node checks of the lower family, nodes 1410 to 1439

The stored packed pairings of the node `1410 + i` (`nodeLitG47 i`) and the checks of the nodes 1410
to 1439 (`ResidualNodes.Nodes94` to `Nodes95`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1410 + i`. -/
def nodeLitG47 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1410
        else
          if i < 2 then
            nodeLit1411
          else
            nodeLit1412
      else
        if i < 5 then
          if i < 4 then
            nodeLit1413
          else
            nodeLit1414
        else
          if i < 6 then
            nodeLit1415
          else
            nodeLit1416
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1417
          else
            nodeLit1418
        else
          if i < 10 then
            nodeLit1419
          else
            nodeLit1420
      else
        if i < 13 then
          if i < 12 then
            nodeLit1421
          else
            nodeLit1422
        else
          if i < 14 then
            nodeLit1423
          else
            nodeLit1424
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1425
        else
          if i < 17 then
            nodeLit1426
          else
            nodeLit1427
      else
        if i < 20 then
          if i < 19 then
            nodeLit1428
          else
            nodeLit1429
        else
          if i < 21 then
            nodeLit1430
          else
            nodeLit1431
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1432
          else
            nodeLit1433
        else
          if i < 25 then
            nodeLit1434
          else
            nodeLit1435
      else
        if i < 28 then
          if i < 27 then
            nodeLit1436
          else
            nodeLit1437
        else
          if i < 29 then
            nodeLit1438
          else
            nodeLit1439

/-- The checks of the nodes `1410` to `1439`. -/
theorem shard47_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1410 + i))
      (fun v ↦ residualKernel.profStage1 v (1410 + i)) (1410 + i) (nodeLitG47 i) = true := by
  interval_cases i
  · exact nodeLit1410_check
  · exact nodeLit1411_check
  · exact nodeLit1412_check
  · exact nodeLit1413_check
  · exact nodeLit1414_check
  · exact nodeLit1415_check
  · exact nodeLit1416_check
  · exact nodeLit1417_check
  · exact nodeLit1418_check
  · exact nodeLit1419_check
  · exact nodeLit1420_check
  · exact nodeLit1421_check
  · exact nodeLit1422_check
  · exact nodeLit1423_check
  · exact nodeLit1424_check
  · exact nodeLit1425_check
  · exact nodeLit1426_check
  · exact nodeLit1427_check
  · exact nodeLit1428_check
  · exact nodeLit1429_check
  · exact nodeLit1430_check
  · exact nodeLit1431_check
  · exact nodeLit1432_check
  · exact nodeLit1433_check
  · exact nodeLit1434_check
  · exact nodeLit1435_check
  · exact nodeLit1436_check
  · exact nodeLit1437_check
  · exact nodeLit1438_check
  · exact nodeLit1439_check

end NavierStokes.Nonuniqueness.Shifted.Lower
