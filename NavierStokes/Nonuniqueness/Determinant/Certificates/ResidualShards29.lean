/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes58
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes59
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1450 to 1499

The stored packed pairings of the node `1450 + i` (`resNodeLitG29 i`) and the checks of the nodes
1450 to 1499 (`Certificates/ResidualNodes/Nodes58` to `Nodes59`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1450 + i`. -/
def resNodeLitG29 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1450
          else
            if i < 2 then
              resNode1451
            else
              resNode1452
        else
          if i < 4 then
            resNode1453
          else
            if i < 5 then
              resNode1454
            else
              resNode1455
      else
        if i < 9 then
          if i < 7 then
            resNode1456
          else
            if i < 8 then
              resNode1457
            else
              resNode1458
        else
          if i < 10 then
            resNode1459
          else
            if i < 11 then
              resNode1460
            else
              resNode1461
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1462
          else
            if i < 14 then
              resNode1463
            else
              resNode1464
        else
          if i < 16 then
            resNode1465
          else
            if i < 17 then
              resNode1466
            else
              resNode1467
      else
        if i < 21 then
          if i < 19 then
            resNode1468
          else
            if i < 20 then
              resNode1469
            else
              resNode1470
        else
          if i < 23 then
            if i < 22 then
              resNode1471
            else
              resNode1472
          else
            if i < 24 then
              resNode1473
            else
              resNode1474
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1475
          else
            if i < 27 then
              resNode1476
            else
              resNode1477
        else
          if i < 29 then
            resNode1478
          else
            if i < 30 then
              resNode1479
            else
              resNode1480
      else
        if i < 34 then
          if i < 32 then
            resNode1481
          else
            if i < 33 then
              resNode1482
            else
              resNode1483
        else
          if i < 35 then
            resNode1484
          else
            if i < 36 then
              resNode1485
            else
              resNode1486
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1487
          else
            if i < 39 then
              resNode1488
            else
              resNode1489
        else
          if i < 41 then
            resNode1490
          else
            if i < 42 then
              resNode1491
            else
              resNode1492
      else
        if i < 46 then
          if i < 44 then
            resNode1493
          else
            if i < 45 then
              resNode1494
            else
              resNode1495
        else
          if i < 48 then
            if i < 47 then
              resNode1496
            else
              resNode1497
          else
            if i < 49 then
              resNode1498
            else
              resNode1499

/-- For `i < 50`, node `1450 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG29 i`. -/
theorem resShard29_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1450 + i))
      (fun v ↦ residualKernel.profStage1 v (1450 + i)) (1450 + i) (resNodeLitG29 i) = true := by
  interval_cases i
  · exact resNode1450_check
  · exact resNode1451_check
  · exact resNode1452_check
  · exact resNode1453_check
  · exact resNode1454_check
  · exact resNode1455_check
  · exact resNode1456_check
  · exact resNode1457_check
  · exact resNode1458_check
  · exact resNode1459_check
  · exact resNode1460_check
  · exact resNode1461_check
  · exact resNode1462_check
  · exact resNode1463_check
  · exact resNode1464_check
  · exact resNode1465_check
  · exact resNode1466_check
  · exact resNode1467_check
  · exact resNode1468_check
  · exact resNode1469_check
  · exact resNode1470_check
  · exact resNode1471_check
  · exact resNode1472_check
  · exact resNode1473_check
  · exact resNode1474_check
  · exact resNode1475_check
  · exact resNode1476_check
  · exact resNode1477_check
  · exact resNode1478_check
  · exact resNode1479_check
  · exact resNode1480_check
  · exact resNode1481_check
  · exact resNode1482_check
  · exact resNode1483_check
  · exact resNode1484_check
  · exact resNode1485_check
  · exact resNode1486_check
  · exact resNode1487_check
  · exact resNode1488_check
  · exact resNode1489_check
  · exact resNode1490_check
  · exact resNode1491_check
  · exact resNode1492_check
  · exact resNode1493_check
  · exact resNode1494_check
  · exact resNode1495_check
  · exact resNode1496_check
  · exact resNode1497_check
  · exact resNode1498_check
  · exact resNode1499_check

end NavierStokes.Nonuniqueness.Determinant
