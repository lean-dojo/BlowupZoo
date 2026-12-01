/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes60
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes61
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1500 to 1549

The stored packed pairings of the node `1500 + i` (`resNodeLitG30 i`) and the checks of the nodes
1500 to 1549 (`Certificates/ResidualNodes/Nodes60` to `Nodes61`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1500 + i`. -/
def resNodeLitG30 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1500
          else
            if i < 2 then
              resNode1501
            else
              resNode1502
        else
          if i < 4 then
            resNode1503
          else
            if i < 5 then
              resNode1504
            else
              resNode1505
      else
        if i < 9 then
          if i < 7 then
            resNode1506
          else
            if i < 8 then
              resNode1507
            else
              resNode1508
        else
          if i < 10 then
            resNode1509
          else
            if i < 11 then
              resNode1510
            else
              resNode1511
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1512
          else
            if i < 14 then
              resNode1513
            else
              resNode1514
        else
          if i < 16 then
            resNode1515
          else
            if i < 17 then
              resNode1516
            else
              resNode1517
      else
        if i < 21 then
          if i < 19 then
            resNode1518
          else
            if i < 20 then
              resNode1519
            else
              resNode1520
        else
          if i < 23 then
            if i < 22 then
              resNode1521
            else
              resNode1522
          else
            if i < 24 then
              resNode1523
            else
              resNode1524
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1525
          else
            if i < 27 then
              resNode1526
            else
              resNode1527
        else
          if i < 29 then
            resNode1528
          else
            if i < 30 then
              resNode1529
            else
              resNode1530
      else
        if i < 34 then
          if i < 32 then
            resNode1531
          else
            if i < 33 then
              resNode1532
            else
              resNode1533
        else
          if i < 35 then
            resNode1534
          else
            if i < 36 then
              resNode1535
            else
              resNode1536
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1537
          else
            if i < 39 then
              resNode1538
            else
              resNode1539
        else
          if i < 41 then
            resNode1540
          else
            if i < 42 then
              resNode1541
            else
              resNode1542
      else
        if i < 46 then
          if i < 44 then
            resNode1543
          else
            if i < 45 then
              resNode1544
            else
              resNode1545
        else
          if i < 48 then
            if i < 47 then
              resNode1546
            else
              resNode1547
          else
            if i < 49 then
              resNode1548
            else
              resNode1549

/-- For `i < 50`, node `1500 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG30 i`. -/
theorem resShard30_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1500 + i))
      (fun v ↦ residualKernel.profStage1 v (1500 + i)) (1500 + i) (resNodeLitG30 i) = true := by
  interval_cases i
  · exact resNode1500_check
  · exact resNode1501_check
  · exact resNode1502_check
  · exact resNode1503_check
  · exact resNode1504_check
  · exact resNode1505_check
  · exact resNode1506_check
  · exact resNode1507_check
  · exact resNode1508_check
  · exact resNode1509_check
  · exact resNode1510_check
  · exact resNode1511_check
  · exact resNode1512_check
  · exact resNode1513_check
  · exact resNode1514_check
  · exact resNode1515_check
  · exact resNode1516_check
  · exact resNode1517_check
  · exact resNode1518_check
  · exact resNode1519_check
  · exact resNode1520_check
  · exact resNode1521_check
  · exact resNode1522_check
  · exact resNode1523_check
  · exact resNode1524_check
  · exact resNode1525_check
  · exact resNode1526_check
  · exact resNode1527_check
  · exact resNode1528_check
  · exact resNode1529_check
  · exact resNode1530_check
  · exact resNode1531_check
  · exact resNode1532_check
  · exact resNode1533_check
  · exact resNode1534_check
  · exact resNode1535_check
  · exact resNode1536_check
  · exact resNode1537_check
  · exact resNode1538_check
  · exact resNode1539_check
  · exact resNode1540_check
  · exact resNode1541_check
  · exact resNode1542_check
  · exact resNode1543_check
  · exact resNode1544_check
  · exact resNode1545_check
  · exact resNode1546_check
  · exact resNode1547_check
  · exact resNode1548_check
  · exact resNode1549_check

end NavierStokes.Nonuniqueness.Determinant
