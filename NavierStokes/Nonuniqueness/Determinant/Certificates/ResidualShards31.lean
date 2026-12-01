/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes62
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes63
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1550 to 1599

The stored packed pairings of the node `1550 + i` (`resNodeLitG31 i`) and the checks of the nodes
1550 to 1599 (`Certificates/ResidualNodes/Nodes62` to `Nodes63`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1550 + i`. -/
def resNodeLitG31 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1550
          else
            if i < 2 then
              resNode1551
            else
              resNode1552
        else
          if i < 4 then
            resNode1553
          else
            if i < 5 then
              resNode1554
            else
              resNode1555
      else
        if i < 9 then
          if i < 7 then
            resNode1556
          else
            if i < 8 then
              resNode1557
            else
              resNode1558
        else
          if i < 10 then
            resNode1559
          else
            if i < 11 then
              resNode1560
            else
              resNode1561
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1562
          else
            if i < 14 then
              resNode1563
            else
              resNode1564
        else
          if i < 16 then
            resNode1565
          else
            if i < 17 then
              resNode1566
            else
              resNode1567
      else
        if i < 21 then
          if i < 19 then
            resNode1568
          else
            if i < 20 then
              resNode1569
            else
              resNode1570
        else
          if i < 23 then
            if i < 22 then
              resNode1571
            else
              resNode1572
          else
            if i < 24 then
              resNode1573
            else
              resNode1574
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1575
          else
            if i < 27 then
              resNode1576
            else
              resNode1577
        else
          if i < 29 then
            resNode1578
          else
            if i < 30 then
              resNode1579
            else
              resNode1580
      else
        if i < 34 then
          if i < 32 then
            resNode1581
          else
            if i < 33 then
              resNode1582
            else
              resNode1583
        else
          if i < 35 then
            resNode1584
          else
            if i < 36 then
              resNode1585
            else
              resNode1586
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1587
          else
            if i < 39 then
              resNode1588
            else
              resNode1589
        else
          if i < 41 then
            resNode1590
          else
            if i < 42 then
              resNode1591
            else
              resNode1592
      else
        if i < 46 then
          if i < 44 then
            resNode1593
          else
            if i < 45 then
              resNode1594
            else
              resNode1595
        else
          if i < 48 then
            if i < 47 then
              resNode1596
            else
              resNode1597
          else
            if i < 49 then
              resNode1598
            else
              resNode1599

/-- For `i < 50`, node `1550 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG31 i`. -/
theorem resShard31_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1550 + i))
      (fun v ↦ residualKernel.profStage1 v (1550 + i)) (1550 + i) (resNodeLitG31 i) = true := by
  interval_cases i
  · exact resNode1550_check
  · exact resNode1551_check
  · exact resNode1552_check
  · exact resNode1553_check
  · exact resNode1554_check
  · exact resNode1555_check
  · exact resNode1556_check
  · exact resNode1557_check
  · exact resNode1558_check
  · exact resNode1559_check
  · exact resNode1560_check
  · exact resNode1561_check
  · exact resNode1562_check
  · exact resNode1563_check
  · exact resNode1564_check
  · exact resNode1565_check
  · exact resNode1566_check
  · exact resNode1567_check
  · exact resNode1568_check
  · exact resNode1569_check
  · exact resNode1570_check
  · exact resNode1571_check
  · exact resNode1572_check
  · exact resNode1573_check
  · exact resNode1574_check
  · exact resNode1575_check
  · exact resNode1576_check
  · exact resNode1577_check
  · exact resNode1578_check
  · exact resNode1579_check
  · exact resNode1580_check
  · exact resNode1581_check
  · exact resNode1582_check
  · exact resNode1583_check
  · exact resNode1584_check
  · exact resNode1585_check
  · exact resNode1586_check
  · exact resNode1587_check
  · exact resNode1588_check
  · exact resNode1589_check
  · exact resNode1590_check
  · exact resNode1591_check
  · exact resNode1592_check
  · exact resNode1593_check
  · exact resNode1594_check
  · exact resNode1595_check
  · exact resNode1596_check
  · exact resNode1597_check
  · exact resNode1598_check
  · exact resNode1599_check

end NavierStokes.Nonuniqueness.Determinant
