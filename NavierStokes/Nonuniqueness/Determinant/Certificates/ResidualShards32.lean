/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes64
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes65
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1600 to 1649

The stored packed pairings of the node `1600 + i` (`resNodeLitG32 i`) and the checks of the nodes
1600 to 1649 (`Certificates/ResidualNodes/Nodes64` to `Nodes65`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1600 + i`. -/
def resNodeLitG32 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1600
          else
            if i < 2 then
              resNode1601
            else
              resNode1602
        else
          if i < 4 then
            resNode1603
          else
            if i < 5 then
              resNode1604
            else
              resNode1605
      else
        if i < 9 then
          if i < 7 then
            resNode1606
          else
            if i < 8 then
              resNode1607
            else
              resNode1608
        else
          if i < 10 then
            resNode1609
          else
            if i < 11 then
              resNode1610
            else
              resNode1611
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1612
          else
            if i < 14 then
              resNode1613
            else
              resNode1614
        else
          if i < 16 then
            resNode1615
          else
            if i < 17 then
              resNode1616
            else
              resNode1617
      else
        if i < 21 then
          if i < 19 then
            resNode1618
          else
            if i < 20 then
              resNode1619
            else
              resNode1620
        else
          if i < 23 then
            if i < 22 then
              resNode1621
            else
              resNode1622
          else
            if i < 24 then
              resNode1623
            else
              resNode1624
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1625
          else
            if i < 27 then
              resNode1626
            else
              resNode1627
        else
          if i < 29 then
            resNode1628
          else
            if i < 30 then
              resNode1629
            else
              resNode1630
      else
        if i < 34 then
          if i < 32 then
            resNode1631
          else
            if i < 33 then
              resNode1632
            else
              resNode1633
        else
          if i < 35 then
            resNode1634
          else
            if i < 36 then
              resNode1635
            else
              resNode1636
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1637
          else
            if i < 39 then
              resNode1638
            else
              resNode1639
        else
          if i < 41 then
            resNode1640
          else
            if i < 42 then
              resNode1641
            else
              resNode1642
      else
        if i < 46 then
          if i < 44 then
            resNode1643
          else
            if i < 45 then
              resNode1644
            else
              resNode1645
        else
          if i < 48 then
            if i < 47 then
              resNode1646
            else
              resNode1647
          else
            if i < 49 then
              resNode1648
            else
              resNode1649

/-- For `i < 50`, node `1600 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG32 i`. -/
theorem resShard32_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1600 + i))
      (fun v ↦ residualKernel.profStage1 v (1600 + i)) (1600 + i) (resNodeLitG32 i) = true := by
  interval_cases i
  · exact resNode1600_check
  · exact resNode1601_check
  · exact resNode1602_check
  · exact resNode1603_check
  · exact resNode1604_check
  · exact resNode1605_check
  · exact resNode1606_check
  · exact resNode1607_check
  · exact resNode1608_check
  · exact resNode1609_check
  · exact resNode1610_check
  · exact resNode1611_check
  · exact resNode1612_check
  · exact resNode1613_check
  · exact resNode1614_check
  · exact resNode1615_check
  · exact resNode1616_check
  · exact resNode1617_check
  · exact resNode1618_check
  · exact resNode1619_check
  · exact resNode1620_check
  · exact resNode1621_check
  · exact resNode1622_check
  · exact resNode1623_check
  · exact resNode1624_check
  · exact resNode1625_check
  · exact resNode1626_check
  · exact resNode1627_check
  · exact resNode1628_check
  · exact resNode1629_check
  · exact resNode1630_check
  · exact resNode1631_check
  · exact resNode1632_check
  · exact resNode1633_check
  · exact resNode1634_check
  · exact resNode1635_check
  · exact resNode1636_check
  · exact resNode1637_check
  · exact resNode1638_check
  · exact resNode1639_check
  · exact resNode1640_check
  · exact resNode1641_check
  · exact resNode1642_check
  · exact resNode1643_check
  · exact resNode1644_check
  · exact resNode1645_check
  · exact resNode1646_check
  · exact resNode1647_check
  · exact resNode1648_check
  · exact resNode1649_check

end NavierStokes.Nonuniqueness.Determinant
