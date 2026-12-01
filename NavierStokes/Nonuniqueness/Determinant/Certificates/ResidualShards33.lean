/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes66
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes67
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1650 to 1699

The stored packed pairings of the node `1650 + i` (`resNodeLitG33 i`) and the checks of the nodes
1650 to 1699 (`Certificates/ResidualNodes/Nodes66` to `Nodes67`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1650 + i`. -/
def resNodeLitG33 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1650
          else
            if i < 2 then
              resNode1651
            else
              resNode1652
        else
          if i < 4 then
            resNode1653
          else
            if i < 5 then
              resNode1654
            else
              resNode1655
      else
        if i < 9 then
          if i < 7 then
            resNode1656
          else
            if i < 8 then
              resNode1657
            else
              resNode1658
        else
          if i < 10 then
            resNode1659
          else
            if i < 11 then
              resNode1660
            else
              resNode1661
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1662
          else
            if i < 14 then
              resNode1663
            else
              resNode1664
        else
          if i < 16 then
            resNode1665
          else
            if i < 17 then
              resNode1666
            else
              resNode1667
      else
        if i < 21 then
          if i < 19 then
            resNode1668
          else
            if i < 20 then
              resNode1669
            else
              resNode1670
        else
          if i < 23 then
            if i < 22 then
              resNode1671
            else
              resNode1672
          else
            if i < 24 then
              resNode1673
            else
              resNode1674
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1675
          else
            if i < 27 then
              resNode1676
            else
              resNode1677
        else
          if i < 29 then
            resNode1678
          else
            if i < 30 then
              resNode1679
            else
              resNode1680
      else
        if i < 34 then
          if i < 32 then
            resNode1681
          else
            if i < 33 then
              resNode1682
            else
              resNode1683
        else
          if i < 35 then
            resNode1684
          else
            if i < 36 then
              resNode1685
            else
              resNode1686
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1687
          else
            if i < 39 then
              resNode1688
            else
              resNode1689
        else
          if i < 41 then
            resNode1690
          else
            if i < 42 then
              resNode1691
            else
              resNode1692
      else
        if i < 46 then
          if i < 44 then
            resNode1693
          else
            if i < 45 then
              resNode1694
            else
              resNode1695
        else
          if i < 48 then
            if i < 47 then
              resNode1696
            else
              resNode1697
          else
            if i < 49 then
              resNode1698
            else
              resNode1699

/-- For `i < 50`, node `1650 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG33 i`. -/
theorem resShard33_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1650 + i))
      (fun v ↦ residualKernel.profStage1 v (1650 + i)) (1650 + i) (resNodeLitG33 i) = true := by
  interval_cases i
  · exact resNode1650_check
  · exact resNode1651_check
  · exact resNode1652_check
  · exact resNode1653_check
  · exact resNode1654_check
  · exact resNode1655_check
  · exact resNode1656_check
  · exact resNode1657_check
  · exact resNode1658_check
  · exact resNode1659_check
  · exact resNode1660_check
  · exact resNode1661_check
  · exact resNode1662_check
  · exact resNode1663_check
  · exact resNode1664_check
  · exact resNode1665_check
  · exact resNode1666_check
  · exact resNode1667_check
  · exact resNode1668_check
  · exact resNode1669_check
  · exact resNode1670_check
  · exact resNode1671_check
  · exact resNode1672_check
  · exact resNode1673_check
  · exact resNode1674_check
  · exact resNode1675_check
  · exact resNode1676_check
  · exact resNode1677_check
  · exact resNode1678_check
  · exact resNode1679_check
  · exact resNode1680_check
  · exact resNode1681_check
  · exact resNode1682_check
  · exact resNode1683_check
  · exact resNode1684_check
  · exact resNode1685_check
  · exact resNode1686_check
  · exact resNode1687_check
  · exact resNode1688_check
  · exact resNode1689_check
  · exact resNode1690_check
  · exact resNode1691_check
  · exact resNode1692_check
  · exact resNode1693_check
  · exact resNode1694_check
  · exact resNode1695_check
  · exact resNode1696_check
  · exact resNode1697_check
  · exact resNode1698_check
  · exact resNode1699_check

end NavierStokes.Nonuniqueness.Determinant
