/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes68
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes69
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1700 to 1749

The stored packed pairings of the node `1700 + i` (`resNodeLitG34 i`) and the checks of the nodes
1700 to 1749 (`Certificates/ResidualNodes/Nodes68` to `Nodes69`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1700 + i`. -/
def resNodeLitG34 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1700
          else
            if i < 2 then
              resNode1701
            else
              resNode1702
        else
          if i < 4 then
            resNode1703
          else
            if i < 5 then
              resNode1704
            else
              resNode1705
      else
        if i < 9 then
          if i < 7 then
            resNode1706
          else
            if i < 8 then
              resNode1707
            else
              resNode1708
        else
          if i < 10 then
            resNode1709
          else
            if i < 11 then
              resNode1710
            else
              resNode1711
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1712
          else
            if i < 14 then
              resNode1713
            else
              resNode1714
        else
          if i < 16 then
            resNode1715
          else
            if i < 17 then
              resNode1716
            else
              resNode1717
      else
        if i < 21 then
          if i < 19 then
            resNode1718
          else
            if i < 20 then
              resNode1719
            else
              resNode1720
        else
          if i < 23 then
            if i < 22 then
              resNode1721
            else
              resNode1722
          else
            if i < 24 then
              resNode1723
            else
              resNode1724
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1725
          else
            if i < 27 then
              resNode1726
            else
              resNode1727
        else
          if i < 29 then
            resNode1728
          else
            if i < 30 then
              resNode1729
            else
              resNode1730
      else
        if i < 34 then
          if i < 32 then
            resNode1731
          else
            if i < 33 then
              resNode1732
            else
              resNode1733
        else
          if i < 35 then
            resNode1734
          else
            if i < 36 then
              resNode1735
            else
              resNode1736
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1737
          else
            if i < 39 then
              resNode1738
            else
              resNode1739
        else
          if i < 41 then
            resNode1740
          else
            if i < 42 then
              resNode1741
            else
              resNode1742
      else
        if i < 46 then
          if i < 44 then
            resNode1743
          else
            if i < 45 then
              resNode1744
            else
              resNode1745
        else
          if i < 48 then
            if i < 47 then
              resNode1746
            else
              resNode1747
          else
            if i < 49 then
              resNode1748
            else
              resNode1749

/-- For `i < 50`, node `1700 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG34 i`. -/
theorem resShard34_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1700 + i))
      (fun v ↦ residualKernel.profStage1 v (1700 + i)) (1700 + i) (resNodeLitG34 i) = true := by
  interval_cases i
  · exact resNode1700_check
  · exact resNode1701_check
  · exact resNode1702_check
  · exact resNode1703_check
  · exact resNode1704_check
  · exact resNode1705_check
  · exact resNode1706_check
  · exact resNode1707_check
  · exact resNode1708_check
  · exact resNode1709_check
  · exact resNode1710_check
  · exact resNode1711_check
  · exact resNode1712_check
  · exact resNode1713_check
  · exact resNode1714_check
  · exact resNode1715_check
  · exact resNode1716_check
  · exact resNode1717_check
  · exact resNode1718_check
  · exact resNode1719_check
  · exact resNode1720_check
  · exact resNode1721_check
  · exact resNode1722_check
  · exact resNode1723_check
  · exact resNode1724_check
  · exact resNode1725_check
  · exact resNode1726_check
  · exact resNode1727_check
  · exact resNode1728_check
  · exact resNode1729_check
  · exact resNode1730_check
  · exact resNode1731_check
  · exact resNode1732_check
  · exact resNode1733_check
  · exact resNode1734_check
  · exact resNode1735_check
  · exact resNode1736_check
  · exact resNode1737_check
  · exact resNode1738_check
  · exact resNode1739_check
  · exact resNode1740_check
  · exact resNode1741_check
  · exact resNode1742_check
  · exact resNode1743_check
  · exact resNode1744_check
  · exact resNode1745_check
  · exact resNode1746_check
  · exact resNode1747_check
  · exact resNode1748_check
  · exact resNode1749_check

end NavierStokes.Nonuniqueness.Determinant
