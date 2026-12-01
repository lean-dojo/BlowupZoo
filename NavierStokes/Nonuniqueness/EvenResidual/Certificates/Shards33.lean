/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes66
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes67
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1650 to 1699

The stored packed pairings of the node `1650 + i` (`evNodeLitG33 i`) and the checks of the nodes
1650 to 1699 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1650 + i`. -/
def evNodeLitG33 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1650
          else
            if i < 2 then
              evNode1651
            else
              evNode1652
        else
          if i < 4 then
            evNode1653
          else
            if i < 5 then
              evNode1654
            else
              evNode1655
      else
        if i < 9 then
          if i < 7 then
            evNode1656
          else
            if i < 8 then
              evNode1657
            else
              evNode1658
        else
          if i < 10 then
            evNode1659
          else
            if i < 11 then
              evNode1660
            else
              evNode1661
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1662
          else
            if i < 14 then
              evNode1663
            else
              evNode1664
        else
          if i < 16 then
            evNode1665
          else
            if i < 17 then
              evNode1666
            else
              evNode1667
      else
        if i < 21 then
          if i < 19 then
            evNode1668
          else
            if i < 20 then
              evNode1669
            else
              evNode1670
        else
          if i < 23 then
            if i < 22 then
              evNode1671
            else
              evNode1672
          else
            if i < 24 then
              evNode1673
            else
              evNode1674
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1675
          else
            if i < 27 then
              evNode1676
            else
              evNode1677
        else
          if i < 29 then
            evNode1678
          else
            if i < 30 then
              evNode1679
            else
              evNode1680
      else
        if i < 34 then
          if i < 32 then
            evNode1681
          else
            if i < 33 then
              evNode1682
            else
              evNode1683
        else
          if i < 35 then
            evNode1684
          else
            if i < 36 then
              evNode1685
            else
              evNode1686
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1687
          else
            if i < 39 then
              evNode1688
            else
              evNode1689
        else
          if i < 41 then
            evNode1690
          else
            if i < 42 then
              evNode1691
            else
              evNode1692
      else
        if i < 46 then
          if i < 44 then
            evNode1693
          else
            if i < 45 then
              evNode1694
            else
              evNode1695
        else
          if i < 48 then
            if i < 47 then
              evNode1696
            else
              evNode1697
          else
            if i < 49 then
              evNode1698
            else
              evNode1699

/-- For `i < 50`, the stored values of node `1650 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG33 i`. -/
theorem evShard33_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1650 + i))
      (fun v ↦ evenKernel.profStage1 v (1650 + i)) (1650 + i) (evNodeLitG33 i) = true := by
  interval_cases i
  · exact evNode1650_check
  · exact evNode1651_check
  · exact evNode1652_check
  · exact evNode1653_check
  · exact evNode1654_check
  · exact evNode1655_check
  · exact evNode1656_check
  · exact evNode1657_check
  · exact evNode1658_check
  · exact evNode1659_check
  · exact evNode1660_check
  · exact evNode1661_check
  · exact evNode1662_check
  · exact evNode1663_check
  · exact evNode1664_check
  · exact evNode1665_check
  · exact evNode1666_check
  · exact evNode1667_check
  · exact evNode1668_check
  · exact evNode1669_check
  · exact evNode1670_check
  · exact evNode1671_check
  · exact evNode1672_check
  · exact evNode1673_check
  · exact evNode1674_check
  · exact evNode1675_check
  · exact evNode1676_check
  · exact evNode1677_check
  · exact evNode1678_check
  · exact evNode1679_check
  · exact evNode1680_check
  · exact evNode1681_check
  · exact evNode1682_check
  · exact evNode1683_check
  · exact evNode1684_check
  · exact evNode1685_check
  · exact evNode1686_check
  · exact evNode1687_check
  · exact evNode1688_check
  · exact evNode1689_check
  · exact evNode1690_check
  · exact evNode1691_check
  · exact evNode1692_check
  · exact evNode1693_check
  · exact evNode1694_check
  · exact evNode1695_check
  · exact evNode1696_check
  · exact evNode1697_check
  · exact evNode1698_check
  · exact evNode1699_check

end NavierStokes.Nonuniqueness.EvenResidual
