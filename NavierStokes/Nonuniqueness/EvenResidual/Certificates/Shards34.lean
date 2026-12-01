/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes68
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes69
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1700 to 1749

The stored packed pairings of the node `1700 + i` (`evNodeLitG34 i`) and the checks of the nodes
1700 to 1749 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1700 + i`. -/
def evNodeLitG34 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1700
          else
            if i < 2 then
              evNode1701
            else
              evNode1702
        else
          if i < 4 then
            evNode1703
          else
            if i < 5 then
              evNode1704
            else
              evNode1705
      else
        if i < 9 then
          if i < 7 then
            evNode1706
          else
            if i < 8 then
              evNode1707
            else
              evNode1708
        else
          if i < 10 then
            evNode1709
          else
            if i < 11 then
              evNode1710
            else
              evNode1711
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1712
          else
            if i < 14 then
              evNode1713
            else
              evNode1714
        else
          if i < 16 then
            evNode1715
          else
            if i < 17 then
              evNode1716
            else
              evNode1717
      else
        if i < 21 then
          if i < 19 then
            evNode1718
          else
            if i < 20 then
              evNode1719
            else
              evNode1720
        else
          if i < 23 then
            if i < 22 then
              evNode1721
            else
              evNode1722
          else
            if i < 24 then
              evNode1723
            else
              evNode1724
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1725
          else
            if i < 27 then
              evNode1726
            else
              evNode1727
        else
          if i < 29 then
            evNode1728
          else
            if i < 30 then
              evNode1729
            else
              evNode1730
      else
        if i < 34 then
          if i < 32 then
            evNode1731
          else
            if i < 33 then
              evNode1732
            else
              evNode1733
        else
          if i < 35 then
            evNode1734
          else
            if i < 36 then
              evNode1735
            else
              evNode1736
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1737
          else
            if i < 39 then
              evNode1738
            else
              evNode1739
        else
          if i < 41 then
            evNode1740
          else
            if i < 42 then
              evNode1741
            else
              evNode1742
      else
        if i < 46 then
          if i < 44 then
            evNode1743
          else
            if i < 45 then
              evNode1744
            else
              evNode1745
        else
          if i < 48 then
            if i < 47 then
              evNode1746
            else
              evNode1747
          else
            if i < 49 then
              evNode1748
            else
              evNode1749

/-- For `i < 50`, the stored values of node `1700 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG34 i`. -/
theorem evShard34_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1700 + i))
      (fun v ↦ evenKernel.profStage1 v (1700 + i)) (1700 + i) (evNodeLitG34 i) = true := by
  interval_cases i
  · exact evNode1700_check
  · exact evNode1701_check
  · exact evNode1702_check
  · exact evNode1703_check
  · exact evNode1704_check
  · exact evNode1705_check
  · exact evNode1706_check
  · exact evNode1707_check
  · exact evNode1708_check
  · exact evNode1709_check
  · exact evNode1710_check
  · exact evNode1711_check
  · exact evNode1712_check
  · exact evNode1713_check
  · exact evNode1714_check
  · exact evNode1715_check
  · exact evNode1716_check
  · exact evNode1717_check
  · exact evNode1718_check
  · exact evNode1719_check
  · exact evNode1720_check
  · exact evNode1721_check
  · exact evNode1722_check
  · exact evNode1723_check
  · exact evNode1724_check
  · exact evNode1725_check
  · exact evNode1726_check
  · exact evNode1727_check
  · exact evNode1728_check
  · exact evNode1729_check
  · exact evNode1730_check
  · exact evNode1731_check
  · exact evNode1732_check
  · exact evNode1733_check
  · exact evNode1734_check
  · exact evNode1735_check
  · exact evNode1736_check
  · exact evNode1737_check
  · exact evNode1738_check
  · exact evNode1739_check
  · exact evNode1740_check
  · exact evNode1741_check
  · exact evNode1742_check
  · exact evNode1743_check
  · exact evNode1744_check
  · exact evNode1745_check
  · exact evNode1746_check
  · exact evNode1747_check
  · exact evNode1748_check
  · exact evNode1749_check

end NavierStokes.Nonuniqueness.EvenResidual
