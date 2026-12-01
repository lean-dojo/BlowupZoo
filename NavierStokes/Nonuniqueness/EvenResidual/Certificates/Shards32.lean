/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes64
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes65
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1600 to 1649

The stored packed pairings of the node `1600 + i` (`evNodeLitG32 i`) and the checks of the nodes
1600 to 1649 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1600 + i`. -/
def evNodeLitG32 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1600
          else
            if i < 2 then
              evNode1601
            else
              evNode1602
        else
          if i < 4 then
            evNode1603
          else
            if i < 5 then
              evNode1604
            else
              evNode1605
      else
        if i < 9 then
          if i < 7 then
            evNode1606
          else
            if i < 8 then
              evNode1607
            else
              evNode1608
        else
          if i < 10 then
            evNode1609
          else
            if i < 11 then
              evNode1610
            else
              evNode1611
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1612
          else
            if i < 14 then
              evNode1613
            else
              evNode1614
        else
          if i < 16 then
            evNode1615
          else
            if i < 17 then
              evNode1616
            else
              evNode1617
      else
        if i < 21 then
          if i < 19 then
            evNode1618
          else
            if i < 20 then
              evNode1619
            else
              evNode1620
        else
          if i < 23 then
            if i < 22 then
              evNode1621
            else
              evNode1622
          else
            if i < 24 then
              evNode1623
            else
              evNode1624
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1625
          else
            if i < 27 then
              evNode1626
            else
              evNode1627
        else
          if i < 29 then
            evNode1628
          else
            if i < 30 then
              evNode1629
            else
              evNode1630
      else
        if i < 34 then
          if i < 32 then
            evNode1631
          else
            if i < 33 then
              evNode1632
            else
              evNode1633
        else
          if i < 35 then
            evNode1634
          else
            if i < 36 then
              evNode1635
            else
              evNode1636
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1637
          else
            if i < 39 then
              evNode1638
            else
              evNode1639
        else
          if i < 41 then
            evNode1640
          else
            if i < 42 then
              evNode1641
            else
              evNode1642
      else
        if i < 46 then
          if i < 44 then
            evNode1643
          else
            if i < 45 then
              evNode1644
            else
              evNode1645
        else
          if i < 48 then
            if i < 47 then
              evNode1646
            else
              evNode1647
          else
            if i < 49 then
              evNode1648
            else
              evNode1649

/-- For `i < 50`, the stored values of node `1600 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG32 i`. -/
theorem evShard32_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1600 + i))
      (fun v ↦ evenKernel.profStage1 v (1600 + i)) (1600 + i) (evNodeLitG32 i) = true := by
  interval_cases i
  · exact evNode1600_check
  · exact evNode1601_check
  · exact evNode1602_check
  · exact evNode1603_check
  · exact evNode1604_check
  · exact evNode1605_check
  · exact evNode1606_check
  · exact evNode1607_check
  · exact evNode1608_check
  · exact evNode1609_check
  · exact evNode1610_check
  · exact evNode1611_check
  · exact evNode1612_check
  · exact evNode1613_check
  · exact evNode1614_check
  · exact evNode1615_check
  · exact evNode1616_check
  · exact evNode1617_check
  · exact evNode1618_check
  · exact evNode1619_check
  · exact evNode1620_check
  · exact evNode1621_check
  · exact evNode1622_check
  · exact evNode1623_check
  · exact evNode1624_check
  · exact evNode1625_check
  · exact evNode1626_check
  · exact evNode1627_check
  · exact evNode1628_check
  · exact evNode1629_check
  · exact evNode1630_check
  · exact evNode1631_check
  · exact evNode1632_check
  · exact evNode1633_check
  · exact evNode1634_check
  · exact evNode1635_check
  · exact evNode1636_check
  · exact evNode1637_check
  · exact evNode1638_check
  · exact evNode1639_check
  · exact evNode1640_check
  · exact evNode1641_check
  · exact evNode1642_check
  · exact evNode1643_check
  · exact evNode1644_check
  · exact evNode1645_check
  · exact evNode1646_check
  · exact evNode1647_check
  · exact evNode1648_check
  · exact evNode1649_check

end NavierStokes.Nonuniqueness.EvenResidual
